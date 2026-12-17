"""Reconcile the public indexes with one another without the private editions."""
import csv
import hashlib
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "docs"
TG = DOC / "theology"
GRAPH = DOC / "foundations"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def table(path):
    with path.open(encoding="utf-8", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            check(None not in row and None not in row.values(), f"Malformed row in {path}")
            yield row


def names(row):
    return set(filter(None, row["theorems"].split(";")))


def inventory(author, expected, proof_count, role_counts, graph):
    registered = defaultdict(set)
    for path in sorted(TG.glob(author + "-*.tsv")):
        if path.name.endswith("-coverage.tsv"):
            continue
        for row in table(path):
            check(names(row), f"Empty proof list in {path}")
            for name in names(row):
                item = graph[name]
                check(item["author"].lower() == author, name)
                check(item["lfile"] == row["lean_module"].replace(".", "/") + ".lean", name)
                check(Path(item["ifile"]).stem == row["isabelle_theory"], name)
                registered[row["unit"]].add(name)
    seen = set()
    for suffix in ("", "-prologues"):
        for row in table(TG / (author + suffix + "-coverage.tsv")):
            unit = row["unit"]
            check(unit not in seen, f"Duplicate {unit}")
            seen.add(unit)
            if not suffix:
                check(unit in expected and names(row), f"Missing primary reading for {unit}")
                expected.remove(unit)
            check(registered.get(unit, set()) == names(row), f"Rebuild the index for {unit}")
            check(bool(names(row)) == (row["status"] == "has_paired_reading"), unit)
            for name in names(row):
                check(unit in graph[name]["loci"].split(";"), f"Graph is stale at {unit} / {name}")
    check(not expected and registered.keys() <= seen, f"Missing {author} units")
    by_name = {k for group in registered.values() for k in group}
    check(len(by_name) == proof_count, f"Unexpected {author} proof count")
    counter = Counter()
    passage_keys = set()
    for row in table(TG / "passages" / (author + "-coverage.tsv")):
        counter[row["status"]] += 1
        key = row["unit"], row["passage"]
        check(key not in passage_keys, f"Duplicate passage {key}")
        passage_keys.add(key)
        check(names(row) <= by_name, f"Unregistered result at {key}")
        check(bool(names(row)) == (row["status"] == "has_paired_reading"), str(key))
    check(dict(counter) == role_counts, f"{author} passage counts {counter}")
    print(f"{author.title()} verified {len(by_name):,} registered names and {len(passage_keys):,} passage rows")
    return registered


def indexes():
    graph = {r["key"]: r for r in table(GRAPH / "theorems.tsv")}
    lombard = {"L." + part + "." + str(i)
               for part, size in zip(("I", "II", "III", "IV"), (48, 44, 40, 50))
               for i in range(1, size + 1)}
    results = inventory("lombard", lombard, 3270, {
        "has_paired_reading": 4113, "reviewed_without_deduction": 278,
        "see_corresponding_text": 2}, graph)
    aquinas = {r["unit"] for r in table(TG / "passages/aquinas-coverage.tsv")}
    check(Counter(u.split(".")[1] for u in aquinas) == {
        "I": 584, "I-II": 619, "II-II": 917, "III": 549, "Suppl": 446, "App": 10},
        "Unexpected Summa divisions")
    results.update(inventory("aquinas", aquinas, 29389, {
        "has_paired_reading": 27241, "reviewed_without_deduction": 114}, graph))
    edges = {(r["prerequisite"], r["result"]) for r in table(GRAPH / "edges.tsv")
             if r["lean"] == r["isabelle"] == "direct"}
    uses = set()
    for row in table(TG / "derivations.tsv"):
        a, b = row["source_theorem"], row["application_theorem"]
        check(a in results[row["source_unit"]] and b in results[row["application_unit"]], (a, b))
        check((a, b) in edges and (a, b) not in uses, (a, b))
        uses.add((a, b))
    cross = {(a, b) for a, b in edges if graph[a]["author"] == "Lombard"
             and graph[b]["author"] == "Aquinas"}
    check((len(uses), len(cross), len(cross & uses)) == (5848, 829, 828), "Cross-work counts")
    check(sum(bool(t["loci"]) for t in graph.values()) == 32987, "Registered graph keys")
    print("5,848 registered theology pairs, 828 of the 829 cross-work uses in the register")


def contents():
    manifest = ROOT / "SHA256SUMS"
    if manifest.exists():
        checked = set()
        for line in manifest.read_text().splitlines():
            digest, name = line.split("  ", 1)
            path = ROOT / name
            check(path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name)
            check(name not in checked and hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
            checked.add(name)
        check(len(checked) > 5000, "Incomplete manifest")
        print(f"{len(checked):,} package files matched SHA-256")
    for document in [ROOT / "README.md", *DOC.rglob("*.md")]:
        for link in re.findall(r"\]\(([^)]+)\)", document.read_text()):
            f = link.split("#")[0]
            if f and "://" not in f and not f.startswith("mailto:"):
                check((document.parent / f).exists(), f"Broken link in {document.name} to {f}")


if __name__ == "__main__":
    indexes()
    contents()
