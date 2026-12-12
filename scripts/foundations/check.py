"""Check the published graph and its evidence without a prover or solver."""
import base64
import csv
import gzip
import hashlib
import json
import re
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from pathlib import Path

dest = Path("docs/foundations")
summary = json.loads((dest / "summary.json").read_text())


def require(value, message):
    if not value:
        raise ValueError(message)


def rows(name):
    path = dest / name
    with (gzip.open(path, "rt") if name.endswith(".gz") else path.open()) as stream:
        for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            require(None not in row, name)
            yield row


def records(name):
    with gzip.open(dest / name, "rt") as stream:
        yield from map(json.loads, stream)


def total(key):
    return sum(a.get(key, 0) for a in summary["authors"].values())


def sources():
    count = 0
    for entry in rows("snapshot.tsv"):
        p = Path(entry["path"])
        require(hashlib.sha256(p.read_bytes()).hexdigest() == entry["sha256"], f"Changed source: {p}")
        count += 1
    print(f"{count:,} source fingerprints matched")


def graph(index):
    edges = {}
    registered = 0
    for r in rows("edges.tsv"):
        pair = r["prerequisite"], r["result"]
        require(pair not in edges and all(n in index for n in pair), pair)
        flags = r["lean"], r["isabelle"]
        require(any(flags) and set(flags) <= {"direct", "helper", ""}, pair)
        if r["registered"] == "1":
            require(flags == ("direct", "direct"), pair)
            registered += 1
        edges[pair] = flags
    require(registered == summary["registered_links"], "registered links")
    for i, code in enumerate(("lean", "isabelle", "shared")):
        parents = {k: set() for k in index}
        count = direct = 0
        for (a, b), flags in edges.items():
            flag = flags[i] if i < 2 else "direct" if flags == ("direct", "direct") else ""
            if flag:
                for k in (a, b):
                    require((i == 1 or index[k]["lfile"]) and (i == 0 or index[k]["ifile"]), k)
                parents[b].add(a)
                count += 1
                direct += flag == "direct"
        if i < 2:
            require(count == summary[code + "_with_helpers"], code)
            require(direct == summary[code + "_direct"], code)
        else:
            require(count == summary["common_direct"], code)
        depth, ancestors, descendants = {}, {}, Counter()
        for k in TopologicalSorter(parents).static_order():
            depth[k] = max((depth[a] + 1 for a in parents[k]), default=0)
            ancestors[k] = parents[k].union(*(ancestors[p] for p in parents[k]))
            descendants.update(ancestors[k])
            require(depth[k] == int(index[k][code + "_depth"]), k)
            require(len(ancestors[k]) == int(index[k][code + "_prior"]), k)
        require(all(descendants[k] == int(r[code + "_later"]) for k, r in index.items()), code)
        print(f"{code}: {count:,} edges, longest path {max(depth.values())}")
    return edges


def evidence(index):
    trials = dict(records("countermodels.jsonl.gz"))
    require(len(trials) == total("tested"), "tested theorem count")
    prior = defaultdict(set)
    with Path("docs/suarez/finite-model-results.jsonl").open() as stream:
        for entry in map(json.loads, stream):
            if entry["status"] == "countermodel":
                prior[entry["theorem"]].add(entry["premise"])
    statements = set()
    expected = {}
    flags = {r["generated_fact"] for r in rows("oracles.tsv")}
    require(len(flags) == summary["oracle_generated"], "oracle counts")
    for s in records("statements.jsonl.gz"):
        k = s["key"]
        require(k in index and k not in statements, k)
        statements.add(k)
        require(not flags.intersection(s.get("facts", {})), k)
        if "lean" not in s:
            continue
        n = s["lean"]
        cases = trials.get(n, [])
        models = {i: size for i, size, _ in cases}
        require(len(models) == len(cases) and models == {int(i): z for i, z in s["models"].items()}, k)
        old = {i for i, arg in enumerate(s["args"]) if arg[1] == "premise" and arg[0] in prior[n]}
        require(old == set(s["prior_models"]), k)
        dropped = set(s["reductions"]) | {i for i, arg in enumerate(s["args"]) if arg[3]}
        witnessed = models.keys() | old
        require(not dropped.intersection(witnessed), k)
        require(all(s["args"][i][1] == "premise" for i in witnessed | dropped), k)
        for i, (_, role, *_) in enumerate(s["args"]):
            if role == "parameter":
                continue
            state = ("inspect context" if role != "premise" else "countermodel" if i in witnessed
                     else "kernel deletion" if i in dropped else "open" if n in trials else "outside fragment")
            expected[k, i] = (role, state)
    require(statements == index.keys(), "statement coverage")
    counts, deleted, by_key = Counter(), set(), Counter()
    for row in rows("inputs.tsv.gz"):
        pos = row["theorem"], int(row["index"])
        role, state = row["kind"], row["deletion"]
        require(expected.pop(pos) == (role, state), pos)
        counts[role] += 1
        counts[state] += 1
        by_key[pos[0]] += role == "premise"
        if state == "kernel deletion":
            deleted.add(pos)
    require(not expected, "missing inputs")
    require(all(by_key[k] == int(r["premises"] or 0) for k, r in index.items()), "theorem counts")
    require(deleted == {(r["theorem"], int(r["index"])) for r in rows("deletions.tsv")}, "deletions")
    require(len({k for k, i in deleted}) == total("strengthened"), "strengthenings")
    reproofs = {r["theorem"]:r for r in rows("isabelle-reproofs.tsv")}
    require({k for k, i in deleted} == reproofs.keys(), "Isabelle statement coverage")
    require(Counter(k for k, i in deleted) ==
            {k:len(r["proof_positions"].split(",")) for k,r in reproofs.items()}, "Isabelle deletions")
    require(all(r["status"] == "proved" for r in reproofs.values()), "unproved Isabelle reduction")
    print(f"{len(reproofs):,} shorter statements also proved in Isabelle")
    for tag in ("record", "instance", "premise", "countermodel", "kernel deletion", "open", "outside fragment"):
        require(counts[tag] == total(tag), tag)
    require(Counter(r["case"] for r in rows("comparison.tsv")) == summary["comparison"], "crosswalk")
    print(f"{counts['premise']:,} proof inputs matched to the published evidence")


def explorer(index, edges):
    html = (dest / "explorer.html").read_text()
    encoded = re.search(r"atob\('([A-Za-z0-9+/=]+)'\)", html).group(1)
    data, links, totals, structures = json.loads(gzip.decompress(base64.b64decode(encoded)))
    require(len(structures) == summary["structures"], "record count")
    require(Counter(r["kind"] for r in rows("records.tsv")) == summary["fields"], "record fields")
    require(all(arg[3] in structures for r in data for arg in r[4] if len(arg) > 3), "unknown structure")
    require(sum(len(r[12]) for r in data) == total("countermodel"), "explorer counterexamples")
    require([row[0] for row in data] == list(index), "explorer index")
    require(totals == [summary["common_direct"], total("premise"), total("countermodel"),
                       total("kernel deletion")], "explorer totals")
    require({(data[a][0], data[b][0]): (l, i) for a, b, l, i in links} == edges, "explorer links")
    for document in (dest / "README.md", dest / "methods.md"):
        for link in re.findall(r"\]\(([^)]+)\)", document.read_text()):
            file, _, anchor = link.partition("#")
            require((dest / file).exists(), link)
            if file == "explorer.html" and anchor:
                require(anchor in index or anchor == "sources", link)
    print("Offline graph and documentation links checked")


if __name__ == "__main__":
    sources()
    index = {r["key"]: r for r in rows("theorems.tsv")}
    require(len(index) == total("lean") + total("isabelle") - total("paired"), "index size")
    edges = graph(index)
    evidence(index)
    explorer(index, edges)
