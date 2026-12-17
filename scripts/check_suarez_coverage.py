"""Check the section catalogue against the edition's section counts and both projects."""

import csv
import re
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ROOT / "docs" / "suarez"
SECTION_COUNTS = (
    6, 6, 3, 9, 9, 11, 3, 8, 3, 3, 4, 3, 14, 4, 11, 2, 2, 11,
    12, 5, 3, 5, 10, 2, 2, 6, 2, 3, 3, 17, 14, 2, 2, 8, 6, 3,
    2, 2, 3, 9, 5, 7, 6, 13, 4, 4, 18, 6, 4, 12, 6, 2, 2, 6,
)


@lru_cache(maxsize=None)
def source(path):
    return path.read_text(encoding="utf-8")


def lean_modules(entry):
    pending = [entry]
    visited = set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        for module in re.findall(r"^import (Scholasticism\.\S+)$", source(path), re.M):
            pending.append(ROOT / (module.replace(".", "/") + ".lean"))
    return visited


def isabelle_modules(entry):
    pending = [entry]
    visited = set()
    while pending:
        path = pending.pop()
        if path in visited:
            continue
        visited.add(path)
        imports = re.search(r"\bimports\s+(.*?)\s+begin\b", source(path), re.S)
        if not imports:
            raise ValueError(f"Cannot read the theory imports of {path}")
        for name in imports[1].split():
            local = path.parent / f"{name}.thy"
            if local.exists():
                pending.append(local)
    return visited


def check_connections(entries, theories):
    by_section = {(row["disputation"], row["section"]): row for row in entries}
    with (GUIDES / "connections.tsv").open(encoding="utf-8", newline="") as file:
        connections = list(csv.DictReader(file, delimiter="\t"))
    numbers = [int(row["disputation"]) for row in connections]
    if numbers != list(range(1, len(SECTION_COUNTS) + 1)):
        raise ValueError("Expected one representative connection for each disputation, in edition order")
    for row in connections:
        section = by_section[row["disputation"], row["section"]]
        if section["source_id"] != row["source_id"]:
            raise ValueError(f"Connection points to the wrong Latin section: {row}")
        original = row["source_theorem"].split(".")[-1]
        original_decl = rf"^(?:lemma|theorem) {re.escape(original)}\b"
        if not re.search(original_decl, source(ROOT / section["isabelle"]), re.M):
            raise ValueError(f"Missing source theorem for {original}")
        target = ROOT / "isabelle" / (row["isabelle_theory"] + ".thy")
        name = row["application"].split(".")[-1]
        application_decl = rf"^(?:lemma|theorem) (?:\(in [^)]+\) )?{re.escape(name)}\b"
        if target not in theories or not re.search(application_decl, source(target), re.M):
            raise ValueError(f"Missing Isabelle application {name} in the common entry point")


def main():
    expected = {
        (dm, section)
        for dm, count in enumerate(SECTION_COUNTS, 1)
        for section in range(1, count + 1)
    }
    with (GUIDES / "sections.tsv").open(encoding="utf-8", newline="") as file:
        entries = list(csv.DictReader(file, delimiter="\t"))
    sections = [(int(row["disputation"]), int(row["section"])) for row in entries]
    if len(set(sections)) != len(sections) or set(sections) != expected:
        raise ValueError(f"Section inventory differs from the edition: {set(sections) ^ expected}")
    if len({row["source_id"] for row in entries}) != len(entries):
        raise ValueError("Two sections use the same edition identifier")

    lean_entry = ROOT / "Scholasticism" / "Suarez" / "Metaphysics.lean"
    isabelle_entry = ROOT / "isabelle" / "Metaphysics.thy"
    if lean_entry not in lean_modules(ROOT / "Scholasticism.lean"):
        raise ValueError("The default library does not export the common entry point")
    imported = lean_modules(lean_entry)
    via_entry = isabelle_modules(isabelle_entry)
    theories = set(source(ROOT / "isabelle" / "ROOT").split())
    readings = [line for path in GUIDES.glob("*.md") for line in source(path).splitlines()]
    for row in entries:
        label = f'DM {row["disputation"]}.{row["section"]}'
        lean = ROOT / row["lean"]
        isabelle = ROOT / row["isabelle"]
        if lean not in imported or isabelle.stem not in theories or isabelle not in via_entry:
            raise ValueError(f"{label} is missing from a build")
        name = row["theorem"].split(".")[-1]
        decl = rf"^(?:lemma|theorem) {re.escape(name)}\b"
        if not all(re.search(decl, source(path), re.M) for path in (lean, isabelle)):
            raise ValueError(f"{label} is missing its paired theorem {name}")
        link = f'?sec={row["source_id"]})'
        if not any(link in line and f"`{name}`" in line for line in readings):
            raise ValueError(f"{label} has no reading linking {name} to its Latin section")

    check_connections(entries, via_entry)
    print(f"{len(entries)} sections in {len(SECTION_COUNTS)} disputations have paired declarations and source notes.")


if __name__ == "__main__":
    main()
