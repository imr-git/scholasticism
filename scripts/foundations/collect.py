"""Reconcile every attempted Isabelle reproof with the list of deletions."""
from pathlib import Path
import json
from collections import Counter

work = Path("output/audit-work")
dest = Path("docs/foundations")
targets = {}
for line in (work/"paired.tsv").read_text().splitlines():
    name, k, positions = line.split("\t")
    targets[k] = (name,positions)

results = []
cases = Counter()
slots = Counter()
for group in ("suarez","theology"):
    for line in (work/f"{group}-paired.tsv").read_text().splitlines():
        k, places, status, prop = line.split("\t")
        name, expected = targets.pop(k)
        assert places.replace(" ","") == expected and status in ("proved","open") and prop
        cases[status] += 1
        slots[status] += len(places.split(","))
        results.append([k, name, expected, status, " ".join(prop.split())])
if targets:
    raise ValueError(f"Missing reproofs: {list(targets)[:3]}")
header = "theorem\tfact\tproof_positions\tstatus\tstrengthened_statement\n"
(dest/"isabelle-reproofs.tsv").write_text(header+"".join("\t".join(r)+"\n" for r in sorted(results)))
summary = json.loads((dest/"summary.json").read_text())
summary["isabelle_reproofs"] = dict(statements=cases, inputs=slots)
(dest/"summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True)+"\n")
print("Isabelle statements",dict(cases),"and input occurrences",dict(slots))
