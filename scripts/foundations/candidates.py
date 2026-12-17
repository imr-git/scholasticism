"""Target unchecked deletions only. Every proposed change still needs a proof."""
import gzip
import json
from pathlib import Path

d = Path("docs/foundations")
tested = dict(map(json.loads, gzip.open(d / "countermodels.jsonl.gz", "rt")))
with Path("output/audit-work/candidates.tsv").open("w") as out:
    for row in map(json.loads, Path("output/audit-work/lean.jsonl").open()):
        name = row["name"]
        if name not in tested:
            continue
        needed = {v[0] for v in tested[name]}
        drops = []
        for i, arg in enumerate(row["statement"]["args"]):
            if arg[1] == "premise" and i not in needed:
                drops.append(str(i))
        if drops:
            print(name, ",".join(drops), sep="\t", file=out)
