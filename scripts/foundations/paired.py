"""Send the same numbered proof-input deletions to Isabelle for fresh proofs."""
import gzip
import json
from pathlib import Path

d = Path("docs/foundations")
work = Path("output/audit-work")
with (work / "paired.tsv").open("w") as out:
    for row in map(json.loads, gzip.open(d/"statements.jsonl.gz","rt")):
        args = row.get("args", [])
        deleted = set(row.get("reductions", [])) | {i for i,a in enumerate(args) if a[3]}
        if not deleted:
            continue
        indices = [i for i,a in enumerate(args) if a[1] == "premise"]
        positions = [j for j, i in enumerate(indices) if i in deleted]
        (n, parts), = row["facts"].items()
        if len(parts) - 1 != len(indices):
            # These three explicitly place some assumptions inside a HOL conclusion.
            assert row["key"] in (
                "an_image_requires_likeness_with_origin",
                "dm_47_17_one_father_two_terms_recovers_identity_preserves_existence",
                "partial_subsistence_and_incommunicability_recovers_partial_subsistence")
        print(n,row["key"],",".join(map(str,positions)),sep="\t",file=out)
