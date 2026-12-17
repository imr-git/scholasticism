"""Run independent Lean reproofs in batches with bounded concurrency."""
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

work = Path("output/audit-work")
groups = 5
lines = (work/"candidates.tsv").read_text().splitlines(keepends=True)


def check(i):
    subset = lines[i::groups]
    (work/f"candidates{i}.tsv").write_text("".join(subset))
    with (work/f"run{i}.log").open("w") as log:
        subprocess.run(["lake","env","lean","scripts/foundations/reduce.lean"], check=True,
                       stdout=log, stderr=subprocess.STDOUT,
                       env={**os.environ,"SCHOLASTIC_AUDIT_PART":str(i)})
    print((work/f"run{i}.log").read_text().strip(),flush=True)
    return (work/f"reductions{i}.tsv").read_text().splitlines(keepends=True)


with ThreadPoolExecutor(max_workers=groups) as pool:
    out = [s for results in pool.map(check, range(groups)) for s in results]
(work/"reductions.tsv").write_text("".join(sorted(out)))
