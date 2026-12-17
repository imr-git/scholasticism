"""Kernel-check the saved counterexamples in bounded, independent Lean runs."""
import gzip
import json
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

work = Path("output/audit-work")
groups = 8
chunk_size = 240


def check(job):
    part, lines = job
    expected = sum(len(json.loads(line)[1]) for line in lines)
    (work/f"models{part}.jsonl").write_text("".join(lines))
    log_name = work/f"replay{part}.log"
    with log_name.open("w") as log:
        status = subprocess.run(["lake", "env", "lean", "scripts/foundations/replay.lean"],
                                stdout=log, stderr=subprocess.STDOUT,
                                env={**os.environ, "SCHOLASTIC_AUDIT_PART":part})
    if status.returncode or f"Kernel checked {expected} witnesses, 0 failed." not in log_name.read_text():
        raise ValueError(f"Check {log_name} and failed{part}.txt")
    return expected


def replay(lines, workers=groups):
    # Separate processes release the prover's expression caches between chunks.
    jobs = [(f"chunk{i}", lines[j:j+chunk_size])
            for i, j in enumerate(range(0, len(lines), chunk_size))]
    checked = 0
    with ThreadPoolExecutor(max_workers=workers) as pool:
        for i, count in enumerate(pool.map(check, jobs), 1):
            checked += count
            if i % workers == 0 or i == len(jobs):
                print(f"{i}/{len(jobs)} chunks, {checked} witnesses", flush=True)
    return checked


if __name__ == "__main__":
    with gzip.open("docs/foundations/countermodels.jsonl.gz", "rt") as src:
        print("Total kernel checked:", replay(src.readlines()))
