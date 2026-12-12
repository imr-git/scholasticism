"""Package a self-contained proof browser. No server or CDN is used."""
import base64
import csv
import gzip
import json
import re
from pathlib import Path

symbols = {
    "and":"∧", "not":"¬", "longrightarrow":"⟶", "forall":"∀", "noteq":"≠",
    "exists":"∃", "or":"∨", "And":"⋀", "Longrightarrow":"⟹", "nexists":"∄",
    "le":"≤", "lbrakk":"⟦", "rbrakk":"⟧", "in":"∈", "lambda":"λ", "ge":"≥",
    "notin":"∉", "lparr":"⦇", "rparr":"⦈", "union":"∪", "Rightarrow":"⇒", "subseteq":"⊆",
}


def display(text):
    """Use mathematical symbols in the browser. Keep the raw export unchanged."""
    return re.sub(r"\\<([^>]+)>", lambda m: symbols.get(m[1], m[0]), text)


d = Path("docs/foundations")
template = Path(__file__).with_name("explorer.html").read_text()
data = []
lookup = {}
with (d / "isabelle-reproofs.tsv").open() as f:
    reproofs = {r["theorem"]:[r["status"],display(r["strengthened_statement"])]
                for r in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)}
trials = dict(map(json.loads, gzip.open(d / "countermodels.jsonl.gz", "rt")))
prior = {(r["theorem"],r["premise"]): r["model"] for r in
         map(json.loads, (d.parent / "suarez/finite-model-results.jsonl").open())
         if r["status"] == "countermodel"}
with gzip.open(d / "statements.jsonl.gz", "rt") as f:
    for r in map(json.loads, f):
        lookup[r["key"]] = len(data)
        deleted = set(r.get("reductions", []))
        models = set(r.get("prior_models", [])) | set(map(int,r.get("models", {})))
        row = [r["key"],r["author"]," · ".join(r["loci"]),r.get("goal", ""),
               [[name.split("._@.")[0], ty, ("removable" if drop or i in deleted else
                 "necessary" if i in models else "unresolved" if kind == "premise" else kind),
                 *([record] if record else [])]
                 for i,(name,kind,ty,drop,record) in enumerate(r.get("args", []))],
               r.get("lfile",""),r.get("lline",0),r.get("ifile",""),r.get("iline",0),
               [[display(t) for t in parts] for parts in r.get("facts", {}).values()],
               r.get("axioms", []),r["shared_depth"]]
        witnesses = {i:[size, tables] for i, size, tables in trials.get(r.get("lean"), [])}
        for i in r.get("prior_models", []):
            if i not in witnesses:
                witnesses[i] = [0, prior[r["lean"], r["args"][i][0]]]
        assert models == witnesses.keys()
        row.append(witnesses)
        row.append(reproofs.get(r["key"]))
        data.append(row)
with (d / "edges.tsv").open() as f:
    edges = [[lookup[r["prerequisite"]],lookup[r["result"]],r["lean"],r["isabelle"]]
             for r in csv.DictReader(f,delimiter="\t")]
stats = json.loads((d/"summary.json").read_text())
totals = [stats["common_direct"]] + [sum(r.get(key,0) for r in stats["authors"].values())
                               for key in ["premise","countermodel","kernel deletion"]]
records = {}
with (d / "records.tsv").open() as f:
    for r in csv.DictReader(f, delimiter="\t"):
        records.setdefault(r["structure"], [r["source"],r["line"],[]])[2].append(
            [r["field"],r["formula"],r["kind"],r["nested"]])
payload = json.dumps([data,edges,totals,records],separators=(",",":"),ensure_ascii=False).encode()
packed = base64.b64encode(gzip.compress(payload,mtime=0)).decode()
(d/"explorer.html").write_text(template.replace("__GRAPH__",packed))
