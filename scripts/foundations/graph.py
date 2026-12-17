"""Join compiled facts to source declarations, reconcile both DAGs, publish the audit."""
import csv
import gzip
import hashlib
import json
import re
from collections import Counter, defaultdict
from functools import cache
from graphlib import TopologicalSorter
from pathlib import Path

work = Path("output/audit-work")
dest = Path("docs/foundations")
tg = Path("docs/theology")
dm = Path("docs/suarez")


def require(b, msg):
    if not b:
        raise ValueError(msg)


def rows(p):
    with p.open() as f:
        yield from csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE)


def write(p, data):
    with (dest / p).open("w") as f:
        csv.writer(f, delimiter="\t", lineterminator="\n").writerows(data)


def dump(p, data):
    with gzip.GzipFile(dest / p, "wb", mtime=0) as f:
        for obj in data:
            f.write((json.dumps(obj, separators=(",", ":"), ensure_ascii=False) + "\n").encode())


# Different prover conventions for the same position in the development.
# Name matching never certifies logical equivalence.
rename = dict(world_basis_iff_all_clauses="world_basis_iff_elementary_laws",
              elementary_world_basis_independent="elementary_world_law_independent",
              world_basis_domain_iff="world_basis_exists_iff_three_points",
              worldBasis="world_basis_necessary", three_topic_world_basis="three_point_world_satisfies_basis",
              rooted_but_not_wellFounded="rooted_but_not_well_founded",
              sample_production_wellFounded="sample_production_well_founded",
              fitsStatus_iff_hasOrigin="fits_status_iff_has_origin", earlyWorld_basis="early_world_basis")


def key(name):
    *base, leaf = name.split(".")
    if leaf == "withReducedPremises":
        return base[-1] + "_with_reduced_premises"
    if base[-1] == "recoversOriginalInput":
        return base[-2] + "_recovers_" + leaf
    return rename.get(leaf, leaf)


def declarations():
    paths, lookup = {}, {}
    for author in ("Aquinas", "Lombard", "Theology", "Suarez"):
        for p in sorted(Path("Scholasticism", author).glob("*.lean")):
            mod = ".".join(p.with_suffix("").parts)
            paths[mod] = str(p)
            for i, line in enumerate(p.read_text().splitlines(), 1):
                m = re.match(r"^(?:private )?theorem\s+(\S+)", line)
                if m:
                    lookup[mod, i] = m[1].rstrip(":")
    lean, ln, names = {}, {}, {}
    for r in map(json.loads, (work / "lean.jsonl").open()):
        n, mod, i = r["name"], r["module"], r["line"]
        require(n not in lean, n)
        lean[n] = r
        if r["kind"] == "proof" and (mod, i) in lookup:
            if not n.endswith(lookup[mod, i]):
                continue
            lookup.pop((mod, i))
            k = key(n)
            require(k not in names and r["statement"], n)
            ln[n] = k
            names[k] = dict(lean=n, lfile=paths[mod], lline=i, author=mod.split(".")[1])
    require(not lookup, list(lookup)[:6])
    return lean, ln, names


def isabelle(names):
    sources, facts, ids, flags = {}, {}, {}, {}
    for p in sorted(Path("isabelle").rglob("*.thy")):
        for i, line in enumerate(p.read_text().splitlines(), 1):
            m = re.match(r"^(?:private )?(?:lemma|theorem|corollary) (?:\(in [^)]*\) )?([A-Za-z_0-9]+)", line)
            if m:
                k = m[1]
                require(k not in sources, k)
                sources[k] = (str(p), i)
    for book in ("suarez", "theology"):
        with (work / f"{book}-oracles.tsv").open() as f:
            flags.update(dict(line.rstrip().split("\t") for line in f))
        with (work / f"{book}.tsv").open() as f:
            for line in f:
                n, orig, deps, *parts = line.rstrip("\n").split("\t")
                require(n not in facts, n)
                facts[n] = deps.split("|") if deps else []
                thy = n.split("/")[0]
                k = re.sub(r"\(\d+\)$", "", n.split(".")[-1])
                if orig != "1" or k not in sources or Path(sources[k][0]).stem != thy:
                    continue
                # In I.1 the locale aliases happen to share a source lemma name.
                if thy == "DM_I_1":
                    if k == "only_real_being" and ".scope_tests." in n:
                        pass
                    elif k == "real_being_adequate" and ".scope_evidence." in n:
                        pass
                    elif k in ("only_real_being", "real_being_adequate"):
                        continue
                require(n not in flags, f"Oracle dependency: {n}")
                p, i = sources[k]
                row = names.setdefault(k, dict(author="Suarez"))
                row.update(ifile=p, iline=i)
                row.setdefault("facts", {})[n] = [" ".join(t.split()) for t in parts]
                ids[n] = k
    require(set(sources) == set(ids.values()), list(set(sources)-set(ids.values()))[:6])
    require(all(x in facts for xs in facts.values() for x in xs), "unresolved project fact")
    require(set(flags) <= facts.keys(), "unknown generated facts")
    write("oracles.tsv", [["generated_fact", "oracle"]] + sorted(flags.items()))
    return facts, ids, flags


def catalogue(names, ln):
    loc = defaultdict(set)
    reg = {}
    for author in ("aquinas", "lombard"):
        for add in ("", "-prologues"):
            for row in rows(tg / (author + add + "-coverage.tsv")):
                if row["status"] == "has_paired_reading":
                    for k in row["theorems"].split(";"):
                        require(names[k]["author"].lower() == author and names[k]["facts"], k)
                        loc[k].add(row["unit"])
        for file in sorted(tg.glob(author + "-*.tsv")):
            if file.name.endswith("-coverage.tsv"):
                continue
            for row in rows(file):
                for k in row["theorems"].split(";"):
                    require(names[k]["lfile"] == row["lean_module"].replace(".", "/")+".lean", k)
                    require(Path(names[k]["ifile"]).stem == row["isabelle_theory"], k)
                    reg[row["unit"], k] = True
    for row in rows(dm / "sections.tsv"):
        k = ln[row["theorem"]]
        require(names[k]["lfile"] == row["lean"] and names[k]["ifile"] == row["isabelle"], k)
        loc[k].add("DM."+row["disputation"]+"."+row["section"])
    links = set()
    for row in rows(tg / "derivations.tsv"):
        a, b = row["source_theorem"], row["application_theorem"]
        require((row["source_unit"], a) in reg and (row["application_unit"], b) in reg,
                (a, b))
        links.add((a,b))
    for row in rows(dm / "connections.tsv"):
        a,b = ln[row["source_theorem"]], ln[row["application"]]
        require(Path(names[b]["ifile"]).stem == row["isabelle_theory"], b)
        links.add((a,b))
    for k, entry in names.items():
        entry["loci"] = sorted(loc[k])
    return links


def project(refs, ids):
    """Find the first authored theorem on each path through helper declarations."""
    @cache
    def parents(n):
        if n in ids:
            return frozenset([ids[n]])
        return frozenset().union(*(parents(q) for q in refs.get(n, ()) if q != n))
    direct, full = set(), set()
    for n, k in ids.items():
        for q in refs[n]:
            if q in ids and ids[q] != k:
                direct.add((ids[q], k))
            full.update((a, k) for a in parents(q) if a != k)
    return direct, full


def rank(names, edges):
    graph = {k:set() for k in names}
    for a,b in edges:
        graph[b].add(a)
    order = list(TopologicalSorter(graph).static_order())
    depth, closure, reach = {}, {}, {k:set() for k in names}
    for k in order:
        depth[k] = max((depth[a]+1 for a in graph[k]), default=0)
        closure[k] = graph[k].union(*(closure[a] for a in graph[k]))
    for b in reversed(order):
        for a in graph[b]:
            reach[a].add(b)
            reach[a].update(reach[b])
    return depth, closure, reach


def main():
    lean, ln, names = declarations()
    records = {r["structure"]: r for r in map(json.loads, (work / "records.jsonl").open())}
    fields = [["structure", "field", "kind", "formula", "nested", "source", "line"]]
    for name, rec in sorted(records.items()):
        require(name in lean and rec["line"], name)
        for field, role, ty, child in rec["fields"]:
            require(not child or child in records, child)
            fields.append([name, field, role, " ".join(ty.split()), child,
                           rec["module"].replace(".", "/") + ".lean", rec["line"]])
    write("records.tsv", fields)
    facts, ids, flags = isabelle(names)
    refs = {n:r["body"] for n,r in lean.items()}
    ld,lf = project(refs, ln)
    idirect,ih = project(facts, ids)
    links = catalogue(names, ln)
    require(links <= (ld & idirect), sorted(links-(ld & idirect))[:5])
    both = ld & idirect
    all_edges = lf | ih
    for code, edges in [("lean", lf), ("isabelle", ih), ("shared", both)]:
        depth, closure, reach = rank(names, edges)
        for k, row in names.items():
            row[code+"_depth"] = depth[k]
            row[code+"_prior"] = len(closure[k])
            row[code+"_later"] = len(reach[k])
    trials = dict(map(json.loads, gzip.open(dest/"countermodels.jsonl.gz","rt")))
    require(set(trials) <= ln.keys(), list(trials.keys() - ln.keys())[:6])
    reductions = {n:set(map(int, positions.split(","))) for n,positions in
                  (line.strip().split("\t") for line in (work / "reductions.tsv").open())}
    require(reductions.keys() <= trials.keys(), "unknown strengthening")
    previous = defaultdict(set)
    for r in map(json.loads, (dm/"finite-model-results.jsonl").open()):
        if r["status"] != "countermodel":
            continue
        n = r["theorem"]
        matches = [i for i,a in enumerate(lean[n]["statement"]["args"])
                   if a[0] == r["premise"] and a[1] == "premise"]
        require(len(matches)==1, (n,r["premise"]))
        previous[n].add(matches[0])
    stats = defaultdict(Counter)
    inputs = [["theorem","index","name","kind","formula","deletion"]]
    for k, row in sorted(names.items()):
        s = stats[row["author"]]
        s["lean"] += int("lean" in row)
        s["isabelle"] += int("facts" in row)
        s["paired"] += int("lean" in row and "facts" in row)
        s["registered"] += int(bool(row["loci"]))
        if "lean" not in row:
            continue
        n = row["lean"]
        info = lean[n]
        row.update(info["statement"])
        row["axioms"] = info["axioms"]
        witnesses = {i:z for i,z,_ in trials.get(n, [])}
        row["models"] = witnesses
        row["prior_models"] = sorted(previous[n])
        row["reductions"] = sorted(reductions.get(n, set()))
        needed = previous[n] | witnesses.keys()
        deleted = set(row["reductions"]) | {i for i,a in enumerate(row["args"]) if a[3]}
        require(not (needed & deleted), n)
        require(all(row["args"][i][1] == "premise" for i in deleted), n)
        require(not row["reductions"] or set(row["reductions"]) == deleted, n)
        s["additional_prior_witnesses"] += len(needed) - len(witnesses)
        s["strengthened"] += int(bool(deleted))
        count = 0
        for i,(b,kind,text,drop,record) in enumerate(row["args"]):
            require(not record or record in records, record)
            if kind == "parameter":
                continue
            if kind == "premise":
                count += 1
                status = ("countermodel" if i in needed else "kernel deletion" if i in deleted
                          else "open" if n in trials else "outside fragment")
                require(not (i in witnesses and drop), n)
                s[status] += 1
            else:
                status = "inspect context"
            s[kind] += 1
            inputs.append([k,i,b.split("._@.")[0],kind,text,status])
        row["premises"] = count
        s["tested"] += int(n in trials)
        s["tested_inputs"] += count if n in trials else 0
        s["irredundant"] += int(count > 0 and len(needed) == count)
        s["no_proof_input"] += int(not count and all(a[1]=="parameter" for a in row["args"]))
        s["no_project_prerequisite"] += int(not row["lean_depth"])
        s["fully_classified"] += int(count > 0 and len(needed)+len(deleted)==count)
    dependencies = [["prerequisite","result","lean","isabelle","registered"]]
    for a,b in sorted(all_edges):
        def label(d,f):
            return "direct" if (a,b) in d else "helper" if (a,b) in f else ""
        dependencies.append([a,b,label(ld,lf),label(idirect,ih),int((a,b) in links)])
    write("edges.tsv", dependencies)
    differences = [["key", "author", "case", "lean_inputs", "isabelle_premises", "lean_source", "isabelle_source"]]
    for k, row in sorted(names.items()):
        counts = [len(parts) - 1 for parts in row.get("facts", {}).values()]
        if not counts:
            reason = "Lean only"
        elif "lean" not in row:
            reason = "Isabelle only"
        elif len(counts) > 1:
            reason = "multiple facts"
        elif counts[0] != row["premises"]:
            reason = "different outer counts"
        else:
            continue
        def source(code):
            if code+"file" in row:
                return row[code+"file"]+"#L"+str(row[code+"line"])
            return ""
        differences.append([k, row["author"], reason, row.get("premises", ""),
                            ",".join(map(str, counts)), source("l"), source("i")])
    write("comparison.tsv", differences)
    cols = "key author loci lean lfile lline ifile iline premises lean_depth lean_prior lean_later isabelle_depth isabelle_prior isabelle_later shared_depth shared_prior shared_later".split()
    write("theorems.tsv", [cols]+[[k,row["author"],";".join(row["loci"])]+[row.get(c,"") for c in cols[3:]]
          for k,row in sorted(names.items())])
    write("deletions.tsv",[inputs[0]]+[i for i in inputs if i[-1]=="kernel deletion"])
    with gzip.GzipFile(dest / "inputs.tsv.gz","wb",mtime=0) as f:
        for r in inputs:
            f.write(("\t".join(str(x).replace("\n"," ").replace("\t"," ") for x in r)+"\n").encode())
    dump("statements.jsonl.gz", (dict(key=k, **r) for k,r in sorted(names.items())))
    dump("constants.jsonl.gz", (dict(name=n, **{a:r[a] for a in ("kind","module","line","body","type")})
                                 for n,r in sorted(lean.items())))
    dump("facts.jsonl.gz", ([n,qs] for n,qs in sorted(facts.items())))
    summary = dict(authors=stats, registered_links=len(links), lean_direct=len(ld),
                   structures=len(records), fields=Counter(f[2] for f in fields[1:]),
                   comparison=Counter(r[2] for r in differences[1:]),
                   isabelle_direct=len(idirect), common_direct=len(both),
                   lean_with_helpers=len(lf), isabelle_with_helpers=len(ih),
                   matched_with_helpers=len(lf & ih), constants=len(lean), facts=len(facts),
                   oracle_generated=len(flags), isabelle_named_facts=len(ids),
                   direct_by_author=Counter(names[a]["author"]+" -> "+names[b]["author"] for a,b in both),
                   lean_axioms=Counter(", ".join(lean[n]["axioms"]) or "none" for n in ln))
    (dest/"summary.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    print((dest/"summary.json").read_text())
    paths = sorted({p for pat in ("Scholasticism/**/*.lean","isabelle/**/*.thy",
                       "docs/theology/*-coverage.tsv","docs/theology/derivations.tsv",
                       "docs/theology/aquinas-*.tsv","docs/theology/lombard-*.tsv",
                       "docs/suarez/sections.tsv","docs/suarez/connections.tsv","isabelle/ROOT",
                       "docs/suarez/finite-model-results.jsonl","docs/suarez/core-dependencies.tsv",
                       "Scholasticism.lean","lean-toolchain","lake-manifest.json") for p in Path().glob(pat)})
    write("snapshot.tsv",[["path","sha256"]]+[[str(p),hashlib.sha256(p.read_bytes()).hexdigest()] for p in paths])


if __name__ == "__main__":
    main()
