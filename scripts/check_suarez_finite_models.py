#!/usr/bin/env python3
"""Search for and replay finite countermodels after deleting one formal premise.

From the repository root, use "python3 scripts/check_suarez_finite_models.py replay"
to check the published witnesses using only Python. Use "search --solver /path/to/z3"
to repeat the finite search. The signatures come from export_suarez_finite_signatures.lean.

Each result names the section and the original Lean proof binder. A witness fixes a
positive cardinality for each sort and assigns total truth or value tables to the
symbols. Table arguments range over the integers from zero up to the cardinality
minus one, in lexicographic order with the rightmost argument changing fastest.
Each nonzero entry is [table index, value]. Unlisted cells have value zero, which
denotes false for propositions. Nullary symbols have a single cell at index zero.
The replay checks every retained premise, the negation of the omitted premise,
and the negation of the conclusion independently of the solver.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import product
import json
from pathlib import Path
import re
import shutil
import subprocess


DEFAULT_DIR = Path(__file__).resolve().parents[1] / "docs/suarez"
OPERATORS = {"and": "and", "or": "or", "imp": "=>", "iff": "=", "eq": "="}


def read_rows(path):
    with path.open() as source:
        return [json.loads(line) for line in source if line.strip()]


def write_rows(path, rows):
    with path.open("w") as target:
        for row in rows:
            target.write(json.dumps(row, ensure_ascii=False, separators=(",", ":")) + "\n")


def typecheck(section):
    sorts = set(section["sorts"]) | {"Prop"}
    symbols = {s["name"]: s for s in section["symbols"]}
    if len(symbols) != len(section["symbols"]) or len(sorts) != len(section["sorts"]) + 1:
        raise ValueError("duplicate sort or symbol name")
    if any(s["result"] not in sorts or not set(s["args"]) <= sorts for s in symbols.values()):
        raise ValueError("unrecognized sort in signature")

    def infer(node, bound):
        op, *xs = node
        if op == "app":
            name, *terms = xs
            sym = symbols[name]
            if [infer(t, bound) for t in terms] == sym["args"]:
                return sym["result"]
        elif op == "var" and len(xs) == 1:
            return bound[xs[0]]
        elif op in ("true", "false") and not xs:
            return "Prop"
        elif op in ("all", "ex") and len(xs) == 3:
            name, sort, term = xs
            if sort in sorts and infer(term, {**bound, name: sort}) == "Prop":
                return "Prop"
        elif op in OPERATORS and len(xs) == 2:
            a, b = [infer(x, bound) for x in xs]
            if a == b and (op == "eq" or a == "Prop"):
                return "Prop"
        elif op == "not" and len(xs) == 1 and infer(xs[0], bound) == "Prop":
            return "Prop"
        raise ValueError(f"ill-typed term {node}")

    formulas = [p["formula"] for p in section["premises"]] + [section["conclusion"]]
    if any(infer(t, {}) != "Prop" for t in formulas):
        raise ValueError("non-propositional premise or conclusion")
    names = [p["name"] for p in section["premises"]]
    if len(names) != len(set(names)):
        raise ValueError("non-unique premise identifiers")


def verify_model(section, omitted, model):
    """Interpret the exported formulas directly over finite tables, without using SMT."""
    sizes = model["sizes"]
    if set(sizes) != set(section["sorts"]) or any(type(v) is not int or v < 1 for v in sizes.values()):
        raise ValueError("invalid sort cardinality")
    width = {**sizes, "Prop": 2}
    signatures = {s["name"]: s for s in section["symbols"]}
    cells = {}
    for name, entries in model["nonzero"].items():
        sym = signatures[name]
        size = 1
        for sort in sym["args"]:
            size *= width[sort]
        table = {}
        for index, value in entries:
            if (type(index) is not int or not 0 <= index < size or index in table or
                    type(value) is not int or not 0 < value < width[sym["result"]]):
                raise ValueError(f"invalid table entry for {name}")
            table[index] = value
        cells[name] = table

    def evaluate(node, bound):
        op, *xs = node
        if op == "var":
            return bound[xs[0]]
        if op == "app":
            name, *terms = xs
            index = 0
            for term, sort in zip(terms, signatures[name]["args"]):
                index = index * width[sort] + evaluate(term, bound)
            return cells.get(name, {}).get(index, 0)
        if op in ("all", "ex"):
            name, sort, term = xs
            values = (evaluate(term, {**bound, name: i}) for i in range(width[sort]))
            return all(values) if op == "all" else any(values)
        if op in ("true", "false"):
            return op == "true"
        first = evaluate(xs[0], bound)
        if op == "not":
            return not first
        second = evaluate(xs[1], bound)
        if op == "and":
            return first and second
        if op == "or":
            return first or second
        if op == "imp":
            return not first or second
        if op in ("iff", "eq"):
            return first == second
        raise ValueError(f"unrecognized term {op}")

    truth = {p["name"]: bool(evaluate(p["formula"], {})) for p in section["premises"]}
    if omitted not in truth or [k for k, v in truth.items() if not v] != [omitted]:
        raise ValueError(f"expected exactly {omitted} false, got {truth}")
    if evaluate(section["conclusion"], {}):
        raise ValueError("countermodel satisfies the conclusion")


class SmtSession:
    def __init__(self, binary):
        self.proc = subprocess.Popen([binary, "-in"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True)

    def request(self, command):
        self.proc.stdin.write(command + '\n(echo "END_REPLY")\n')
        self.proc.stdin.flush()
        lines = []
        while True:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("Z3 closed its output: " + "".join(lines))
            if line.strip() == "END_REPLY":
                break
            lines.append(line)
        result = "".join(lines).strip()
        if "(error " in result or "unsupported" in result.lower():
            raise RuntimeError(result)
        return result

    def close(self):
        self.proc.stdin.close()
        self.proc.wait()


class GroundProblem:
    def __init__(self, section, sizes):
        self.sizes = sizes
        self.sorts = {s: f"S{i}" for i, s in enumerate(sizes)}
        self.sorts["Prop"] = "Bool"
        self.values = {s: [f"d{i}_{j}" for j in range(n)] for i, (s, n) in enumerate(sizes.items())}
        self.values["Prop"] = ["false", "true"]
        self.names = {sym["name"]: f"f{i}" for i, sym in enumerate(section["symbols"])}
        self.entries = []
        self.commands = []
        self.aliases = []
        for s in sizes:
            self.commands.append(f"(declare-datatypes () (({self.sorts[s]} {' '.join(self.values[s])})))")
        for sym in section["symbols"]:
            name = self.names[sym["name"]]
            args = " ".join(self.sorts[s] for s in sym["args"])
            ret = self.sorts[sym["result"]]
            self.commands.append(f"(declare-fun {name} ({args}) {ret})")
            for index, vals in enumerate(product(*(self.values[s] for s in sym["args"]))):
                term = f"({name} {' '.join(vals)})" if vals else name
                alias = f"v{len(self.entries)}"
                self.aliases.append(f"(define-fun {alias} () {ret} {term})")
                self.entries.append((sym["name"], index, sym["result"]))
        for i, p in enumerate(section["premises"]):
            self.commands.append(f"(define-fun h{i} () Bool {self.compile(p['formula'], {})})")
        self.commands.append(f"(assert (not {self.compile(section['conclusion'], {})}))")

    def compile(self, node, bound):
        op, *xs = node
        if op == "var":
            return bound[xs[0]]
        if op == "app":
            name, *terms = xs
            fn = self.names[name]
            return f"({fn} {' '.join(self.compile(t, bound) for t in terms)})" if terms else fn
        if op in ("true", "false"):
            return op
        if op == "not":
            return f"(not {self.compile(xs[0], bound)})"
        if op in OPERATORS:
            return f"({OPERATORS[op]} {self.compile(xs[0], bound)} {self.compile(xs[1], bound)})"
        name, sort, term = xs
        pieces = [self.compile(term, {**bound, name: v}) for v in self.values[sort]]
        if len(pieces) == 1:
            return pieces[0]
        join = "and" if op == "all" else "or"
        return f"({join} {' '.join(pieces)})"

    def model(self, z3):
        nonzero = {}
        if self.entries:
            reply = z3.request("(get-value (" + " ".join(f"v{i}" for i in range(len(self.entries))) + "))")
            returned = re.findall(r"\(v(\d+) (true|false|d\d+_\d+)\)", reply)
            if len(returned) != len(self.entries) or len({i for i, _ in returned}) != len(self.entries):
                raise ValueError(f"malformed model: {reply[:500]}")
            for alias, value in returned:
                name, index, sort = self.entries[int(alias)]
                y = self.values[sort].index(value)
                if y:
                    nonzero.setdefault(name, []).append([index, y])
        return {"sizes": self.sizes, "nonzero": nonzero}


def shapes(sorts, bound, extra):
    # Try uniform domains first to obtain small legible witnesses. The remaining
    # vectors exhaust independent per-sort cardinalities in 1,...,bound.
    seen = set()
    for v in [*((n,) * len(sorts) for n in range(1, bound + 1)), *([] if not extra else [(extra,) * len(sorts)])]:
        if v not in seen:
            seen.add(v)
            yield dict(zip(sorts, v))
    for v in product(range(1, bound + 1), repeat=len(sorts)):
        if v not in seen:
            yield dict(zip(sorts, v))


def search_section(section, binary, bound, extra, timeout):
    base = {"section": section["section"], "theorem": section["theorem"]}
    if "skip" in section:
        return [{**base, "premise": k, "status": "unsupported", "reason": section["skip"]}
                for k in section["parameter_names"] or [None]]
    typecheck(section)
    premises = section["premises"]
    if not premises:
        return [{**base, "premise": None, "status": "no_premises"}]
    results = [None] * len(premises)
    unknown = Counter()
    attempts = 0
    z3 = SmtSession(binary)
    try:
        for sizes in shapes(section["sorts"], bound, extra):
            if all(results):
                break
            attempts += 1
            problem = GroundProblem(section, sizes)
            declarations = ["(reset)", "(set-option :produce-models true)", f"(set-option :timeout {timeout})",
                            *problem.commands, *problem.aliases]
            z3.request("\n".join(declarations))
            assertions = [f"h{i}" for i in range(len(premises))]
            def ask(terms):
                return z3.request("(push)\n" + "\n".join(f"(assert {t})" for t in terms) + "\n(check-sat)")
            control = ask(assertions)
            z3.request("(pop)")
            if control != "unsat":
                raise ValueError(f"{base}: all-premise control returned {control} at {sizes}")
            for i, p in enumerate(premises):
                if results[i]:
                    continue
                terms = assertions.copy()
                terms[i] = f"(not h{i})"
                answer = ask(terms)
                if answer == "sat":
                    witness = problem.model(z3)
                    verify_model(section, p["name"], witness)
                    results[i] = {**base, "premise": p["name"], "status": "countermodel", "model": witness}
                elif answer == "unknown":
                    unknown[i] += 1
                elif answer != "unsat":
                    raise ValueError(f"unrecognized Z3 answer {answer} for {base}")
                z3.request("(pop)")
    finally:
        z3.close()
    for i, p in enumerate(premises):
        if not results[i]:
            results[i] = {**base, "premise": p["name"],
                          "status": "inconclusive" if unknown[i] else "no_model_in_tested_sizes",
                          "bound": bound, "extra_uniform": extra, "shapes": attempts}
            if unknown[i]:
                results[i]["unknown"] = unknown[i]
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["search", "replay"])
    parser.add_argument("--signatures", type=Path, default=DEFAULT_DIR / "finite-model-signatures.jsonl")
    parser.add_argument("--results", type=Path, default=DEFAULT_DIR / "finite-model-results.jsonl")
    parser.add_argument("--solver", default="z3")
    parser.add_argument("--bound", type=int, default=3, help="exhaust all positive per-sort sizes up to this bound")
    parser.add_argument("--extra-uniform", type=int, default=4, help="also try this uniform size (0 disables)")
    parser.add_argument("--timeout-ms", type=int, default=5000)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    sigs = read_rows(args.signatures)
    if len({s['section'] for s in sigs}) != len(sigs):
        parser.error("duplicate section")
    if args.operation == "search":
        binary = shutil.which(args.solver)
        if not binary or args.bound < 1 or args.extra_uniform < 0 or args.jobs < 1 or args.timeout_ms < 1:
            parser.error("provide a Z3 executable and positive search bounds")
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            batches = pool.map(lambda s: search_section(s, binary, args.bound, args.extra_uniform, args.timeout_ms), sigs)
            rows = [row for batch in batches for row in batch]
        write_rows(args.results, rows)
    else:
        rows = read_rows(args.results)
        sections = {s["section"]: s for s in sigs}
        expected = set()
        for s in sigs:
            if "skip" in s:
                inputs = s["parameter_names"]
            else:
                typecheck(s)
                inputs = [p["name"] for p in s["premises"]]
            expected.update((s["section"], p) for p in inputs or [None])
        if expected != {(r["section"], r["premise"]) for r in rows} or len(expected) != len(rows):
            raise ValueError("input/result coverage mismatch")
        for r in rows:
            s = sections[r["section"]]
            if r["theorem"] != s["theorem"]:
                raise ValueError("section/theorem mismatch")
            if ("skip" in s) != (r["status"] == "unsupported"):
                raise ValueError("unsupported result does not match the signature")
            if "skip" not in s and (not s["premises"]) != (r["status"] == "no_premises"):
                raise ValueError("empty-premise result does not match the signature")
            if r["status"] == "countermodel":
                if "skip" in s:
                    raise ValueError("countermodel claimed against unexported formula")
                verify_model(s, r["premise"], r["model"])
            elif r["status"] not in {"no_model_in_tested_sizes", "inconclusive", "unsupported", "no_premises"}:
                raise ValueError(f"unrecognized status {r['status']}")
    print(f"{len(sigs)} sections, {len(rows)} rows: {dict(Counter(r['status'] for r in rows))}")


if __name__ == "__main__":
    main()
