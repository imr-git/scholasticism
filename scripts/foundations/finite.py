"""Search and replay finite witnesses for deleting one proof input at a time.

Only first-order parameters over freely chosen object types and Prop are modeled.
vN indexes the original Lean telescope from 0. bN is a de Bruijn index.
Each model gives every object type the same nonzero size. A table is listed
in lexicographic argument order (last argument fastest), with 0/1 for Prop.
No unrecognized Lean constant is silently treated as an unconstrained symbol.
"""
import gzip
import itertools
import json
import sys
from pathlib import Path

work = Path("output/audit-work")
dest = Path("docs/foundations/countermodels.jsonl.gz")


class Outside(Exception):
    pass


def require(test):
    if not test:
        raise Outside


def signature(stmt):
    sorts, symbols, prems = {"Prop"}, {}, []
    for i, ((_, kind, _, _, _), t) in enumerate(zip(stmt["args"], stmt["trees"])):
        key = f"v{i}"
        if kind == "premise":
            prems.append(i)
        elif t == "Type":
            sorts.add(key)
        else:
            require(kind == "parameter")
            domain = []
            while isinstance(t, list) and t[0] == "all":
                require(isinstance(t[1], str) and t[1] in sorts)
                domain.append(t[1])
                t = t[2]
            require(isinstance(t, str) and t in sorts and len(domain) <= 4)
            symbols[key] = (domain, t)
    return sorts, symbols, prems


def domain(sort, size):
    return (False, True) if sort == "Prop" else range(size)


def cells(inputs, size):
    return itertools.product(*(domain(k, size) for k in inputs))


def interpret(stmt, sig, size, apply, ops):
    sorts, symbols, prems = sig
    conj, disj, neg = ops
    budget = 16000

    def val(t, scope=()):
        nonlocal budget
        budget -= 1
        require(t is not None and budget >= 0)
        op, *args = t if isinstance(t, list) else [t]
        if op in symbols:
            require(len(args) == len(symbols[op][0]))
            return apply(op, tuple(val(x, scope) for x in args))
        if op.startswith("b") and op[1:].isdigit() and not args:
            a = scope[int(op[1:])]
            require(a is not None)
            return a
        if op in ("True", "False") and not args:
            return op == "True"
        if op == "all":
            typ, body = args
            if isinstance(typ, str) and typ in sorts:
                return conj([val(body, (i,) + scope) for i in domain(typ, size)])
            return disj([neg(val(typ, scope)), val(body, (None,) + scope)])
        if op == "Exists":
            typ, f = args
            require(isinstance(typ, str) and typ in sorts)
            if isinstance(f, list) and f[0] == "lam" and f[1] == typ:
                return disj([val(f[2], (i,) + scope) for i in domain(typ, size)])
            require(isinstance(f, str) and f in symbols and symbols[f] == ([typ], "Prop"))
            return disj([apply(f, (i,)) for i in domain(typ, size)])
        if op in ("Eq", "Ne"):
            typ, a, b = args
            require(isinstance(typ, str) and typ in sorts)
            eq = val(a, scope) == val(b, scope)
            return eq if op == "Eq" else neg(eq)
        if op == "Iff":
            return val(args[0], scope) == val(args[1], scope)
        if op == "Not":
            return neg(val(args[0], scope))
        if op in ("And", "Or"):
            return (conj if op == "And" else disj)([val(a, scope) for a in args])
        raise Outside

    return [val(stmt["trees"][i]) for i in prems], val(stmt["trees"][-1])


def check(stmt, sig, omitted, size, tables):
    _, symbols, prems = sig
    if size not in (2, 3) or set(symbols) != set(tables) or omitted not in prems:
        raise ValueError("malformed countermodel")
    interp = {}
    for s, (ins, out) in symbols.items():
        table = tables[s]
        if not all(type(i) is int and i in domain(out, size) for i in table):
            raise ValueError("out of range")
        interp[s] = dict(zip(cells(ins, size), table, strict=True))
    values, goal = interpret(stmt, sig, size, lambda s, xs: interp[s][xs],
                             (all, any, lambda x: not x))
    if goal or values != [i != omitted for i in prems]:
        raise ValueError(f"Bad witness {omitted}: {values} => {goal}")


def find(stmt, sig):
    import z3 as z
    _, symbols, prems = sig
    todo = set(prems)
    result = []
    for size in (2, 3):
        if not todo:
            break
        solver = z.Solver()
        solver.set(rlimit=150000)
        terms = {}
        pinned = set()

        def sort(s):
            return z.BoolSort() if s == "Prop" else z.IntSort()

        def apply(s, xs):
            return terms[s](*xs) if xs else terms[s]

        for name, (ins, out) in symbols.items():
            terms[name] = (z.Function(name, *map(sort, ins), sort(out)) if ins
                           else z.Const(name, sort(out)))
            if out != "Prop":
                for xs in cells(ins, size):
                    t = apply(name, xs)
                    solver.add(t >= 0, t < size)
                if not ins and out not in pinned:
                    solver.add(terms[name] == 0)
                    pinned.add(out)
        premises, goal = interpret(stmt, sig, size, apply, (z.And, z.Or, z.Not))
        solver.add(z.Not(goal))
        for drop in sorted(todo):
            solver.push()
            solver.add([z.Not(v) if i == drop else v for i, v in zip(prems, premises)])
            if solver.check() == z.sat:
                m = solver.model()
                tables = {}
                for s, (ins, out) in symbols.items():
                    values = [m.eval(apply(s, xs), model_completion=True) for xs in cells(ins, size)]
                    tables[s] = [int(z.is_true(v)) if out == "Prop" else v.as_long() for v in values]
                check(stmt, sig, drop, size, tables)
                result.append([drop, size, tables])
                todo.remove(drop)
            solver.pop()
    return result


def candidates():
    for line in (work / "lean.jsonl").open():
        row = json.loads(line)
        stmt = row["statement"]
        if not stmt or not any(a[1] == "premise" for a in stmt["args"]):
            continue
        try:
            sig = signature(stmt)
            interpret(stmt, sig, 3, lambda *a: False, (all, any, lambda x: not x))
        except Outside:
            continue
        yield row["name"], stmt, sig


def run(action):
    seen = total = 0
    if action == "search":
        with gzip.GzipFile(dest, "wb", mtime=0) as out:
            for name, stmt, sig in candidates():
                trials = find(stmt, sig)
                out.write((json.dumps([name, trials], separators=(",", ":")) + "\n").encode())
                seen += 1
                total += len(trials)
                if seen % 5000 == 0:
                    print(seen, total, flush=True)
    elif action == "replay":
        index = dict(map(json.loads, gzip.open(dest, "rt")))
        for name, stmt, sig in candidates():
            trials = index.pop(name)
            if len(set(t[0] for t in trials)) != len(trials):
                raise ValueError(name)
            for trial in trials:
                check(stmt, sig, *trial)
                if stmt["args"][trial[0]][3] == "drop":
                    raise ValueError("Conflicting kernel reduction")
            total += len(trials)
            seen += 1
        if index:
            raise ValueError("Unexpected proof names")
    else:
        raise SystemExit("finite.py search|replay")
    print(f"{action}: {total} validated countermodels in {seen} tested statements")


if __name__ == "__main__":
    run(sys.argv[1])
