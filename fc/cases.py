"""Check published examples and small inputs without shared solver state."""
from copy import deepcopy
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
solver = run_path(str(base / "solve.py"))
verify = run_path(str(base / "verify.py"))["check"]


def insist(test):
    if not test:
        raise ArithmeticError("unexpected test result")


def case(s):
    rows = [[int(t, 16) for t in x] for x in s.split()]
    return {"n": max(max(x) for x in rows), "rows": rows}


def published():
    # Tables 1 and 2 in C. D. Long, Hexagon 2612.06648v2.
    no = """P1 123
P2 123 345
P3 123 345 567
P4 123 345 567 789
D2 123 124
D3 123 124 356
D4 123 124 356 678"""
    yes = """M1 123 124 134
M2 123 124 125
M3 123 134 145
M4 123 134 156
M5 123 145 167
T1 123 124 345
T2 123 345 156
X 127 348 569 789
D 125 346 578 678
E 123 124 356 567
4 135 237 458 678
E1 123 124 356 467
E2 123 124 356 456
P 123 345 567 789 9ab
Z 123 124 356 678 79a
Y 124 346 578 678 129
C 123 345 567 789 19a"""
    print("id n result weight_sum_and_arcs_or_copies_and_max_balance")
    for label, family in [("non-FC", no), ("FC", yes)]:
        for line in family.splitlines():
            name, spec = line.split(" ", 1)
            inp = case(spec)
            out = solver["solve"](inp)
            proof = verify(inp, out)
            insist(label == proof[0])
            print(name, inp["n"], *proof)


def small():
    for n in (1, 2, 3):
        cube = [list(x) for k in range(n+1) for x in combinations(range(1, n+1), k)]
        cnt = 0
        for m in range(1 << len(cube)):
            rows = [x for i, x in enumerate(cube) if (m >> i) & 1]
            inp = {"n": n, "rows": rows}
            ok = verify(inp, solver["solve"](inp))[0] == "FC"
            insist(ok == any(1 <= len(x) <= 2 for x in rows))
            cnt += ok
        print("all", n, 1 << len(cube), "FC", cnt)


def rejects(inp, proof):
    try:
        verify(inp, proof)
    except ValueError:
        return
    raise ArithmeticError("modified certificate accepted")


def fixtures():
    for name in ("pulaj", "sunflower"):
        inp = json.loads((base / "examples" / (name+".json")).read_text())
        out = json.loads((base / "examples" / (name+".cert.json")).read_text())
        insist(out == solver["solve"](inp))
        print(name, *verify(inp, out))
        bad = deepcopy(out)
        if name == "sunflower":
            bad["flows"] = [[] for _ in range(inp["n"])]
            rejects(inp, bad)
            bad = deepcopy(out)
            bad["flows"][0].append(bad["flows"][0][0])
            rejects(inp, bad)
            bad = deepcopy(out)
            bad["flows"][0][0][2] = 999
            rejects(inp, bad)
        else:
            bad["potential"] = [7, 5, 12, 12, 10, 14, 16]
            rejects(inp, bad)
            bad = deepcopy(out)
            bad["minima"][0] = [0]
            rejects(inp, bad)
            bad = deepcopy(out)
            bad["multiplicities"] = [1]*inp["n"]
            rejects(inp, bad)
            # Twice Pulaj's multipliers, with the joint row split in two.
            other = dict(out, multiplicities=[38, 4, 109, 109, 32, 40, 80])
            print("split", *verify(inp, other))
            # Direct comparison with the seven original tests for Morris.
            n, masks = solver["prescribe"](inp)
            w = [7, 5, 12, 12, 10, 14, 16]
            vals = []
            for i in range(n):
                test = solver["Face"](n, masks, i)
                def charge(x):
                    return sum((1 if x & (1 << j) else -1)*v for j, v in enumerate(w))
                vals.append(sum(map(charge, test.nodes)))
            insist(vals == [0, 72, 0, 0, 0, 4, 0])
            print("Morris", *vals)
            for i in (2, 3):
                v, _ = solver["Face"](n, masks, i).cut(w)
                z = sum(a*b for a, b in zip(v, w))
                insist(z == -8)
                print("strict subtest", i+1, *v, "score", z)
    print("rejected 6 invalid certificates")


if __name__ == "__main__":
    small()
    fixtures()
    published()
