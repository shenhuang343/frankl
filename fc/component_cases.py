"""Cross-check local ratios, compare certificates, and exercise large linked systems."""
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path
import json

base = Path(__file__).resolve().parent
local = run_path(str(base / "components.py"))
check = run_path(str(base / "check_blocks.py"))["check"]
full = run_path(str(base / "solve.py"))["solve"]
original_check = run_path(str(base / "verify.py"))["check"]
events = run_path(str(base / "validate_flows.py"))["events"]


def need(ok):
    if not ok:
        raise ArithmeticError("block comparison failed")


def direct_minimum():
    for d in range(5):
        all_sets = events(d)
        top = (1 << d)-1
        count = 0
        for event in all_sets:
            if not event:
                continue
            # Include all excluded vertices, including redundant conditions.
            edges = [x ^ top for x in range(1 << d) if x not in event]
            block = local["Block"](list(range(d)), edges)
            need(set(block.face.nodes) == event)
            candidates = [(tuple(2*sum((x >> j) & 1 for x in a)-len(a)
                                 for j in range(d)), len(a))
                          for a in all_sets if a and a <= event]
            for w in product(range(4), repeat=d):
                def cost(row, n):
                    return Fraction(sum(x*y for x, y in zip(w, row)), n)
                row, _, _ = block.minimum(w)
                need(cost(row[:-1], -row[-1]) == min(cost(*c) for c in candidates))
                count += 1
        print("local", d, count)


def compare(case):
    a = original_check(case, full(case))[0]
    b = check(case, local["solve"](case))[0]
    need(a == b)
    return int(a == "FC")


def comparisons():
    count = total = 0
    for n in range(1, 4):
        rows = [list(x) for i in range(n+1) for x in combinations(range(1, n+1), i)]
        for m in range(1 << len(rows)):
            case = {"n": n, "rows": [x for i, x in enumerate(rows) if m >> i & 1]}
            count += compare(case)
            total += 1
    print("small", total, count)
    rng = Random(904321)
    for n in range(4, 9):
        rows = [list(x) for i in range(3, n+1) for x in combinations(range(1, n+1), i)]
        count = 0
        for _ in range(60):
            case = {"n": n, "rows": rng.choices(rows, k=rng.randint(1, 2*n))}
            count += compare(case)
        print("sample", n, 60, count)


def ring(n, k):
    return {"n": n, "rows": [[i+1, i+2, i+3, (i+3+j) % n+1]
                             for i in range(0, n, 3) for j in range(k)]}


def large():
    for k in (2, 3):
        small = ring(9, k)
        need(compare(small) == k-2)
        data = ring(600, k)
        cert = local["solve"](data)
        report = check(data, cert)
        print("ring", k, 600, *report)
        need(report == (("non-FC", 1000, 4) if k == 2 else ("FC", 1200, 5)))


def fixtures():
    for name in ("pulaj", "sunflower"):
        f = base / "examples" / name
        data = json.loads(f.with_suffix(".json").read_text())
        sol = local["solve"](data)
        need(sol == json.loads(f.with_suffix(".blocks.json").read_text()))
        print(name, *check(data, sol))
        for t in range(4):
            fake = deepcopy(sol)
            part = fake["blocks"][0]
            b = part[0]
            if t == 0:
                part.pop()
            elif t == 1:
                b["labels"][0] = 1
            elif t == 2:
                b["minima"] = [0]
            elif name == "sunflower":
                b["flow"] = []
            else:
                fake["weights"] = [1]*data["n"]
            try:
                check(data, fake)
            except ValueError:
                continue
            raise ArithmeticError("bad proof accepted")
    print("rejected 8 invalid certificates")


if __name__ == "__main__":
    fixtures()
    large()
    comparisons()
    direct_minimum()
