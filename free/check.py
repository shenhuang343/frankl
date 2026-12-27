"""Verify all free-set certificates with integer arithmetic."""
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import local
import stars
import system

SCALE = 10**10
# (size n, hitting number d, p, q, rich, top guaranteed, max family size)
# The charge subtracted per row is p/q.
CASES = ((11, 6, 49, 10, True, True, 900),
         (13, 7, 469, 100, True, True, 900),
         (15, 8, 0, 1, True, False, 900),
         (16, 8, 3, 1, True, True, 770),
         (18, 9, 0, 1, False, False, 900))


def load(n, side):
    return json.loads((HERE / "weights" / f"{n}-{side}.json").read_text())


def lower(target, rows, weights):
    cost = {x: w*SCALE for x, w in target.items()}
    table = dict(weights)
    assert len(table) == len(weights)
    assert all(type(i) is int and type(w) is int and w > 0 for i, w in weights)
    size = 0
    for i, row in enumerate(rows):
        size += 1
        if (w := table.pop(i, 0)) > 0:
            for x, a in row.items():
                assert type(a) is int
                cost[x] = cost.get(x, 0)+a*w
    assert not table
    return size, len(weights), cost.pop((), 0)+sum(min(0, a) for a in cost.values())


def check():
    local.check()
    stars.check()
    for j in range(1, 10):
        assert system.FLOOR[j] == min(n for n in range(19) if n-system.free(n) >= j)
    for n, d, p, q, rich, top, end in CASES:
        goal = system.target(n, p, q, True)
        a, b, z = lower(goal, system.interior(n, d, rich), load(n, "in"))
        print(n, "internal, rows, prices, scaled bound", a, b, z)
        if p:
            a, b, out = lower(system.target(n, p, q, False),
                              system.exterior(n, d), load(n, "out"))
            assert out >= 0
            print(n, "external, rows, prices, scaled bound", a, b, out)
        # Empty row loses p. An adjoined top, if needed, loses nq-p.
        total = -(-z // SCALE)-p-(0 if top else n*q-p)
        margin = min(total+p*m-q*n*((m-1)//2) for m in range(1, end+1))
        print(n, "total surplus numerator, denominator, sizes, least contradiction",
              total, q, end, margin)
        assert margin > 0
    # n - 9 >= ceil(n/2) for n >= 19 by adding two columns at a time.
    assert 19-9 == 10 and 20-9 > 10 and 2**10-1 > 900
    print("Passed")


if __name__ == "__main__":
    check()
