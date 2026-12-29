"""Rational backwards check of the shadow and level constraints.

Only the JSON witnesses and the independent formulas in layers/exact.py
are required.  Run from the repository root with
python3 -IBS average/projected_exact.py
"""
import json
import sys
from fractions import Fraction as F
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from layers import exact as e

if not __debug__:
    raise RuntimeError("Enable assertions")

# u, maximum shadow density, minimum projected fraction, maximum first
# level, target. All entries except stars are in ten-thousandths.
DATA = """Q2 20000 * 0 10000 730
Q2x 20000 * 1150 10000 630
Q2a 20000 2100 0 10000 470
Q2b 20000 2300 0 10000 560
Q2c 20000 2400 0 10000 590
H5 25000 * 0 2200 1580
H3x 15000 * 1100 10000 130
Q9 22500 * 0 10000 1150
Q9a 22500 2700 0 10000 860
Q9b 22500 3000 0 10000 990
Q9y 22500 * 0 1200 1060
Q5 12500 * 0 10000 240
Q5x 12500 * 600 10000 90
Q5a 12500 * 310 10000 170
Q5b 12500 * 450 10000 140
Q1 10000 * 0 10000 180
Q1a 10000 * 170 10000 134
Q1b 10000 * 230 10000 110
Q1c 10000 * 270 10000 100"""


def backwards(row):
    name, *words = row.split()
    args = [F(1, 3) if word == "*" else F(int(word), 10000) for word in words]
    return check(name, args, ROOT/"projection")


def check(name, args, folder):
    if len(args) == 5:
        u, cap, minimum, bound, target = args
        start, min_two = F(0), minimum
    else:
        u, start, cap, minimum, min_two, bound, target = args
    assert 0 <= start < cap <= F(1, 3) and 0 <= minimum <= min_two <= 1
    stated, parts = json.loads((folder/(name+".json")).read_text())
    assert list(map(F, stated)) == args
    lo = start
    count = 0
    worst = None
    for value, depth, H, tree in parts:
        hi = F(value)
        assert 0 <= lo < hi <= cap and type(H) is type(depth) is int and 1 <= H < e.N
        c, unit, (original, _, _) = e.grid(depth, lo, hi)
        lower = minimum*lo
        upper = min(hi, bound)
        lower2 = min_two*lo
        assert lower <= upper and lower <= lower2 <= hi
        assert H >= 2 or len(args) == 5
        knots = sorted({F(i, unit) for i in original} | {lower, lower2, upper})
        minorant = [e.minor(x, depth)-2*x for x in knots]
        addition = [max(F(0), 2*x-F(1, 2)) for x in knots]
        assert min(minorant) >= 0
        scale = lcm(*(v.denominator for v in knots+minorant+addition))
        points = tuple(tuple(int(scale*v) for v in a) for a in (knots, minorant, addition))
        left = [0]*H
        right = [len(knots)-1]*H
        left[0], right[0] = knots.index(lower), knots.index(upper)
        if H >= 2:
            left[1] = knots.index(lower2)
        queue = [(tree, left, right)]
        while queue:
            node, x, y = queue.pop()
            if node[0] == 0:
                val = e.leaf(u, c, H, node, points, x, y)
                assert val is not None and val < target*scale
                count += 1
                worst = val/scale if worst is None else max(worst, val/scale)
            else:
                j, k, first, second = node
                assert type(j) is type(k) is int and 1 <= j <= H and 0 < k < len(knots)-1
                x1, y1 = x.copy(), y.copy()
                x1[j-1] = max(x1[j-1], k)
                y1[j-1] = min(y1[j-1], k)
                queue.extend(((first, x, y1), (second, x1, y)))
        lo = hi
    assert lo == cap and worst < target
    print(name, count, "exact upper", worst, "below", target)
    return count


if __name__ == "__main__":
    total = sum(map(backwards, DATA.splitlines()))
    assert total == 1150
    print("PASS", total, "leaves")
