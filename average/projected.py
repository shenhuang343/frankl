"""Outward-rounded verification with first and second level constraints.

Run from the repository root with python3 -IBS average/projected.py.
"""
import json
import sys
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from layers.verify import LIMIT, SCALE, check, mesh, coefficients
from check_sections import boundary

# score parameter, shadow cap, y / shadow lower bound, y cap, score cap
SPEC = {
    "Q2":  ("2","1/3","0","1",".073"),
    "Q2x": ("2","1/3",".115","1",".063"),
    "Q2a": ("2",".21","0","1",".047"),
    "Q2b": ("2",".23","0","1",".056"),
    "Q2c": ("2",".24","0","1",".059"),
    "H5":  ("5/2","1/3","0",".22",".158"),
    "H3x": ("3/2","1/3",".11","1",".013"),
    "Q9":  ("9/4","1/3","0","1",".115"),
    "Q9a": ("9/4",".27","0","1",".086"),
    "Q9b": ("9/4",".3","0","1",".099"),
    "Q9y": ("9/4","1/3","0",".12",".106"),
    "Q5":  ("5/4","1/3","0","1",".024"),
    "Q5x": ("5/4","1/3",".06","1",".009"),
    "Q5a": ("5/4","1/3",".031","1",".017"),
    "Q5b": ("5/4","1/3",".045","1",".014"),
    "Q1":  ("1","1/3","0","1",".018"),
    "Q1a": ("1","1/3",".017","1",".0134"),
    "Q1b": ("1","1/3",".023","1",".011"),
    "Q1c": ("1","1/3",".027","1",".010"),
}


def interval(a, b, h, w, v, depth, H, tree, second=None):
    check(type(depth) is type(H) is int and 2 <= depth <= 12 and 1 <= H < LIMIT)
    base, grid, _, c = mesh(depth, h, b)
    lower = b*w
    upper = min(v, h)
    lower2 = lower if second is None else b*second
    check(0 <= lower <= upper <= h and lower <= lower2 <= h)
    check(second is None or H >= 2)
    unit = lcm(base, lower.denominator << depth, upper.denominator << depth,
               lower2.denominator << depth)
    x = sorted({i*(unit//base) for i in grid} | {int(lower*unit), int(upper*unit), int(lower2*unit)})
    gap = [boundary(i, unit, depth)-2*i for i in x]
    g = [2*max(0, i-unit//4) for i in x]
    check(min(gap) >= 0)
    good = all(p >= q for p, q in zip(gap, g))
    L = x.index(lower*unit)
    R = x.index(upper*unit)
    n = len(x)
    stack = [(tree, [L]+[x.index(lower2*unit)]*(H-1), [R]+[n-1]*(H-1))]
    worst = None
    leaves = 0
    while stack:
        node, lo, hi = stack.pop()
        if node[0]:
            j, k, left, right = node
            check(type(j) is type(k) is int and 1 <= j <= H and lo[j-1] < k < hi[j-1])
            stack.append((left, lo, [min(i,k) for i in hi[:j]]+hi[j:]))
            stack.append((right, lo[:j-1]+[max(i,k) for i in lo[j-1:]], hi))
            continue
        leaves += 1
        rew, minus, plus = coefficients(a, c, H, node, good)
        best = [0]*n
        for j, (start, stop) in enumerate(zip(lo, hi), 1):
            check(0 <= start <= stop < n)
            if j > 1:
                check(lo[j-2] <= start and hi[j-2] <= stop)
            high = None
            new = [None]*start
            for i in range(start, stop+1):
                value = (best[i]+(rew[j]-rew[j+1])*x[i]
                         -minus[j]*gap[i]+plus[j]*g[i])
                if high is None or high < value:
                    high = value
                new.append(high)
            best = new+[high]*(n-stop-1)
        score = Q(best[-1]+rew[-1]*x[-1], unit*SCALE)
        if worst is None or worst < score:
            worst = score
    return leaves, worst


def table(name, spec=SPEC, folder=ROOT/'projection'):
    params, rows = json.loads((folder/(name+".json")).read_text())
    check(tuple(params) == spec[name])
    a, end, w, v, cap = map(Q, params)
    check(0 < end <= Q(1,3) and 0 <= w <= 1 and v > 0)
    b = Q(0)
    leaves = 0
    worst = Q(0)
    for top, d, H, tree in rows:
        h = Q(top)
        check(b < h <= end)
        count, value = interval(a, b, h, w, v, d, H, tree)
        worst = max(worst, value)
        leaves += count
        b = h
    check(b == end and worst < cap)
    print(name, len(rows), leaves, "upper", worst, "cap", cap)
    return leaves


if __name__ == "__main__":
    count = sum(table(k) for k in SPEC)
    check(count == 1150)
    print("PASS", count, "leaves")
