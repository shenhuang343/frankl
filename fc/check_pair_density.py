"""Exact arithmetic and independent flow checks at the 217/256 threshold."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

here = Path(__file__).resolve().parent
Face = run_path(str(here / "solve.py"))["Face"]
verify = run_path(str(here / "verify.py"))["check"]
nodes = run_path(str(here / "check_pair_face.py"))["VALUES"]
scales = [(F(93, 512), F(1647, 10), F(7, 128)),
          (F(2, 9), F(1080, 7), F(3, 64)),
          (F(39, 128), F(135), None)]


def check_quadratic(left, right, f):
    """Recover an exact quadratic, then include the vertex if necessary."""
    x0, x1, x2 = f(F(0)), f(F(1)), f(F(2))
    a = (x2-2*x1+x0)/2
    b = x1-x0-a
    pts = [left, right]
    if a > 0 and left < -b/(2*a) < right:
        pts.append(-b/(2*a))
    margin = min(map(f, pts))
    assert margin >= 0, (left, right, a, b, x0, margin)
    return margin


def auxiliary():
    # Last point of each interval, slope and intercept of a lower bound on s.
    segments = [(F(1, 32), 5, 0), (F(3, 64), 4, F(1, 32)),
                (F(7, 128), 3, F(5, 64)), (F(1, 16), 1, F(3, 16)),
                (F(1, 8), 2, F(1, 8)), (F(1, 6), 3, 0), (F(2, 9), 0, F(1, 2))]
    for j, (limit, floor, beta) in enumerate(scales[:2]):
        l = F(0)
        checks = []
        for r, slope, offset in segments:
            r = min(r, limit)
            prices = [(floor, 0), (180, 0) if r <= beta else (180+160*beta, -160)]
            if j == 0 and r <= F(1, 6):
                prices.append((180, -F(378, 5)))
            for p, q in prices:
                def margin(x):
                    return 540*(1-x)+floor*(slope*x+offset)-(3+x)*(p+q*x)
                checks.append(check_quadratic(l, r, margin))
            l = r
        assert l == limit
        print("Schedule", j+1, "intervals", len(checks),
              "smallest positive margin", min(x for x in checks if x > 0))
    assert 39*3 < 128
    check_quadratic(F(0), F(39, 128), lambda x: 540*(1-x)+270*x-135*(3+x))


def principal():
    for i in range(8):
        def middle(x):
            t = 64*x-i
            energy = ((1-t)*nodes[i]+t*nodes[i+1]+40*t*(1-t))/4096
            return energy-(F(983, 256)-F(7, 2)*x)*x
        check_quadratic(F(i, 64), min(F(i+1, 64), F(63, 512)), middle)
    assert F(39, 128)-scales[0][0] == F(63, 512)
    assert F(39, 128)-scales[1][0] < F(1, 12)

    def high(x):
        s = F(8, 3)*x+F(1, 16)
        t = (5*x*(1-x)-s)/4
        return (180-F(378, 5)*(F(39, 128)-x))*s+F(378, 5)*t-540*x
    m = check_quadratic(F(9, 64), F(39, 256), high)
    assert m == F(7155, 131072)
    print("Middle schedule, eight grid intervals. Last range, minimum margin", m)


def witness(r, omitted):
    m = 1 << r
    n = r+2
    assert len(omitted) == len(set(omitted)) and 256*len(omitted) <= 39*m
    assert all(0 <= t < m for t in omitted)
    v = [F(2*sum(x >> i & 1 for x in omitted), m) for i in range(r)]
    j = next(j for j, (b, _, _) in enumerate(scales) if max(v, default=0) <= b)
    _, floor, beta = scales[j]
    prices = []
    for x in v:
        values = [floor]
        if j != 2:
            values.append(min(F(180), 180+160*(beta-x)))
        if j == 0 and x <= F(1, 6):
            values.append(180-F(378, 5)*x)
        prices.append(max(values))
    factor = lcm(*(x.denominator for x in prices))
    weights = [int(x*factor) for x in prices]+[270*factor]*2
    rows = [3*m+x for x in range(m) if x not in omitted]
    data = {"n": n, "rows": [[i+1 for i in range(n) if x >> i & 1] for x in rows]}
    cuts = [Face(n, rows, i).cut(weights) for i in range(n)]
    assert all(vec is None for vec, _ in cuts)
    cert = {"kind": "FC", "weights": weights, "flows": [z for _, z in cuts]}
    assert verify(data, cert)[0] == "FC"
    return j+1


def main():
    auxiliary()
    principal()
    count = Counter()
    for r in range(5):
        m = 1 << r
        for k in range(39*m//256+1):
            for omitted in combinations(range(m), k):
                count[witness(r, omitted)] += 1
    print("All faces on at most six marks by schedule", sorted(count.items()))
    samples = Counter()
    for r in range(5, 9):
        m = 1 << r
        for k in range((39*m//256), 0, -1):
            for first in [0, m//2, m-k]:
                samples[witness(r, range(first, first+k))] += 1
    print("Selected faces on seven to ten marks by schedule", sorted(samples.items()))
    assert set(samples) == {1, 2, 3}


if __name__ == "__main__":
    main()
