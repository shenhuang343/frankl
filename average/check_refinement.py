"""Check both languages, Lean, the small-face tests, the two certificate
calculations and an independent rational subdivision for the three lines.
Run python3 -IBS average/check_refinement.py from the repository root.
"""
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
import json
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import projected
import projected_exact
import check_pairs

THIRD = F(1, 3)
DIRECTORY = ROOT/"refinement"


def parse(language, names):
    table = {}
    for row in (ROOT/language).read_text().splitlines():
        cells = [v.strip() for v in row.strip("|").split("|")]
        if cells[0] in names:
            key, *data, count = cells
            assert len(data) == 7 and key not in table
            table[key] = (list(map(F, data)), int(count))
    assert set(table) == names
    return table


def lean(data):
    u, lo, hi, a, z, y, c = data

    def fmt(v):
        return str(v) if v.denominator == 1 else f"({v})"

    tests = []
    if lo:
        tests.append(f"N ≤ {fmt(1/lo)}*h")
    if hi < THIRD:
        tests.append(f"h ≤ {fmt(hi)}*N")
    if a:
        tests.append(f"{fmt(a)}*h ≤ y")
    if z > a:
        tests.append(f"{fmt(z)}*h ≤ z")
    if y < 1:
        tests.append(f"y ≤ {fmt(y)}*N")
    return " → ".join(tests + [f"{fmt(u)}*b-T ≤ {fmt(c)}*N"])


def cpp(data):
    u, lo, hi, a, z, y, c = data

    def test(left, p, right, q):
        def term(k, var):
            return var if k == 1 else f"{k}*{var}"
        return term(p, left)+"<="+term(q, right)

    tests = []
    if lo:
        tests.append(test("N", lo.numerator, "h", lo.denominator))
    if hi < THIRD:
        tests.append(test("h", hi.denominator, "N", hi.numerator))
    if a:
        tests.append(test("h", a.numerator, "y", a.denominator))
    if z > a:
        tests.append(test("h", z.numerator, "z", z.denominator))
    if y < 1:
        tests.append(test("y", y.denominator, "N", y.numerator))
    prefix = "if ("+" && ".join(tests)+") " if tests else ""
    return prefix+f"require({100000*u}*j-100000*t<={100000*c}*N);"


def check_table():
    names = {p.stem for p in DIRECTORY.glob("*.json")}
    data = parse("refinement.md", names)
    assert data == parse("refinement-zh.md", names)
    src = (ROOT.parent/"formal/Frankl/BlockCharts.lean").read_text()
    struct = src.split("structure Charts (N h y z b T : ℝ) : Prop where\n")[1].split("\n\n")[0]
    assert struct == "\n".join(f"  {k} : {lean(v)}" for k, (v, _) in data.items())
    src = (ROOT/"all_faces.cpp").read_text()
    for k, (v, _) in data.items():
        assert src.count("        "+cpp(v)+"  // "+k+"\n") == 1
    print("matched both expositions, Charts and all_faces")
    return data


def outward(name, args):
    params, parts = json.loads((DIRECTORY/(name+".json")).read_text())
    assert list(map(F, params)) == args
    u, l, r, x, z, y, c = args
    assert 0 <= l < r <= THIRD and 0 <= x <= z <= 1 and 0 < y <= 1
    n = 0
    worst = None
    for top, d, H, tree in parts:
        h = F(top)
        assert l < h <= r
        k, q = projected.interval(u, l, h, x, y, d, H, tree, z)
        assert q < c
        worst = q if worst is None else max(worst, q)
        l = h
        n += k
    assert l == r
    print(name, n, "rounded upper", worst, "below", c)
    return n


def certificates(data):
    total = 0
    for name, (args, count) in data.items():
        assert count == outward(name, args)
        assert count == projected_exact.check(name, args, DIRECTORY)
        total += count
    assert total == 2000 and len(data) == 33
    print(len(data), "bounds", total, "leaves")


def faces(data, L):
    # D rules depend on upper bounds for h and y and a lower bound for x.
    # B rules depend on lower bounds for a and z.
    B, D = [], []
    for k, ((u, lo, hi, a, z, y, c), _) in data.items():
        if u == L:
            assert lo == 0 and z == a
            D.append((hi, y, a, c))
        if u == L-1:
            assert hi == THIRD and y == 1
            assert lo == 0 or (lo == F(1,64) and k in ("B17n", "B40n")
                               and a >= F(".04") and c == 0)
            B.append((a, z, c))
    if L == F("2.17"):
        # Also cover y >= 0.115 with the analytic D bound.
        D.append((THIRD, 1, 0, F(".094")))
        D.append((THIRD, 1, F(".12"), F(".09125")))
        assert (THIRD, F(".115"), 0, F(".094")) in D
        assert (THIRD, F(".115"), F(".12"), F(".09125")) in D
    else:
        D.append((THIRD, 1, 0, (7*L-13)/24))
        if L == F("2.4"):
            B.append((F(0), F(0), F(".0276")))
        else:
            assert L == F("2.6")
            B.extend([(F(0), F(0), F(".03684")), (F(".11"), F(".11"), F(".0255"))])
    return B, D


def loss(L, x):
    return (max(0, min(F(1,30), F(19,240)-x/2)) +
            (L-2)*max(0, F(1,10)-x/2))


def verify_line(data, L, r, price):
    assert (L/3+r)/4 == price
    B, D = faces(data, L)
    hs = sorted({F(0), THIRD} | {u for u, _, _, _ in D})
    ys = sorted({F(0), THIRD} | {v for _, v, _, _ in D if v < THIRD})
    n, worst = 0, None
    strict = []
    for h0, h1 in pairwise(hs):
        for y0, y1 in pairwise(ys):
            l = max(h0, y0)
            if l > h1:
                continue
            # The B gates turn on where lx+max(y0,lx) reaches 2a
            # and x+max(y0,lx) reaches 2z. Include both linear pieces.
            knots = {F(0), THIRD} | {q for _, _, q, _ in D}
            for a, z, _ in B:
                if l:
                    knots.update({(2*a-y0)/l, a/l})
                knots.update({2*z-y0, 2*z/(1+l)})
            for x, t in pairwise(sorted(s for s in knots if 0 <= s <= THIRD)):
                y = max(y0, l*x)
                b = min(c for i, j, c in B if 2*i <= l*x+y and 2*j <= x+y)
                d = min(c for u, v, q, c in D if h1 <= u and y1 <= v and q <= x)
                margin = r+loss(L, t)-2*b-d
                assert margin >= 0, (L, l, y0, x, t, b, d)
                worst = margin if worst is None else min(margin, worst)
                if L == F("2.4") and y1 <= F(".22"):
                    strict.append(margin)
                n += 1
    if L == F("2.4"):
        assert len(strict) == 106 and min(strict) == F(1,1875)
        assert r-min(strict) <= F(79,500)
        print("small singleton case", len(strict), "boxes, margin", min(strict))
    print("line", L, price, n, "boxes, minimum weak margin", worst)


def endpoints():
    C = F(709, 200)
    bounds = [(F("2.6"), F(103,375)), (F("2.4"), F(23,96)),
              (F("2.17"), F(391,1920))]
    knots = [(F(5), 65, 28), (F("5.7"), 118, 47),
             (F("6.4"), None, None), (F("7.8"), 649, 219)]
    for (L, D), ends in zip(bounds, pairwise(knots), strict=True):
        for R, n, k in ends:
            if n is None:
                assert 1+L-D*R == F(28,15)
                print(L, R, "exact contact")
            else:
                assert R**k >= 2**n
                gap = F(n,k)+L-D*R-C
                assert gap > 0
                print(L, R, "margin", gap)
    # The last interval starts a little earlier than the unshifted 8 rule.
    rules = list(check_pairs.old.scores())+[("P", F(3,2), F(3), F(".03"))]
    grid = list(map(F, check_pairs.old.COLUMNS.split()))
    assert grid[0] == 0 and grid[-1] == 11 and grid == sorted(set(grid))
    margin = F(100)
    for x, y in pairwise(grid):
        price = y*check_pairs.upper(1+1/y)
        cap = min(z for _, t, c, z in rules if t == F(3,2) and c <= max(3,x))
        for R in (F("7.8"), F(22)):
            margin = min(margin, F(5,2)+check_pairs.lower(R)-price-cap*(1+y)*R/2-C)
    assert margin > 0
    print(len(grid)-1, "ratio intervals, margin", margin)
    for R in (F("7.8"), F(8)):
        assert F(5,2)+check_pairs.lower(R)-F(9,4)*F(8,15)-F(".03")*F(13,4)*R/2 >= F("3.87")
    assert F(13,9)**15 <= 2**8
    for a in range(10):
        b = 13-a
        v = 4*(a-1) if a <= 4 else 8*a-12-a*check_pairs.upper(a)
        assert v+F("3.87")*b-F(".074")*a > C*(a+b)
    for m in range(9,13):
        w = 4*m-5 if m >= 10 else 30
        assert ((16*m)**(15*m)*2**(28*m) < 5**(15*m)*2**(30*w)) == (m >= 10)
    print("small lower faces, cutoff and initial counts verified")


if __name__ == "__main__":
    table = check_table()
    certificates(table)
    verify_line(table, F("2.6"), F(".232"), F(103,375))
    verify_line(table, F("2.4"), F(19,120), F(23,96))
    verify_line(table, F("2.17"), F(".09125"), F(391,1920))
    endpoints()
    print("PASS")
