"""Recompute the rational bounds and all 22 linear combinations for 11/6.

Only the Python standard library is needed. The 50 input inequalities
have separate checks, starting with check_mean.py and ending at check_signs.py.
"""
from fractions import Fraction as F
from functools import cache
from itertools import product
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parent / "formal" / "Frankl"
sys.path.insert(0, str(ROOT))
import check_signs as old

# All numbers below are exact. Columns follow the tables in adjacent.md.

LINES = """2 2.5 0.3781 0.0754 0.448
2.5 3 0.4019 0.0658 0.457
3 3.5 0.4228 0.0588 0.462
3.5 4 0.4402 0.0538 0.463
4 5 0.4636 0.0482 0.444
5 6 0.4888 0.0431 0.406
6 7 0.5073 0.04 0.344
7 8 0.5191 0.0383 0.258"""

RATES = """7.5 3.5106
8 3.5694
8.5 3.6225
9 3.6706
10 3.7536
10.5 3.7894
11 3.8218
11.5 3.8511
12 3.8774
12.5 3.9011
13.5 3.9416
14.5 3.9734
15 3.9866
16 4"""

PLANES = """6 7.5 5 0.37927 0.2028 -0.1107
6 8 5 0.37927 0.1602 -0.09651
6 9 5 0.37927 0.085 -0.07143
6 9 6 0.6423 0.085 -0.11952
6 10 6 0.6423 0.0205 -0.09803
7.5 8.5 5 0.37927 -0.0526 -0.0426
8 8.5 5 0.37927 -0.1007 -0.03128
8 10.5 7 0.86469 -0.2446 -0.07774
8 12.5 8 1.05731 -0.3554 -0.07581
8 13.5 9 1.22725 -0.402 -0.08419
8 14.5 10 1.37927 -0.444 -0.08972
8.5 9 6 0.6423 -0.1857 -0.05937
9 20 6 0.6423 -0.7273 0.06099
10 20 6 0.6423 -0.8219 0.07045
10 20 7 0.86469 -0.8219 0.0361
10.5 11 7 0.86469 -0.4831 -0.03231
10.5 24 9 1.22725 -0.9646 0.01361
11 11.5 7 0.86469 -0.548 -0.02051
11.5 12 7 0.86469 -0.6114 -0.00949
12 12.5 8 1.05731 -0.6719 -0.02517
12 24 8 1.05731 -1.0849 0.04367
12.5 14.5 8 1.05731 -0.8054 -0.00381
12.5 14.5 9 1.22725 -0.8054 -0.02384
12.5 24 8 1.05731 -1.1208 0.04666
12.5 24 9 1.22725 -1.1208 0.02663
13.5 15 9 1.22725 -0.8866 -0.0124
13.5 24 9 1.22725 -1.1875 0.03218
14.5 16 10 1.37927 -0.985 -0.0151
14.5 24 10 1.37927 -1.2483 0.02122
15 24 10 1.37927 -1.2767 0.02359"""

PANELS = """2 2.5 6 20 8 10.5 lo mid snd bu bp7
2 2.5 6 8.5 10.5 11 mid snd bu bz bp7
2 2.5 6 8.5 11 11.5 mid snd bu bz bp7
2 2.5 6 8.5 11.5 12 mid snd bu bz bp7
2 2.5 6 7.5 12 24 mid fst au ap5 bz bp8
2 2.5 7.5 8.5 12 12.5 fst az ap5 bu bz bp8
2 2.5 7.5 8.5 12.5 24 hi fst az ap5 bz bp8
2 2.5 8.5 20 10.5 24 hi fst al az bz bp9
2.5 3 6 20 8 12.5 lo mid snd bu bp8
2.5 3 6 8 12.5 14.5 mid fst au ap5 bz bp8
2.5 3 8 8.5 12.5 14.5 fst au az ap5 bz bp9
2.5 3 8.5 9 12.5 14.5 fst az ap6 bu bz bp9
2.5 3 6 9 14.5 24 mid fst au ap5 bl bz
2.5 3 9 20 12.5 24 hi fst al az bz bp9
3 3.5 6 20 8 13.5 lo mid snd bu bp9
3 3.5 6 9 13.5 24 lo fst au ap6 bz bp9
3 3.5 9 20 13.5 15 fst az ap6 bu bz bp9
3 3.5 9 20 15 24 hi fst az ap6 bz bp10
3.5 4 6 20 8 14.5 lo mid snd bu bp10
3.5 4 6 10 14.5 24 lo fst au ap6 bz bp10
3.5 4 10 20 14.5 16 fst al az ap6 bu bp10
3.5 4 10 20 16 24 hi fst az ap7 bz"""


def rows(raw):
    return [tuple(map(F, line.split())) for line in raw.splitlines()]


def panels():
    for line in PANELS.splitlines():
        words = line.split()
        yield tuple(map(F, words[:6])), words[6:]


def lean(name, pattern):
    text = (LEAN / (name + ".lean")).read_text()
    return [tuple(F(x.strip("()")) for x in s.split())
            for s in re.findall(pattern, text, re.M)]


def statements():
    assert lean("PairWindows", r"^lemma line\d+ : Line (.*) := by") == rows(LINES)
    t = lean("PairRates", r"^  \| p\d+ : Threshold (.*)$")
    assert [(2*l, r) for l, r, _ in t] + [(16, 4)] == rows(RATES)
    p = lean("SlicePlanes", r"^lemma plane\d+ : Plane (.*) := by")
    assert p == [(l, u, a, b, c) for l, u, i, a, b, c in rows(PLANES)]
    cases = lean("PairCases", r"\(p : Panel m N y z (.*)\) :$")
    assert cases == [box for box, terms in panels()]
    for path in ("adjacent.md", "adjacent-zh.md"):
        text = (ROOT / path).read_text()
        for sheet in (LINES, RATES, PLANES, PANELS):
            def cells(s):
                return s.split(maxsplit=6) if sheet == PANELS else s.split()
            table = "\n".join("| " + " | ".join(cells(s)) + " |"
                              for s in sheet.splitlines())
            assert text.count(table) == 1, (path, sheet.splitlines()[0])
    print("tables agree with both expositions and the Lean parameters")


def ln_unit(x):
    """For 1 <= x <= 2 use 2 atanh((x-1)/(x+1)) and a geometric tail."""
    assert 1 <= x <= 2
    z = (x-1) / (x+1)
    s = sum(2*z**(2*j+1)/(2*j+1) for j in range(20))
    return s, s + 2*z**41/(41*(1-z*z))


LN, UN = ln_unit(F(2))
E0, E1 = F("1.44269"), F("1.4427")
assert 0 < LN < UN and E0 < 1/UN < 1/LN < E1
SCALE = 2**42


@cache
def logs(x):
    x = F(x)
    assert x > 0
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < F(2)**k:
        k -= 1
    l, u = ln_unit(x/F(2)**k)
    return k+F((l*SCALE)//UN, SCALE), k-F((-u*SCALE)//LN, SCALE)


def lower(x):
    return logs(x)[0]


def upper(x):
    return logs(x)[1]


def diagonal(t):
    return F(7, 2)*t + (2-t)*lower(t) - (1-t)*upper(1-t)


def lines():
    end = 2
    assert upper(6)+upper(3)/2 < F(7, 2)
    for d, D, u, v, w in rows(LINES):
        assert d == end < D and 0 < w < 1
        end = D
        k = w/(1-w)
        a, b = u+v*d, u+v*D
        assert 0 < a < b < 1
        mid = (d+D)/2
        A = diagonal(a)-upper(mid)-E0*(d-mid)/mid
        B = diagonal(b)-upper(mid)-E1*(D-mid)/mid
        assert min(A, B) > 0
        p = a-k*(1-a)
        assert p > 0
        g = F(3, 2)-2*k-upper(b/(1-b))+E0
        h = E0/(1-a)
        const, slope, lead = g*p, g*k+h*p-2*E1*k, h*k
        assert lead > 0
        least = const - min(slope, 0)**2/(4*lead)
        assert least > 0
        print("line", d, D, "log margins", A, B, "quadratic margin", least)
    assert end == 8


def increments():
    faces = list(old.scores())+[("P", F(3, 2), F(3), F(".03"))]
    grid = list(map(F, old.COLUMNS.split()))
    assert grid[0] == 0 and grid[-1] == 11 and grid == sorted(set(grid))
    assert len(rows(RATES)) == 14
    for l, r in rows(RATES):
        assert 0 < l < 22 and r <= 4
        gap = F(10)
        for x, y in zip(grid, grid[1:]):
            price = y*upper(1+1/y)
            cap = min(z for _, t, c, z in faces if t == F(3, 2) and c <= max(3, x))
            for R in (l, F(22)):
                gap = min(gap, F(5, 2)+lower(R)-price-cap*(1+y)*R/2-r)
        assert gap > 0
        print("rate", l, r, "margin", gap)


def planes():
    data = {}
    for l, u, i, p, q, s in rows(PLANES):
        assert 0 < l < u and i > 0 and i.denominator == 1
        assert p >= upper(i)-F(1, 2)-E0
        for z in (l, u):
            assert 2/z*(F(1, 2)-q-lower(z/2)) <= s-F(".03")-E1/i
        key = (l, u, int(i))
        assert key not in data
        data[key] = (p, q, s)
    assert len(data) == 30
    print(len(data), "chords and tangents")
    return data


def coverage(boxes):
    """Check all closed grid cells, including both endpoints of every axis."""
    assert len(boxes) == len(set(boxes)) == 22
    cells = []
    for j, span in enumerate([(2, 4), (6, 20), (8, 24)]):
        axis = sorted({x for box in boxes for x in box[2*j:2*j+2]})
        assert (axis[0], axis[-1]) == span
        assert all(b[2*j] < b[2*j+1] for b in boxes)
        cells.append(list(zip(axis, axis[1:])))
    count = 0
    used = set()
    for cell in product(*cells):
        hits = [b for b in boxes if all(b[2*j] <= lo < hi <= b[2*j+1]
                                        for j, (lo, hi) in enumerate(cell))]
        assert len(hits) == 1
        used.add(hits[0])
        count += 1
    assert used == set(boxes)
    print(len(boxes), "panels cover", count, "closed cells")


class Vector(tuple):
    """Linear forms in N, X, Y, Z, b, c, m. Each row has right side zero."""
    def __add__(self, other):
        return Vector(x+y for x, y in zip(self, other))

    def __sub__(self, other):
        return Vector(x-y for x, y in zip(self, other))

    def __rmul__(self, k):
        return Vector(F(k)*x for x in self)


def system(box, data):
    N, X, Y, Z, b, c, m = (Vector(F(i == j) for i in range(7)) for j in range(7))
    d, D, l, u, r, v = box
    lines = {(x, y): (s, t, w) for x, y, s, t, w in rows(LINES)}
    rates = dict(rows(RATES))

    def line(j, low, high):
        s, t, w = lines[j*d, j*D]
        return low + w*(high-low) - s*m - t*j*N

    ans = {"lo": d*m-N, "hi": N-D*m, "mid": b-F(1, 2)*Y,
           "fst": line(1, X, Y), "snd": line(2, Y, Z)}
    for id_, low, high, x, y, a0, a1, n in (
            ("a", l, u, X, Y, F(1, 2)*X, b, N),
            ("b", r, v, Y, Z, b, c, 2*N)):
        ans[id_+"l"] = low*y-2*n
        ans[id_+"u"] = 2*n-high*y
        if low in rates:
            ans[id_+"z"] = a1-a0-(4-rates[low])*(y-x)
        for (L, U, i), (p, q, s) in data.items():
            if (L, U) == (low, high):
                ans[id_+"p"+str(i)] = a1-a0-p*x-q*y-s*n
    return ans


def multipliers(forms):
    """Recover a positive linear combination by exact elimination."""
    n = len(forms)
    assert 1 <= n <= 6 and all(len(v) == 7 for v in forms)
    goal = [F(0)]*5+[F(1)]
    A = [[v[i] for v in forms] + [goal[i]] for i in range(6)]
    for j in range(n):
        k = next(i for i in range(j, 6) if A[i][j])
        A[j], A[k] = A[k], A[j]
        A[j] = [x/A[j][j] for x in A[j]]
        for i in range(6):
            if i != j:
                A[i] = [x-A[i][j]*y for x, y in zip(A[i], A[j])]
    weights = [row[-1] for row in A[:n]]
    assert min(weights) > 0
    # Recheck against the original rows, independent of the elimination.
    total = [sum(w*x for w, x in zip(weights, col)) for col in zip(*forms)]
    assert total[:6] == goal
    rhs = -total[6]
    assert rhs < F(1, 3)
    return weights, rhs


def linear(data):
    cases = list(panels())
    coverage([box for box, _ in cases])
    worst = 0
    for i, (box, names) in enumerate(cases):
        assert len(names) == len(set(names))
        forms = system(box, data)
        weights, rhs = multipliers([forms[k] for k in names])
        print("panel", i, "bound", rhs, "weights",
              *[k+"="+str(w) for k, w in zip(names, weights)])
        worst = max(worst, rhs)
    print("maximum", worst, "margin", F(1, 3)-worst)
    assert worst == F(50438476395831459, 151726171105100000)


def small(data):
    for m in range(5, 31):
        d = (m-1)//2
        n = d+1-(m-d+1)//2
        assert 2**n < m if m <= 8 else n*d < 4*m-4
    for a in range(5, 10):
        assert 12-4*a+a*upper(a) < F("4.6")
    # Divide each inequality by m, then use m >= 31.
    p, q, s = data[6, 8, 5]
    assert p >= 0 and q >= F(".056") and s <= 0
    assert (F("4.6")+9*p)/31+q-F(".056")+F(".13")+2*s < F(1, 3)
    assert F("4.6")/31+F(".13")+F(".074")*2/3 < F(1, 3)
    k = 4-dict(rows(RATES))[F("10.5")]
    assert k >= F(".13") and F("4.6")/31+F(".13")*2/3+k/3 < F(1, 3)
    print("short families and the three bounds at X <= 9")


def examples():
    for m in (64, 128, 731, 1024):
        for n in (m, m+1):
            value = n**(3*n)*2**(11*n)
            w = (value.bit_length()+5)//6
            assert 2**(6*(w-1)) <= value < 2**(6*w)
            print("total", m, n, w)


if __name__ == "__main__":
    statements()
    lines()
    increments()
    data = planes()
    linear(data)
    small(data)
    examples()
    print("PASS")
