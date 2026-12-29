"""Verify the stability arithmetic with rationals and test the top-row construction."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import check_models
from check_pairs import LN, UN, ln_unit

C = F(28, 15)+F(146, 87)
assert 16**87 < 5**87*2**146 and C+F(1,5800) == F(709,200)
assert 1+F(5,160) < F(6000,5800)


def initial():
    for m in range(10, 20):
        w = max(4*m-5, (9*m-21)//2)
        assert 2**(400*w-709*m) >= m**(200*m)
        print("small", m, w)


def chords():
    knots = """3 19 12
3.2
3.7 100 53
3.9 53 27
4.15 232 113
5 65 28
5.7 118 47
6.4
6.5 640 237
7.8 649 219"""
    lines = """4 2/3 -1/3000 3.2
3.2 5/12 1/3000 3.2
3.1 .389
3 109/300
2.8 .3151
2.6 103/375
2.4 23/96 -1/5000 6.4
2.17 391/1920 .018 6.4
2.17 391/1920"""
    bounds = []
    for row in knots.splitlines():
        r, *pair = row.split()
        R = F(r)
        if pair:
            n, k = map(int, pair)
            assert 2**n <= R**k
            bounds.append((R, F(n,k)))
        else:
            bounds.append((R, None))
    assert len(bounds) == len(lines.splitlines())+1
    for j, row in enumerate(lines.splitlines()):
        L, Q, *shift = map(F, row.split())
        for R, lg in bounds[j:j+2]:
            if lg is None:
                assert shift[1] == R
                assert R in (F("3.2"), F("6.4"))
                assert L-Q*R+(R == F("6.4")) == F(28,15)
                print(L, R, "exact contact")
            else:
                goal = C+shift[0]*(R-shift[1]) if shift else F(709,200)
                diff = lg+L-Q*R-goal
                assert diff > 0
                print(L, R, "margin", diff)
    assert F(23,96)-F(391,1920) == F(23,640)
    assert F(23,640) < 3*F(".018")
    assert F(23,96)-F(479,2000) == F(1,12000)
    assert F("5.7")/12000 > F(1,5800) and F("6.4")/36000 > F(1,5800)
    assert 30+F(5,32)*5000 < 6000


def examples():
    # Compute with exact counts even when the full cube is too large to list.
    for t in (4, 6, 10, 20, 40, 60):
        s, m, w, _ = check_models.filled(t, 0)
        size = 2**s
        assert 16*m == 5*size
        if t <= 6:
            family = check_models.make(t, 0, True)
            assert 0 not in family and size-1 in family
            assert sum(x.bit_count() for x in family) == w
        for k in range(1, 65):
            count = m+k
            total = w+k*s+k*(k+1)//2
            if t <= 6:
                top = (size << k)-1
                assert all((x | top) == top for x in family)
                family.add(top)
                assert len(family) == count and sum(x.bit_count() for x in family) == total
                assert len([x for x in family if x.bit_length() > s]) == k
            assert F(count, size << k)-F(5,16*2**k) == F(k, size << k)
            # Bound the actual change in G from above and below.
            prev = total-(s+k)
            l, u = ln_unit(F(count, count-1))
            change = F(total,count)-F(prev,count-1)
            assert -(s+k-1)/F(count)-1/(2*LN*(count-1)) <= change-u/(2*LN)
            assert change-l/(2*UN) <= F(s+k,count-1)
        print("start", s, m, w, "after 64 steps", s+64, count, total)


if __name__ == "__main__":
    initial()
    chords()
    examples()
    print("PASS")
