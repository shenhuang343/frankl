"""Independent integer and rational checks for the extremal projections."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, comb
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

optimum = run_path(str(Path(__file__).with_name("check_pair_optimum.py")))


def estimates():
    b = F('23.5')
    arc, quadratic, moment = (optimum[x] for x in ["arc", "quadratic", "moment"])
    # Removing a nonempty residual piece, then a single point.
    assert (12+F(74, 7)) < F(39, 40)*b
    # At the threshold the limiting slack is smaller than 1/128 or equal to it.
    arc("slack", F(15, 256), F(31, 512), 24, lambda x: F(1, 128)-100*x)
    delta = F('.009')
    assert F(1, 128)*F(40, 39) < delta
    assert (1-delta-F('.26')*F(11, 4))*F('.03') > F(1, 128)
    assert F(1, 16)+F(3, 2)*F('.03') < F('.11')
    arc("improved", 0, F('.11'), b, lambda y: -74*y)
    assert F('.26')/12+F('.03') < 1
    # Volume bound with 27/32 in place of the limit.
    cap = F(5, 16)
    arc("floor", 0, cap, F(75, 4), lambda t: 75*(1-t)-F(75, 4)*(3+t))
    assert cap-F(1, 12) <= F('.23')
    quadratic("exclusion", F(1, 12), F(57, 512), lambda u:
              (25-18*(cap-u))*(u+F(1, 4))+18*moment(u, u+F(1, 4))-75*u, True)
    for k, top, side, floor in [(58, F('.201'), F('.05'), 13),
                                (73, F('.171'), F('.054'), 14), (78, F(9, 56), F(15, 256), 16)]:
        assert cap-F(k, 512) <= top and side*256 >= floor-1
    assert cap-F(58, 256) <= F('.091') and cap-F(73, 256) <= F('.05')
    # With three fixed directions the two successive bounds are discrete.
    assert cap-(F(1, 4)+F('.05'))/2 <= F('.171')
    assert F('.054')*256 > 13 and cap-(F(1, 4)+F(14, 256))/2 <= F(9, 56)
    print("Additional rational intervals", sum(optimum["S"].values()))


@lru_cache(None)
def phi(n, k):
    assert 0 <= k <= 1 << n
    return n*k-2*sum(z.bit_count() for z in range(k))


def split(n, k, upper, q):
    """A split of a piece of size k in dimension n+1."""
    lower, d, t = k-upper, k-2*upper, 2 << n
    if not (0 <= upper <= lower <= t//2):
        return False
    boundary = d + phi(n, upper) + phi(n, lower)
    return boundary < q and 45*k*(t-k) <= (9*t+q+30*d)*q


def residual():
    count, possible, final, three = 0, 0, [], []
    for k in range(58, 81):
        if k <= 72:
            b, h, threshold = 22, F('24.4'), 13
        elif k <= 77:
            b, h, threshold = 23, 25, 14
        else:
            b, h, threshold = F('23.5'), 25, 16
        if k <= 64:
            q = ceil(F((75-3*h)*k, b))
            assert q <= 6
            if phi(6, k) < q:
                three.append(k)
        for c in range(3):
            n, q = 8-c, ceil(F((75-c*h)*k, b))
            for l in range(41):
                count += 1
                if l < threshold or not split(n, k, l, q):
                    continue
                possible += 1
                z, d = k-l, k-2*l
                v = q-d-phi(n, l)
                if c < 2 and not any(z-2*j <= d and split(n-1, z, j, v) for j in range(z//2+1)):
                    continue
                final.append((c, k, l, q))
    assert count == 2829 and possible == 24
    assert final == [(2, 80, 16, 86)] and three == [64]
    print("Three fixed directions, scaled sizes", three)
    print("Other cases tested", count, "passing first split", possible, "survivors", final)
    table = [16-2*l+phi(7, l)+phi(7, 16-l) for l in range(9)]
    assert all(x >= 69 for x in table[1:-1])
    print("Split bounds at size 16", table)
    assert 24*64+2*16 < 100*16 <= 24*69

def choices(m):
    n = 1 << m
    cube = (1 << n)-1
    bits = [sum(1 << x for x in range(n) if x >> i & 1) for i in range(m)]
    recorded = set()
    for i in range(m):
        coords = set(range(m))-{i}
        for j, k in combinations(coords, 2):
            low = (bits[j] | bits[k]) & ~bits[i]
            for w, x, y, z in combinations(coords, 4):
                high = (bits[w] | bits[x] | bits[y] | bits[z]) & bits[i]
                mask = low | high
                assert mask & ~cube == 0
                assert mask.bit_count()*32 == 27*n
                assert mask not in recorded
                recorded.add(mask)
    assert len(recorded) == m*comb(m-1, 2)*comb(m-1, 4)
    return len(recorded)

def main():
    estimates()
    residual()
    sizes = [choices(r) for r in range(5, 10)]
    print("Distinct projections at 7 through 11 marks", sizes, "total", sum(sizes))


if __name__ == "__main__":
    main()
