"""A signed projection in fourteen columns. All rounding uses rationals."""
from fractions import Fraction as Q
from itertools import product
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from dense import verify, exact


def caps():
    dims = range(10, 15)
    values, check = [], []
    front, back = [], []
    opts = verify.options()
    # The eighth interval can serve as a lower witness only when seven
    # columns have been selected. No eighth-section price is used then.
    assert all(not x[5] or x[5] <= 7 for row in opts for x in row)
    for _, box, first in verify.cells():
        price, _ = verify.choose(opts, box, first)
        full = tuple(verify.rounded(n, box, price) for n in dims)
        values.append(full)
        score = 8*full[-1]-107
        prefix = [score]
        for j in range(12, 8, -1):
            score -= (8*j-37)*((1 << (14-j))//3)
            prefix.append(score)
        if box[8][1] == Q(1, 3):
            prefix.append(score-min((512*price[8])//1, 27*21))
        front.append(prefix)
    rows, cuts = exact.statements()
    for box in product(*(exact.pieces(points) for points in cuts)):
        prices = exact.optimum(box, rows)
        check.append(tuple(exact.integer_bound(n, box, prices) for n in dims))
        score, prefix = 0, []
        for j in range(1, 13):
            size = 2**(14-j)
            step = 16 if j == 3 else 1
            v = step*((8*size*prices[j])//step) if j <= 8 else None
            if j >= 6:
                b = box[j][1] if j <= 8 else Q(1, 3)
                w = (8*j-37)*int(b*size)
                v = w if v is None else min(v, w)
            score += v
            if j >= 8 or (j == 7 and box[8][1] == Q(1, 3)):
                prefix.append(score)
        back.append(prefix[::-1])
    assert (len(values), len(check)) == (25920, 23328)
    u = tuple(map(max, zip(*values)))
    v = tuple(map(max, zip(*check)))
    print("Complete sorting, dimensions 10 through 14")
    print("Forward", len(values), *u)
    print("Reverse", len(check), *v)
    assert u == v == (Q(325, 8), Q(647, 8), Q(633, 4), Q(320), Q(5149, 8))
    scaled = [x*2**(14-n) for n, x in enumerate([1, 6, 19, *u], 7)]
    print("Scaled to 14 columns", *scaled)
    assert max(scaled) == 650
    def maxima(records):
        assert all(5 <= len(z) <= 6 for z in records)
        return [max(z[j] for z in records if j < len(z)) for j in range(6)]
    a, b = maxima(front), maxima(back)
    print("Prefixes by number of remaining columns, 2 through 7, in eighths")
    print("Forward", *a)
    print("Reverse", *b)
    assert a == b == [5042, 4983, 4881, 4666, 4316, 3740]
    return a


def sizes():
    ranks = [next(b for b in range(15) if j*2**b >= 327) for j in range(1, 8)]
    assert ranks == [9, 8, 7, 7, 7, 6, 6]
    print("Base sizes in descending order, lower bounds", *ranks)
    for e, removed in [(5, 0), (6, 1), (7, 0)]:
        k = (e+removed-1)//2
        if e == 6:
            excess = (min(ranks[:e])-1)*(4-k)
        else:
            excess = sum(ranks[:e])-e-13*k
        bound = 653-e-removed+Q(11, 8)*excess
        print("Edges", e, "extra deletion", removed, "excess", excess, "score at least", bound)
        assert 2*k+1 == e+removed and bound > 650
    minimum = 8*(647+(-14+4*8+2*7+2*6)) - 8*7 - 5*7
    assert minimum == 5437
    assert min(4*max(s-6, 0)+2*max(s-7, 0)-s for s in range(8, 15)) == 2
    return minimum


def tail():
    # Each pair of triples has exactly one union. In each fixed set of
    # size j, exactly the following many unordered pairs have that union.
    pairs = [comb(j, 3)*comb(3, 6-j)//2 for j in range(4, 7)]
    assert pairs == [6, 15, 10]
    cases = []
    for s in range(2, 8):
        # The two end rows are present. A two-column tail has just those.
        if s == 2:
            cases.append(2)
            continue
        best = 0
        for p in range(3):
            lengths = [range(1+comb(s, j)) for j in range(3, s)]
            for levels in product(*lengths):
                counts = (1, 0, p, *levels, 1)
                cost = sum((2*j-s)*v for j, v in enumerate(counts))
                if not 0 <= cost <= (3 if s == 7 else s):
                    continue
                if s >= 6:
                    t, q, r, u = counts[3:7]
                    if comb(t, 2) > 6*q + 15*r + (t//2 if s == 6 else 10*u):
                        continue
                    if s == 7 and sum(counts) >= 34:
                        assert u <= 1
                        if not u:
                            assert 4*t > 28+12*r if r <= 1 else t > 7
                        else:
                            assert r <= 3
                            if r <= 1:
                                assert 3*t > 24+12*r
                            else:
                                assert t > 14 and 3*t > 24+6*r
                        continue
                best = max(best, sum(counts))
        cases.append(best)
    return cases


if __name__ == "__main__":
    prefix, lower, possible = caps(), sizes(), tail()
    limits = [2, 5, 7, 11, 18, 33]
    print("Largest counts left by the relaxed level tests", *possible)
    print("Six edges, signed lower score in eighths", lower)
    for s, (v, k, n) in enumerate(zip(prefix, limits, possible), 2):
        total = v+(107-8*s)*k
        assert n <= k and total < lower
        print("Columns left", s, "prefix", v, "rows at most", k, "total at most", total)
    print("All signed projections excluded")
