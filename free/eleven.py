"""Independent integer checks of the averaging and borderline counts."""
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def matchings(points):
    if not points:
        yield ()
        return
    i, *others = points
    for k, j in enumerate(others):
        for rest in matchings(others[:k] + others[k+1:]):
            yield ((i, j),) + rest


def main():
    # On an eight-set V, d[i] counts its missing i-sets. Coefficients
    # weigh one missing set in the signed sum, with a factor of 336.
    scale = 336
    charge = [comb(11, i)*(11-2*i) for i in range(12)]
    coeff = []
    for i in range(8):
        cost, r = divmod(scale*charge[i], comb(8, i))
        assert r == 0
        assert cost*comb(11-i, 8-i) == scale*comb(11, 8)*(11-2*i)
        coeff.append(cost)
    tail = sum(charge[8:])
    assert tail == -1320 and sum(charge) == 0
    assert scale*tail == -8*scale*comb(11, 8)
    assert sum(coeff[i]*comb(8, i) for i in range(8)) + scale*tail == 0
    print("Eight-set coefficients", *coeff, scale*tail)

    # For p missing seven-sets and q missing six-sets use the least
    # integer lower bounds from counting the subrows through one point.
    scores = {}
    for p in range(9):
        for q in range(3*p, 29):
            total = 0
            for i in range(6):
                a = q*i*comb(8, i)
                b = 6*comb(8, 6)
                total += coeff[i]*(-(-a//b))
            scores[p, q] = total + coeff[6]*q + coeff[7]*p
    bad = {case: value for case, value in scores.items() if value < 0}
    assert set(bad) == {(p, 3*p) for p in range(4, 9)}
    # In a tight pair only omitted pairs within the p indices can be
    # missing. With all eight faces missing, all singletons are absent.
    for (p, q), value in bad.items():
        if p < 7:
            assert comb(p, 2) < q
        if p == 8:
            assert value + coeff[1]*(8-2) > 0
    print("Rank pairs", len(scores), "exceptions using integer rounding", bad)
    # Seven missing faces and 21 missing pairs force exactly one
    # complementary seven-face that is present. For each of its five-sets,
    # check the required extension across the omitted point.
    points = set(range(8))
    ruled = 0
    for j in points:
        for t in combinations(points-{j}, 5):
            rest = points-set(t)-{j}
            assert len(rest) == 2
            for i in rest:
                assert (points-{i, j}) | (set(t) | {j}) == points-{i}
                ruled += 1
    # With eight missing faces and 24 missing pairs, the complementary
    # four present pairs of omissions form a perfect matching.
    count = 0
    for matching in matchings(sorted(points)):
        for pair in matching:
            for i, j in (pair, pair[::-1]):
                assert (points-{i, j}) | {i} == points-{j}
        count += 1
    assert count == 105
    print("Crossing extensions", ruled, "perfect matchings", count)
    print("All eleven-column arithmetic checks passed")


if __name__ == "__main__":
    main()
