"""Check both sides of the fixed-pair counts and the dyadic lower limit."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

here = Path(__file__).resolve().parent
solver = run_path(str(here / "solve.py"))
verify = run_path(str(here / "verify.py"))["check"]


def profile(d, k):
    """Sum the d bit imbalances in a segment, one full period at a time."""
    assert 0 <= k <= 1 << d
    return sum(min(k % (2 << j), (2 << j) - k % (2 << j)) for j in range(d))


def bracket(d):
    p, q, b = 25, 0, 1
    for _ in range(d):
        mid = p + q - 6
        if mid > 0:
            p, q, b = mid, 2*q, 2*b-1
        else:
            p, q, b = 2*p, mid, 2*b
    assert p == 25*b-6*profile(d, b) > 0
    assert q == 25*(b-1)-6*profile(d, b-1) <= 0
    return b


def limits():
    for d in range(20):
        b = bracket(d)
        # Check every earlier count by successive bit counts.
        ones = 0
        for k in range(b+1):
            assert (6*(d*k-2*ones) < 25*k) == (k == b)
            ones += k.bit_count()
    last = F(0)
    for d in range(2, 161):
        b = bracket(d)
        lo = F(7, 8) - F(b, 2 << d)
        assert last <= lo
        last = lo
    hi = lo + F(1, 2 << d)
    digits = 844744041715625600724382725848
    assert F(digits, 10**30) < lo < hi < F(digits+1, 10**30)
    assert F(433, 512) - lo < F(9591, 10**7)
    with localcontext() as ctx:
        ctx.prec = 60
        print("Lower endpoint at d = 160", Decimal(lo.numerator)/lo.denominator)
        print("Upper endpoint at d = 160", Decimal(hi.numerator)/hi.denominator)
    print("First strict point by enumeration through d = 19, by recurrence through d = 160")


def encode(n, rows):
    return {"n": n, "rows": [[j+1 for j in range(n) if x >> j & 1] for x in rows]}


def example(n):
    d = n-3
    b = bracket(d)
    i, p, q = d, d+1, d+2
    flags = (1 << p) | (1 << q)
    core = 3 | (1 << i)
    m = 1 << d
    rows = [flags | x for x in range(m) if x & 3]
    rows += [flags | m | x for x in range(b, m)]
    rows.append(0)
    assert len(rows) == 7*m//4-b+1 == len(set(rows))
    unique = set(rows)
    assert all(x | y in unique for x in rows for y in rows)
    return rows, b, i, flags, core


def lower(n):
    rows, b, i, flags, core = example(n)
    m = 1 << i
    full = (1 << n)-1
    scale = 10*m
    prices = [50*scale+1]*2+[48*scale]*(i-2)+[50*scale-3]+[75*scale]*2
    tests, minima = [], []
    for j in range(n):
        def contains(x):
            if not x >> j & 1:
                return True
            if x & flags != flags:
                return False
            if j == i:
                return (x & (m-1)) >= b
            if j in (0, 1):
                return True
            return bool(x & core)

        family = [x for x in range(1 << n) if contains(x)]
        tests.append([sum(2*(x >> a & 1)-1 for x in family) for a in range(n)])
        maxima = [x for x in range(1 << n) if not contains(x) and
                  all(contains(x | 1 << a) for a in range(n) if not x >> a & 1)]
        minima.append([full ^ x for x in maxima])
    proof = {"kind": "non-FC", "potential": prices, "minima": minima,
             "multiplicities": solver["multipliers"](tests)}
    status, _, worst = verify(encode(n, rows), proof)
    assert status == "non-FC" and worst < 0
    return len(rows)-1


def positive(r, omitted):
    m = 1 << r
    n = r+2
    assert 512*len(omitted) <= 79*m
    assert all(0 <= x < m for x in omitted)
    a = set(range(m))-set(omitted)
    v = [F(2*sum(x >> j & 1 for x in omitted), m) for j in range(r)]
    # Upward closure on the full cube gives the same lower sections.
    above = set(a)
    for j in range(r):
        above |= {x | 1 << j for x in above}
    missing = set(range(m))-above
    x = [F(2*sum(1-(t >> j & 1) for t in missing), m) for j in range(r)]
    cap = max(v, default=0)
    if cap > F(23, 100):
        case, w = 1, [135]*r
    elif cap > F(2, 9):
        case, w = 2, [150]*r
    elif cap > F(95, 512):
        case = 3
        w = [max(F(1080, 7), min(180, F(375, 2)-160*y)) for y in v]
    else:
        case = 4 if cap > F(41, 256) else 5
        w = []
        for y, z in zip(v, x):
            terms = [164, min(180, 120+240*z)]
            if y <= F(39, 250):
                terms.append(F(675, 4))
            if y <= F(45, 256):
                terms.append(180-81*y)
            if case == 5:
                terms += [169, 180-69*y]
            w.append(max(terms))
    factor = lcm(*(z.denominator for z in w))
    weights = [int(factor*z) for z in w+[270, 270]]
    rows = [3*m+j for j in sorted(a)]
    cuts = [solver["Face"](n, rows, j).cut(weights) for j in range(n)]
    assert all(vec is None for vec, _ in cuts)
    proof = {"kind": "FC", "weights": weights, "flows": [z for _, z in cuts]}
    assert verify(encode(n, rows), proof)[0] == "FC"
    return case


def main():
    limits()
    group = Counter()
    for r in range(5):
        m = 1 << r
        for k in range(79*m//512+1):
            for omitted in combinations(range(m), k):
                group[positive(r, omitted)] += 1
    print("All inputs on two through six marks by case", sorted(group.items()))
    selected = Counter()
    for n in range(5, 13):
        bad = lower(n)
        r = n-2
        m = 1 << r
        cutoff = (433*m+511)//512
        assert bad+1 == cutoff
        selected[positive(r, range(m-cutoff))] += 1
        print("Marks", n, "failure", bad, "sufficient", cutoff)
    for r in range(6, 9):
        m = 1 << r
        for k in [m//8, 29*m//256, 13*m//128, 11*m//128, 79*m//512]:
            selected[positive(r, range(m-k, m))] += 1
        selected[positive(r, range(m//2, m//2+79*m//512))] += 1
    assert set(selected) == {1, 2, 3, 4, 5}
    print("Selected inputs by case", sorted(selected.items()))


if __name__ == "__main__":
    main()
