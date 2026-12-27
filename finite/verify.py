"""Exact checker for the mask inequalities. Python 3.10+, standard library only.

Usage: python3 -IBS finite/verify.py
The search program and all floating point computations are excluded here.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import json

DATA = Path(__file__).with_name("witnesses.json")
UNIT = 10**9
BETA = Q(888628, 10**6)
TARGET = Q(2, 5)
KNOTS = (4043, 4140, 4210, 4260, 4300, 4330, 4350)
REGIONS = [(3, 4043, 4400), (4, 4043, 4400)]
REGIONS += [(5, l, r) for l, r in zip(KNOTS, KNOTS[1:])]
REGIONS += [(5, 4350, 4359), (5, 4375, 4375), (5, 4400, 4400)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def exp_minus_one_upper(x):
    """Truncate at 36 and bound the remaining absolute series geometrically."""
    require(abs(x) <= 5, "exponential outside the certified range")
    term = Q(1)
    total = Q(0)
    for j in range(1, 37):
        term *= x / j
        total += term
    upper = total + 2 * abs(term * x / 37)  # later ratios at most 5/38
    return Q(-(-upper * UNIT // 1), UNIT)  # round up


def bit(x, i):
    return (x >> i) & 1


def clear_prefix(x, i):
    return int((x & ((1 << i) - 1)) == 0)


def features(k, lo, hi, x):
    p = bit(x, 0)
    return ([p - lo, hi - p]
            + [p - bit(x, i) for i in range(1, k)]
            + [clear_prefix(x, i) * (bit(x, i) - lo) for i in range(1, k)])


def charges(k, x, y, bx, by):
    """Symmetric kernels with nonnegative P x P expectation, in file order."""
    for i in range(1, k):
        yield Q(clear_prefix(x, i) * (bit(x, i) - bit(y, 0))
                + clear_prefix(y, i) * (bit(y, i) - bit(x, 0)), 2)
    for a, b in zip(bx, by):
        for s in range(1 << k):
            yield (a * (s == y) + b * (s == x)) * Q(1, 2)
    for a, b in combinations_with_replacement(range(2 * k), 2):
        yield (bx[a]*by[b] + bx[b]*by[a]) * Q(1, 2)
    if k < 5:
        for s in range(1 << k):
            yield ((Q(1, 23) - (x == 0)) * (s == y)
                   + (Q(1, 23) - (y == 0)) * (s == x)) / 2


def check_record(record, region):
    k, l, r = region
    require(record["region"] == list(region), "missing or reordered region")
    m = 1 << k
    size = k-1 + (2*k)*m + k*(2*k+1) + (m if k < 5 else 0)

    def numbers(key, length):
        row = record[key]
        require(len(row) == length and all(type(x) is int for x in row), key)
        return [Q(x, UNIT) for x in row]

    f, g = numbers("f", m), numbers("g", m)
    weights = numbers("coefficients", size)
    require(min(weights) >= 0, "negative coefficient")
    b = [features(k, Q(l, 10000), Q(r, 10000), x) for x in range(m)]
    penalty = [BETA * exp_minus_one_upper(u) + exp_minus_one_upper(v)
               for u, v in zip(f, g)]
    minimum = None
    count = 0
    for x, y in combinations_with_replacement(range(m), 2):
        z = x | y
        require(g[x] <= g[z] and g[y] <= g[z], "non-monotone g")
        require(g[x] + g[y] >= g[z] + g[x & y], "non-submodular g")
        lhs = (BETA*f[z] + g[z]/2 + (g[x]+g[y])/4
               - (penalty[x]+penalty[y])/2)
        correction = sum(w*a for w, a in zip(weights, charges(k, x, y, b[x], b[y]),
                                             strict=True) if w and a)
        value = lhs - correction
        require(value >= TARGET, f"failed at {region}, masks {x}, {y}")
        if minimum is None or value < minimum:
            minimum = value
        count += 1
    return count, minimum


def constants():
    a, rho, K = Q("0.4042"), Q("0.000344"), BETA + Q(1, 2)
    base, gain = a*K/(K-rho), a*TARGET/(K-rho)
    require(base == Q(701604297, 1735355000) and base > Q(4043, 10000), "base")
    require(gain == Q(40420, 347071) and gain > Q("0.11646"), "gain")
    cutoffs = [(19, "0.450", "2.9"), (23, "0.442", "3.1"),
               (32, "0.438", "3.46"), (39, "0.4362", "3.66"),
               (47, "0.435", "3.8")]
    for start, cap, log_bound in cutoffs:
        require(exp_minus_one_upper(Q(log_bound)) < start-1, "logarithm")
        require((Q(cap)-base)*Q(log_bound) > gain, "upper interval")
    extra = set()
    for n in range(2, 47):
        for d in range(1, (n+1)//2):
            p = Q(d, n)
            q = 1 + d*d//n
            if p < base or n+q > 2**q:
                continue
            caps = [Q(x) for start, x, _ in cutoffs if start <= n]
            require(caps, "small size not ruled out")
            if p >= min(caps):
                continue
            require(n >= 23 and p <= Q(44, 100), "range of remaining cases")
            if p > Q(435, 1000):
                extra.add((n, d))
            require(any(k == 5 and l <= p*10000 <= r
                        for k, l, r in REGIONS), "no five-coordinate region")
    require(extra == {(25, 11), (32, 14), (39, 17)}, "exceptional degrees")
    require(1 - 2*Q(4400, 10000) > Q(1, 23), "at least three pivots")


def verify(records, verbose=True):
    constants()
    require(len(records) == len(REGIONS), "incorrect number of regions")
    total = 0
    for record, region in zip(records, REGIONS, strict=True):
        count, value = check_record(record, region)
        total += count
        if verbose:
            # Round down, solely for display.
            print(f"k={region[0]}  [{region[1]}, {region[2]}] / 10000  "
                  f"pairs={count:3d}  lower={value * 10**8 // 1}/100000000")
    return total


if __name__ == "__main__":
    total = verify(json.loads(DATA.read_text(encoding="utf-8")))
    print(f"PASS  {total} mask pairs across {len(REGIONS)} regions, lower bound 2/5")
