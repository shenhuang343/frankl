"""Reconstruct the rank certificates in expected counts instead of probabilities.

No imports from the main rank verifier. Arithmetic is rational throughout.
"""
import json
from collections import defaultdict
from fractions import Fraction as F
from math import comb as C
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions")

ROOT = Path(__file__).resolve().parent / "weights"
UNIT = 10_000_000_000


def available(s):
    return max({b for a, b in ((0, 0), (1, 1), (2, 2), (4, 3), (5, 4), (8, 5)) if s >= a})


def minimum(tau):
    return next(s for s in range(19) if s-available(s) >= tau)


def payments(n, side):
    seq = json.loads((ROOT / f"{n}-{side}.json").read_text())
    assert all(type(i) is type(w) is int and min(i, w) >= 0 for i, w in seq)
    assert len(dict(seq)) == len(seq)
    return dict(seq)


def recount(n, d, num, den, use_extensions, side="in", *,
            profile=available, supplement=None):
    bills = payments(n, side)
    balance = defaultdict(F)
    index = 0

    def add(value, path, a, b):
        # Variables count (A,B) with A subset B, including equality.
        if a == b:
            a = 0
        if b == path[-1]:
            b, a = a, 0
        # A child using the full surviving support corresponds to a
        # parent row omitting one point, picked with probability 1/parent size.
        while len(path) >= 2 and a == 0 and path[-2]-1 == path[-1]:
            a, b = b, path[-1]
            path = path[:-1]
            value /= path[-1]
        balance[path, a, b] += value

    def take():
        nonlocal index
        index += 1
        return F(bills.pop(index-1, 0), UNIT)

    def walk(path, t):
        m = path[-1]
        lo = next(u for u in range(m) if u-profile(u) >= t-1)
        children = range(lo, m)
        for high in range(m):
            if high in {1, 2}:
                continue
            for low in range(max(1, high)):
                if low in {1, 2}:
                    continue
                scale = C(high, low)
                price = (take()-take())/scale
                if price:
                    add(-price*(m-high)/m, path, low, high)
                    for size in children:
                        if size >= high:
                            add(price, path+(size,), low, high)
                if use_extensions and high:
                    for one in ([low, high] if low else [0]):
                        w = take()
                        add(w/(scale*C(m, high)), path, low, high)
                        add(-w/C(m, one), path, 0, one)

        if use_extensions:
            for a in range(3, m):
                r = m-a
                hit = t-(a-profile(a))
                if hit <= 0 or hit > r:
                    continue

                def support(values, terms, i):
                    weight = take()
                    if not weight:
                        return
                    gradient = values[i+1]-values[i]
                    intercept = values[i]-gradient*i
                    assert all(intercept+gradient*x <= values[x] for x in range(r+1))
                    w = weight/C(m, a)
                    add(intercept*w, path, 0, a)
                    add(gradient*w, path, a, a+1)
                    for j, cost in terms:
                        add(-cost*w, path, a, a+j)

                for j in range(2, r+1):
                    y = [C(x, j) for x in range(r+1)]
                    for i in range(j-1, r):
                        support(y, [(j, 1)], i)
                b = r-hit+1
                if b > 1:
                    y = [C(x, b)+C(r-x, b) for x in range(r+1)]
                    terms = [(j, C(r-j, b-j)) for j in range(2, b+1)]
                    for i in range(r):
                        support(y, terms, i)
        if t > 2:
            for child in children:
                walk(path+(child,), t-1)

    for a in range(3, n+1):
        add(F(den*a-num), (n,), 0, a)
    walk((n,), d)
    w = take()
    add(w, (n,), 0, 3)
    add(-w*((2*n)//3), (n,), 0, 0)
    adjustment = supplement(add, take) if supplement is not None else 0
    assert not bills
    value = balance.pop(((n,), 0, 0)) + adjustment
    for (path, a, b), cost in balance.items():
        value += min(0, cost)*C(path[-1], b)*C(b, a)
    assert (value*UNIT).denominator == 1
    return value


def layers(n, d, p, q):
    # Variables count members at each rank. Count all choices of A and
    # k outside positions in which a prescribed extension can occur.
    bills = payments(n, "out")
    value = [F(q*j-p) for j in range(n+1)]
    index = 0
    for a in range(n):
        for s in range(a+1, n+1):
            k = s-a
            t = d-(n-s)
            if t < 1:
                continue
            checks = []
            if minimum(t) > a:
                checks.append((minimum(t)-a, 1))
            if t > a-available(a):
                checks.append((1, (1 << (t-(a-available(a))))-1))
            for first, count in checks:
                w = F(bills.pop(index, 0), UNIT*C(n, s)*C(s, a))
                index += 1
                value[a] += w*count*C(n-a, k)
                for b in range(a+first, s+1):
                    value[b] -= w*C(b, a)*C(n-b, s-b)
    if n == 11:
        for s in range(2, 12):
            upper = max(9, s)
            for a in range(1, s):
                w = F(bills.pop(index, 0)*s, UNIT*C(n, upper)*C(upper, s)*C(s, a))
                index += 1
                value[a] += w*C(n-a, upper-a)*C(upper-a, s-a)
                value[s] -= w*C(s-1, a-1)*C(n-s, upper-s)
                value[upper] -= w*C(s-1, a)*C(upper, s)
    assert not bills and min(value) >= 0


if __name__ == "__main__":
    for n, d, p, q, exact in ((11, 6, 49, 10, 62439411764114),
                               (13, 7, 469, 100, 1627880298793637),
                               (15, 8, 0, 1, 80902848503859),
                               (16, 8, 3, 1, 38409134398170),
                               (18, 9, 0, 1, 93256397994879)):
        answer = recount(n, d, p, q, n != 18)
        assert answer*UNIT == exact
        if p:
            layers(n, d, p, q)
        print(n, "expected counts reproduce", exact)
    print("All rank checks passed")
