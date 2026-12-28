"""Rational checks of the changes to the row bound in lift.md.

Usage: node rows/lift.cjs --ledger | python3 -IBS rows/lift.py boxes
Here boxes is the complete stream produced separately with --stream.
For 14 or 15 fixed columns use the matching generator and --fourteen, --fifteen, --seven-edges, --ten-edges or --from-653.
The pre-change target, the arrays and the selected comparison remain inputs.
"""
from fractions import Fraction as Q
from functools import lru_cache
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
S = 10**11
F, M, N, COUNT = 685, 699, 16, 1815
L = Q(73, 50)
PHI = Q(161803398875, S)
assert PHI * (PHI - 1) > 1
TERMS = json.loads(Path(__file__).with_name("inputs.json").read_text())["terms"]


@lru_cache(None)
def exp_lower(x):
    # Odd Taylor polynomial at x/1024, then ten squarings rounded down.
    y = x / 1024
    p = Q(1)
    for j in range(23, 0, -1):
        p = 1 + y*p/j
    assert p > 0
    scale = 10**48
    v = (p * scale).__floor__()
    for _ in range(10):
        v = v*v // scale
    return Q(v, scale)


def atanh_bounds(x):
    assert 1 <= x <= 2
    w = (x-1)/(x+1)
    z = sum(2*w**j/j for j in range(1, 66, 2))
    return z, z + 2*w**67 / (67*(1-w*w))


@lru_cache(None)
def log_bounds(x):
    assert x >= 1
    n = 0
    while x > 2:
        x /= 2
        n += 1
    a, b = atanh_bounds(x)
    c, d = atanh_bounds(Q(2))
    return a + n*c, b + n*d


LOG_L = log_bounds(L)[1]
PRICES = [(Q(j, 20), 1-1/exp_lower(Q(j, 20))) for j in range(121)]


def verify(record):
    header, box, c, before, y0 = record
    i, _, _, mode, m, n, goal, p0, p1, h1, w1, t, r, _, mj, mk, lower, fee = header
    assert (m, n) == (M, N)
    if n == 14:
        assert header[1:3] == [0, -1] and fee == 0
    if n == 15:
        assert fee == 0
        if F in (653, 685, 701):
            assert header[2] == -1
        else:
            assert (header[2] == 0) == (mode < 2)
    assert [p0, p1, h1, w1] == [box[j] for j in (0, 1, 3, 5)]
    assert [t, r] == [c[j]*1000 for j in (3, 7)]
    assert 0 <= mode <= 553 and 0 <= i < 1797
    p, _, h, hi, w, _ = (Q(x, 1000) for x in box)
    a, _, _, _, z, _, _, _, *beta = (Q(x, 10**8) for x in c)
    assert len(beta) <= len(TERMS) and all(b >= 0 for b in beta)
    price0 = a + sum(beta)
    assert 0 <= Q(y0, S) <= exp_lower(price0)
    per = 0
    for b, (degree, num, other) in zip(beta, TERMS):
        z += 2*b*Q(num, 100 if degree > 0 else 1000)
        if degree < 0:
            per += b * (degree*(degree+1)//2) * Q(other, 14000)**2
    assert 0 <= fee <= max(0, mj-mk-M*S*per*hi**2)
    entropy = log_bounds(F*h)[0] + Q(178, 100)*p + Q(327, 100)*w - L*LOG_L/(F*h)
    assert lower <= S*entropy
    peak = L**2/(F*h*h)
    refund = max(v*y0/S - u*peak for u, v in PRICES)
    change = (L-1)*z - PHI*(1-p)*L*LOG_L/h
    change = min(change, Q(M, F)*change)
    assert before - S*(refund+change) <= goal
    return change < 0


def controls(record):
    for field, value in [(6, -10**17), (16, 10**17), (17, 10**17)]:
        z = json.loads(json.dumps(record))
        z[0][field] = value
        try:
            verify(z)
        except AssertionError:
            continue
        raise AssertionError("altered entry accepted")


def main(filename):
    count = negative = 0
    with open(filename, "rb") as stream:
        for text in sys.stdin:
            record = json.loads(text)
            row = stream.readline().split()
            assert list(map(int, row)) == record[0]
            y, j = stream.readline().split(), stream.readline().split()
            assert len(y) == len(j) == 4001 and int(y[0]) == record[4]
            negative += verify(record)
            count += 1
            if count == 1:
                controls(record)
        assert stream.readline() == b"complete\n" and stream.read() == b""
    assert count == COUNT and 0 < negative < count
    print(f"{count} boxes, {negative} negative changes, {count-negative} nonnegative")
    print("Header, reference at zero, correction, entropy and column fee passed")
    print("Three altered entries rejected")


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--fourteen":
        F, M, N, COUNT = 581, 601, 14, 1801
    elif len(sys.argv) == 3 and sys.argv[1] == "--fifteen":
        F, M, N, COUNT = 601, 651, 15, 1815
    elif len(sys.argv) == 3 and sys.argv[1] == "--seven-edges":
        F, M, N, COUNT = 653, 683, 15, 1815
    elif len(sys.argv) == 3 and sys.argv[1] == "--from-653":
        F, M, N, COUNT = 653, 699, 15, 1816
    elif len(sys.argv) == 3 and sys.argv[1] == "--ten-edges":
        F, M, N, COUNT = 685, 699, 15, 1816
    else:
        assert len(sys.argv) == 2
    main(sys.argv[-1])
