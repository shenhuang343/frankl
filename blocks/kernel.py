"""Exact synthetic tests for the matrices in (4) and (9)-(15).

These do not require a realization as fibres of a union-closed family.
All arithmetic uses integers or fractions. No singular value solver is used.
"""
from fractions import Fraction as F
from itertools import combinations
from math import prod


def need(ok):
    if not ok:
        raise ArithmeticError("check failed")


def dot(p, x, y):
    return sum(a*b*c for a, b, c in zip(p, x, y, strict=True))


def minor(m):
    if not m:
        return F(1)
    return sum((-1)**j * x * minor([v[:j]+v[j+1:] for v in m[1:]])
               for j, x in enumerate(m[0]) if x)


def sub(u, v):
    return [x-y for x, y in zip(u, v, strict=True)]


def project(p, basis, u):
    a = [dot(p, x, u)/dot(p, x, x) for x in basis]
    return [sum(b*x[i] for b, x in zip(a, basis, strict=True)) for i in range(len(u))]


def test(states, d, key, cut):
    weights = [1+((13*s+key*71) % 17) for s in states]
    p = [F(x, sum(weights)) for x in weights]
    m = len(p)
    one = [1]*m
    bits = [[(s >> i) & 1 for s in states] for i in range(d)]
    basis = [one]
    pos = []
    for i, v in enumerate(bits):
        g = sub(v, project(p, basis, v))
        if any(g):
            basis.append(g)
            pos.append(i)
    r = len(pos)
    need((1 << r) >= m and r >= 1)
    # Charges live only on occupied blocks. No integer count is imposed.
    w = [[v[j]*(1+(i*3+key+s*5) % 7) for i, v in enumerate(bits)]
         for j, s in enumerate(states)]
    def private(i, j):
        return sum(w[i][l]*(1-b[j]) for l, b in enumerate(bits))
    W = [[private(i, j)+private(j, i) for j in range(m)] for i in range(m)]
    a = sum(dot(p, row, one)*x for x, row in zip(p, W, strict=True))
    v = sum(dot(p, row, row)*x for x, row in zip(p, W, strict=True))
    need((r+1)*a*a <= r*v)
    L = 1+max(map(max, W))
    R = [[L-y for y in row] for row in W]

    def image(u):
        return [dot(p, row, u) for row in R]
    def form(u, v):
        return dot(p, u, image(v))

    need(sum(form(f, f)/dot(p, f, f) for f in basis) == L)
    # Forecast residuals in the order of the spanning bits.
    D, retained, sig = [], [], [0]*m
    for i in pos:
        b = bits[i]
        den = {s: F(0) for s in sig}
        num = den.copy()
        for x, v, s in zip(p, b, sig, strict=True):
            den[s] += x
            num[s] += v*x
        g = sub(b, [num[s]/den[s] for s in sig])
        if dot(p, g, g) >= cut:
            D.append(g)
            retained.append([2*y-1 for y in b])
        sig = [2*s+x for s, x in zip(sig, b, strict=True)]
    need(len(set(sig)) == m)
    k = len(D)
    for i, j in combinations(range(k), 2):
        need(dot(p, D[i], D[j]) == 0 and dot(p, D[j], retained[i]) == 0)
    norms = [dot(p, f, f) for f in D]
    A = [[dot(p, f, b) for b in retained] for f in D]
    need(minor(A) == 2**k * prod(norms))
    Y = [project(p, basis, f) for f in D]
    # Squared singular-value product, with unnormalized residuals.
    det = minor([[dot(p, u, v) for v in Y] for u in Y])
    need(det >= 4**k*prod(norms)**2)
    for x, y in zip(Y, D, strict=True):
        need(form(x, x) == 2*form(x, y)-form(y, y))
    # A deliberately incorrect version that omits the second term
    # should be detectable on at least one case.
    return k, any(form(y, y) != 0 for y in D)


if __name__ == "__main__":
    n = directions = detected = empty = 0
    for d in range(1, 6):
        for seed in range(15):
            states = [x for x in range(1 << d) if
                      (x in (0, (1 << d)-1) or (13*x*x+5*x+seed) % 11 < seed % 12)]
            for cut in [F(1, 100), F(1, 5), F(1, 4)]:
                k, wrong = test(states, d, seed, cut)
                n += 1
                directions += k
                detected += wrong
                empty += (k == 0)
    need(detected > 0 and empty > 0)
    print(n, "laws with thresholds,", directions, "retained directions,", empty, "empty lists")
    print("Faults detected on", detected, "cases")
    print("PASS")
