"""Second implementation of the finite certificate, using integers only.

Builds ordered-pair matrices first and symmetrizes at the end. It checks
the four-union inequality directly for every pair of decompositions.
No part of verify.py is imported. Python 3.10 or newer, no dependencies.
"""
import json
from pathlib import Path

S = 1_000_000_000
B, M = 888628, 1000000
D = 10000 * 23
BASE = Path(__file__).with_name("witnesses.json")


def check(fact):
    if not fact:
        raise ArithmeticError("certificate rejected")


def ceiling(numerator, denominator):
    return -(-numerator // denominator)


def exponential(v):
    """Return an integer upper bound on S*(exp(v/S)-1).

    For t<1, exp(t) <= 1/(1-t). Use t=v/(S*2^38), then square
    38 times, rounding up at a finer integer scale at every step.
    """
    check(-5*S <= v <= 5*S)
    unit = 10**27
    h = S << 38
    y = ceiling(unit*h, h-v)
    for _ in range(38):
        y = ceiling(y*y, unit)
    return ceiling((y-unit)*S, unit)


def four_arm(g):
    # Test the conclusion of the submodular step for both orientations,
    # with no reliance on an implementation of submodularity.
    masks = range(len(g))
    groups = [[] for _ in masks]
    for x in masks:
        for y in masks:
            groups[x | y].append((x, y))
    n = 0
    for z, rows in enumerate(groups):
        for x, y in rows:
            rhs = 2*g[z] + g[x] + g[y]
            for u, v in rows:
                check(g[x | u]+g[x | v]+g[y | u]+g[y | v] >= rhs)
                n += 1
    return n


def record(data, k, lo, hi):
    check(data["region"] == [k, lo, hi])
    f, g, coeff = data["f"], data["g"], data["coefficients"]
    N = 2**k
    check(len(f) == len(g) == N)
    check(all(type(x) is int for x in f+g+coeff))
    check(all(c >= 0 for c in coeff))
    size = four_arm(g)
    masks = range(N)
    # Bit columns and indicators of the event that the first i bits vanish.
    cols = [[(x // 2**i) % 2 for x in masks] for i in range(k)]
    zero = [[int(x % 2**i == 0) for x in masks] for i in range(k)]
    bank = [[D*x-23*lo for x in cols[0]], [23*hi-D*x for x in cols[0]]]
    for col in cols[1:]:
        bank.append([D*(cols[0][x]-col[x]) for x in masks])
    for i in range(1, k):
        bank.append([(D*cols[i][x]-23*lo)*zero[i][x] for x in masks])

    # Accumulate an unsymmetrized matrix of charges in units 1/(S*D^2).
    c = iter(coeff)
    mat = [[0]*N for _ in masks]

    def outer(weight, row, col):
        for a in masks:
            for b in masks:
                mat[a][b] += weight * row[a] * col[b]

    one = [1]*N
    for i in range(1, k):
        value = next(c)*D*D
        outer(value, [a*b for a, b in zip(zero[i], cols[i])], one)
        outer(-value, zero[i], cols[0])
    for vec in bank:
        outer(D, vec, [next(c) for _ in masks])
    for i in range(len(bank)):
        for j in range(i, len(bank)):
            outer(next(c), bank[i], bank[j])
    if k in (3, 4):
        outer(D, [10000-D]+[10000]*(N-1), [next(c) for _ in masks])
    check(next(c, None) is None)

    penalty = [B*exponential(f[x]) + M*exponential(g[x]) for x in masks]
    threshold = 4*M*S*D*D*2//5
    for x in masks:
        for y in masks:
            z = x | y
            test = 4*B*f[z] + M*(2*g[z]+g[x]+g[y]) - 2*(penalty[x]+penalty[y])
            check(test*D*D >= threshold + 2*M*(mat[x][y]+mat[y][x]))
    return size, N*N


def main():
    data = json.loads(BASE.read_text(encoding="utf8"))
    endpoints = [4043, 4140, 4210, 4260, 4300, 4330, 4350]
    cases = [(k, 4043, 4400) for k in [3, 4]]
    cases.extend((5, i, j) for i, j in zip(endpoints, endpoints[1:]))
    cases.extend([(5, 4350, 4359), (5, 4375, 4375), (5, 4400, 4400)])
    check(len(data) == len(cases))
    total = pairs = 0
    for row, region in zip(data, cases):
        a, b = record(row, *region)
        total += a
        pairs += b
    # Recheck every possible degree up to size 46, using only integers.
    # Cases outside the mask tests must already satisfy the conclusion.
    base_num, base_den = 701604297, 1735355000
    for n in range(2, 48):
        for d in range(1, n):
            if 2*d >= n or d*base_den < n*base_num:
                continue
            if not any(n+q <= 2**q and n*(q-1) <= d*d for q in range(1, d+1)):
                continue
            if n >= 23 and 100*d <= 44*n and any(
                    k == 5 and n*left <= 10000*d <= n*right
                    for k, left, right in cases):
                continue
            log_cap = next(t for t in range(380, 0, -1)
                           if exponential(t*S//100) < (n-1)*S)
            check((d*base_den-n*base_num)*347071*log_cap > 40420*n*base_den*100)
    check(exponential(38*S//10) < 46*S)
    check((435*base_den-1000*base_num)*347071*38 > 40420*1000*base_den*10)
    print(f"PASS  {pairs} ordered mask pairs, {total} pairs of decompositions")


if __name__ == "__main__":
    main()
