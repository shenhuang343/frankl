"""Check the restricted equations by inclusion-exclusion, and verify a strict negative potential."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from runpy import run_path
import json

base = Path(__file__).resolve().parent
construction = run_path(str(base / "critical.py"))
checker = run_path(str(base / "check_blocks.py"))["check"]


def require(ok):
    if not ok:
        raise ArithmeticError("degree example failed")


def hundred():
    rows = [[1, 2, 3, 4]]
    for j in range(8):
        rows.append([1+j//2, 5+3*j, 6+3*j, 7+3*j])
    for j in [0, 1]:
        for i in range(3):
            rows.append([5+3*(4*j+t)+i for t in range(4)])
    for j in range(24):
        rows.append([5+j, 29+3*j, 30+3*j, 31+3*j])
    return rows, 4, 24


def generated(k):
    n, low, high, offsets = construction["lift"](k, 1)
    # The generator orders indices low first. This script uses high first.
    def relabel(v):
        return v-low if v > low else high+v

    rows = [[relabel(v) for v in row] for row in construction["expand"](n, offsets)]
    first = high+low+1
    for i in range(low):
        start = first+i*(k-1)
        rows.append([high+i+1]+list(range(start, start+k-1)))
    return rows, high, low


def coefficients(k, C=None, E=None):
    r = k-1
    D = 2**r-1
    a, h = divmod(D, r)
    d, b = a+1, r-h
    R, t = r*a, b-1
    G, x = R-t, a*h-1

    def margins(U, L, F):
        return b*(d*L-a*U), x*(U-L)-h*L+r*F, L-G*F

    morris = (d*G, a*G, a)
    require(margins(*morris) == (0, t, 0))
    if C is None:
        C = D*(2*Fraction(D+1, D)**d-1)
        E = D+2
    F = (R-1)*C+b*E
    L = G*F+b*t*E
    U = L+Fraction(L-t*C, a)
    require(min(U, L, F) > 0)
    S = b*t
    require(margins(U, L, F) == (S*C, S*C, S*E))
    require((S == 0) == (r & (r-1) == 0))
    mul = lcm(*(v.denominator for v in (U, L, F)))
    M = x+r+1
    potential = (d*M+1, a*M, 1)
    require(margins(*potential)[:2] == (-a*b, -1))
    require((r-1)*potential[-1] < (2**(r-1)-1)*potential[-1])
    return morris, tuple(int(v*mul) for v in (U, L, F)), mul*S, potential


def restricted(i, through, n, w):
    """Compute size and balance from unions of the prescribed sets through i."""
    size = 1 << (n-1)
    value = -size*w[i-1]
    for c in range(1, len(through)+1):
        for choice in combinations(through, c):
            union = set().union(*choice)
            term = (-1)**(c+1)*(1 << (n-len(union)))
            value += term*sum(w[j-1] for j in union)
            size += term
    return size, value


def check(k, case, show=False):
    rows, high, low = case
    n = high+low*k
    r = k-1
    a, h = divmod((1 << r)-1, r)
    need = a+1
    core = high+low
    at = [[] for _ in range(n)]
    for row in rows:
        require(len(set(row)) == len(row) == k and min(row) >= 1 and max(row) <= n)
        for i in row:
            at[i-1].append(row)
    morris, vaughan, slack, potential = coefficients(k)

    def weights(values):
        U, L, F = values
        return [U]*high+[L]*low+[F]*low*r

    mw, vw = weights(morris), weights(vaughan)
    cert = {"kind": "non-FC", "weights": weights(potential), "blocks": []}
    for i, edges in enumerate(at, 1):
        neighbours = [j for row in edges for j in row if j != i]
        require(len(set(neighbours)) == len(neighbours))
        require(len(edges) == (need if i <= core else 1))
        require(sum(j <= high for j in neighbours) ==
                (need*h if i <= high else a*h-1 if i <= core else 0))
        require(sum(j > core for j in neighbours) ==
                (0 if i <= high else r if i <= core else r-1))
        count, value = restricted(i, edges, n, mw)
        require(value >= 0)
        size, score = restricted(i, edges, n, vw)
        require(size == count and score == slack*size)
        part = []
        for row in edges:
            order = sorted(j for j in row if j != i)
            minima = [1 << z for z, j in enumerate(order) if i <= core or j > core]
            part.append({"labels": order, "minima": minima})
        cert["blocks"].append(part)
    data = {"n": n, "rows": rows}
    report = checker(data, cert)
    require(report == ("non-FC", k*len(rows), r))
    print("example", k, high, low, n, len(rows), "max degree", need,
          "slack", slack, *report)
    if show:
        print("Morris", *morris)
        print("Vaughan", *vaughan, "divisor", sum(vw)+slack)
        print("potential", *potential)
    return data, cert


def test():
    for k in range(4, 257):
        construction["parameters"](k, 1)
        coefficients(k, 1, 0)
        coefficients(k, 0, 1)
    print("slot counts and two RHS coefficients", 4, 256)
    for k in range(4, 17):
        coefficients(k)
    print("exact RHS", 4, 16)
    case, cert = check(4, hundred(), True)
    f = base / "examples"
    require(case == json.loads((f / "hundred.json").read_text()))
    require(cert == json.loads((f / "hundred.blocks.json").read_text()))
    for k in (4, 5):
        check(k, generated(k))
    for k in (6, 7):
        n, low, high, labels = construction["lift"](k, 1)
        print("core lift", k, n, low, high, n*len(labels))


if __name__ == "__main__":
    test()
