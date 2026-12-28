"""A strict solution in the power-of-two case. The five-set example has 605 points."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path
import json

base = Path(__file__).resolve().parent
main = run_path(str(base / "degree.py"))
restricted = main["restricted"]
require = main["require"]
checker = main["checker"]


def strict_weights(r, C=None, E=None):
    D = 2**r-1
    a, h = divmod(D, r)
    d, x, G = a+1, a*h-1, r*a
    require(r >= 4 and h+1 == r and a >= 3 and d % r == 0)
    require(1+(d-2)+1 == d and d//r+(x//r) == a and x % r == 0)

    def scores(U, V, L, W, F):
        return (2*V+(d-2)*L-a*U, (x+1)*(U-V)-h*V+r*W,
                x*(U-L)-h*L+r*F, V-G*W, L-G*F)

    if C is None:
        C = D*(2*Fraction(D+1, D)**d-1)
        E = D+2
    Y = a*C+E
    T = x*C+Y
    V = d*(x+1)*T-2*Y
    L = V-T
    weights = (r*(d*L+2*Y), G*V, G*L, V-2*x*E, L-2*x*E)
    slack = 2*x*G
    require(min(weights) > 0 and scores(*weights) == tuple(slack*z for z in (C, C, C, E, E)))
    mul = lcm(*(v.denominator for v in weights))
    M = x+1
    k = r+1
    potential = ((d*M+1)*k, (a*M+1)*k, a*M*k, 1, 1)
    require(scores(*potential)[:3] == ((2-a)*k, -h*k+r, -1))
    require(r-1 < 2**(r-1)-1)
    simple = (d*G, a*G, a*G, a, a)
    require(scores(*simple) == (0, G, 0, 0, 0))
    return tuple(int(v*mul) for v in weights), mul*slack, potential, simple


def example():
    # Number high points first, then the two kinds of low points and their leaves.
    rows = []
    pairs = [(j, (j+1) % 40) for j in range(40)]+[(j, j+20) for j in range(20)]
    for i, (j, l) in enumerate(pairs):
        rows.append([181+j, 181+l, 3*i+1, 3*i+2, 3*i+3])
    for i in range(45):
        rows.append([221+i]+[1+i+45*q for q in range(4)])
        rows.append([221+i]+[1+(i+4+q) % 45+45*q for q in range(4)])
    rows.extend([[i+1+36*q for q in range(5)] for i in range(36)])
    rows.extend([[221+5*i+q for q in range(5)] for i in range(9)])
    rows.extend([[181+i]+[266+4*i+q for q in range(4)] for i in range(85)])
    return {"n": 605, "rows": rows}


def test_case():
    data = example()
    n = data["n"]
    m = [180, 40, 45, 160, 180]
    role = [j for j, count in enumerate(m) for _ in range(count)]
    rows = data["rows"]
    require(len(rows) == 280 and len(role) == n)
    at = [[] for _ in role]
    for row in rows:
        require(len(set(row)) == len(row) == 5)
        for p in row:
            require(1 <= p <= n)
            at[p-1].append(row)
    vals, slack, potential, easy = strict_weights(4)
    v = [vals[t] for t in role]
    small = [easy[t] for t in role]
    cert = {"kind": "non-FC", "weights": [potential[t] for t in role], "blocks": []}
    matrix = [(12, 2, 2, 0, 0), (9, 3, 0, 4, 0), (8, 0, 4, 0, 4),
              (0, 1, 0, 3, 0), (0, 0, 1, 0, 3)]
    queue = [1]
    seen = {1}
    for i in queue:
        edges = at[i-1]
        part, neighbours = [], []
        for row in edges:
            order = sorted(j for j in row if j != i)
            neighbours.extend(order)
            for j in order:
                if j not in seen:
                    seen.add(j)
                    queue.append(j)
            minima = [1 << z for z, j in enumerate(order) if i <= 265 or j > 265]
            part.append({"labels": order, "minima": minima})
        require(len(set(neighbours)) == len(neighbours))
        counts = tuple(sum(role[j-1] == t for j in neighbours) for t in range(5))
        require(counts == matrix[role[i-1]])
        require(len(edges) == (4 if i <= 265 else 1))
        size, score = restricted(i, edges, n, v)
        require(score == slack*size > 0)
        require(restricted(i, edges, n, small)[1] >= 0)
        cert["blocks"].append((i, part))
    require(len(seen) == n)
    cert["blocks"] = [part for i, part in sorted(cert["blocks"])]
    report = checker(data, cert)
    require(report == ("non-FC", 1400, 4))
    print("five-sets", n, len(rows), *report)
    print("Vaughan", *vals, "slack", slack, "divisor", sum(v)+slack)
    print("potential", *potential)
    return data, cert


def test():
    for i in range(2, 9):
        r = 2**i
        strict_weights(r, 1, 0)
        strict_weights(r, 0, 1)
    print("slot counts and RHS coefficients", 4, 256, "powers of two")
    for r in (4, 8, 16):
        strict_weights(r)
    print("exact RHS", 4, 8, 16)
    case, cert = test_case()
    f = base / "examples"
    require(case == json.loads((f / "strict.json").read_text()))
    require(cert == json.loads((f / "strict.blocks.json").read_text()))


if __name__ == "__main__":
    test()
