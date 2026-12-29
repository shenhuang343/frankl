"""Rebuild the typed incidence counts and the explicit seven-uniform example.

With --sets, write the sorted seven-element sets to standard output.
Otherwise check the parameters, the four-weight bound and the block totals.
All arithmetic here is integral unless a Fraction is explicit.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd
import sys


TYPES = tuple(product(range(2), repeat=2))


def check(truth):
    if not truth:
        raise ArithmeticError("central residue check failed")


def margins(counts):
    a, b, c, d = counts
    return a+b+c+d, c+d, b+d


def parameters(k):
    h = (k-1)//2
    D = 2**(k-1)-1
    check(h >= 3 and k == 2*h+1 and D % (h*k) == 0)
    u = (D//(k*h))//2
    A = h*(2*u+1)
    F = (k+1)*A
    a = k*u+h
    low = (A-1)//2
    check(D == h*k*(2*u+1) == a*(k-1)+h and h % 2 == 1 and u >= 1)
    plus, minus = 2*D+h+1, 2*D-h-1
    J = 4*k*A*A-1
    nodes = [(F+h-1)*plus, (h+1)*(2*A+1)*minus,
             (F-h+1)*minus, (h+1)*(2*A-1)*plus]
    edges = [(h+1)*(h*(2*u+1)*(2*u+3)-u-1)*plus,
             (h*(h+1)*(4*u*u-1)-h*(u+1)+u-1)*minus,
             (h+1)*(h*(2*u-1)*(2*u+1)+u)*minus,
             (h*(h+1)*(2*u+1)*(2*u+3)+h*u-u-2)*plus]
    check(min(nodes+edges) > 0)
    check(sum(nodes) == 4*(h+1)*J)
    check(sum(edges) == 2*((h+1)*(2*u+1)*J-2*h*A))
    cutoff = Fraction(D, k-1) - Fraction((k-1)*k*D, (k+1)*(4*D**2-k))
    check(Fraction(k*sum(edges), sum(nodes)) == cutoff)
    table, weights, row, col = [], [], [], []
    for i, (s, z) in enumerate(TYPES):
        deg, t, w = a+s, low+(u+1)*s+z, low+s+(u+s)*z
        check(0 < t < deg and 0 < w < deg)
        corner = ((h+1)//2-s*(1-z))*edges[1]
        n = nodes[i]
        table.append([(deg-t)*n-corner, corner, (t-w)*n+corner, w*n-corner])
        weights.append((F+1)*(h*a+low)+h*(F*s+z))
        row.append((deg, t, w))
        col.append((k, h+s, h+z))
    check(3*max(weights) <= 4*min(weights))
    check(min(x for block in table for x in block) > 0)
    base = k*weights[0]+h*h*(F+1)
    for i in range(4):
        check(margins(table[i]) == tuple(v*nodes[i] for v in row[i]))
        check(margins([v[i] for v in table]) == tuple(v*edges[i] for v in col[i]))
        deg, t, w = row[i]
        check(deg*base+h*(F*t+w) == (D+deg)*weights[i])

    # Substitute in the general upper bound before simplifying the expressions.
    x = Fraction(weights[0], h)
    G = [2*(k*x+(h+j)*F+h)+1 for j in (0, 1)]
    intercept = [(k*x+(h+j)*F)**2-h*(h+1) for j in (0, 1)]
    slopes, constants = [], []
    for s in (0, 1):
        t = low+(u+1)*s
        value = x+s*F
        price = (a+s)*G[0]-(D+a+s)*(2*value+1)+(G[1]-G[0])*(t+1)
        check(0 <= price == F+1-2*s <= G[1]-G[0])
        slopes.append(price)
        constants.append(-(D+a+s)*value**2-price*t)
    W = intercept[1]-intercept[0]+h*slopes[0]+(h+1)*slopes[1]
    unit = constants[1]-constants[0]+(a+1)*W
    rate = intercept[0]-h*W+k*unit
    bill = a*unit-constants[0]
    check(G[0] >= 2*(x+F)+1 and F**2+slopes[1]-slopes[0] >= 0)
    check(unit+x**2-G[0]+2*x+1 == (F-1)**2*(F+1))
    check(W-unit-(x+F)**2 == F**2*(F-1))
    check(2*h*rate == (h+1)**2*(F**2-1)*J)
    check(rate > 0 and k*bill == cutoff*rate)
    factor = gcd(*nodes, *edges, *[x for r in table for x in r])
    check(factor == gcd(sum(nodes), sum(edges)))
    half = (h+1)//2
    check(factor == 4*gcd(half, 2*u+1)*(1+half % 2))
    Amax = [max((r[c]+n-1)//n for r, n in zip(table, nodes)) for c in range(4)]
    Bmax = max((v+m-1)//m for r in table for v, m in zip(r, edges))
    d, r = a+1, k-1
    for c in range(4):
        if k == 7:
            check(Amax[c] <= (2 if c == 1 or c == 2 else 7) and Bmax <= 3)
            cap = Amax[c]*(r*(1+Bmax*d)+(1+r*d)*Bmax)
        else:
            check(k >= 19 and u >= 766)
            cap = 2*r*d*(1+r*d)
        check(min(row[c] for row in table) > factor*cap)
    return ([x//factor for x in nodes], [x//factor for x in edges],
            [[x//factor for x in r] for r in table], weights, row, col)


def split(population, quotas, total, i):
    """Round the 01 entry first. The three margins then determine the rest."""
    d, t, w = quotas
    low, remainder = divmod(total, population)
    b = low+(i < remainder)
    counts = [d-t-b, b, t-w+b, w-b]
    check(min(counts) >= 0 and margins(counts) == quotas)
    return counts


def matching():
    """Reproducible matching of equal-size piles on the two sides."""
    nodes, edges, table, _, row, col = parameters(7)
    piles = [[[] for _ in nodes] for _ in nodes]
    rows, kind, label = [], [], []
    for i, n in enumerate(nodes):
        for v in range(n):
            kind.append(i)
            counts = split(n, row[i], table[i][1], v)
            for j, amount in enumerate(counts):
                piles[i][j].extend([len(kind)-1]*amount)
    state = 1
    for i in range(4):
        for j in range(4):
            vals = piles[i][j]
            check(len(vals) == table[i][j])
            for index in range(len(vals)-1, 0, -1):
                state = 48271*state % 2147483647
                m = state % (index+1)
                vals[m], vals[index] = vals[index], vals[m]
    for j, m in enumerate(edges):
        for e in range(m):
            members = []
            for i, amount in enumerate(split(m, col[j], table[1][j], e)):
                for _ in range(amount):
                    members.append(piles[i][j].pop())
            rows.append(members)
            label.append(j)
    check(not any(vals for blocks in piles for vals in blocks))
    return rows, kind, label


def construct():
    """For this instance only, remove repeated point pairs by local switches."""
    rows, kind, label = matching()
    pair = Counter()
    loc = [[[] for _ in range(4)] for _ in range(4)]
    for i, e in enumerate(rows):
        for j, u in enumerate(e):
            loc[kind[u]][label[i]].append((i, j))
            for v in e[:j]:
                pair[u, v] += 1
                pair[v, u] += 1

    def bad(i, j):
        e = rows[i]
        u = e[j]
        return any(pair[u, v] > 1 for a, v in enumerate(e) if a != j)

    def ok(i, j, w):
        return all(v != w and pair[v, w] == 0 for a, v in enumerate(rows[i]) if a != j)

    def change(i, j, w):
        e = rows[i]
        u = e[j]
        for a, v in enumerate(e):
            if j != a:
                pair[u, v] -= 1
                pair[v, u] -= 1
                pair[w, v] += 1
                pair[v, w] += 1
        e[j] = w

    pos = 0
    for i, e in enumerate(rows):
        for j, u in enumerate(e):
            if not bad(i, j):
                continue
            group = loc[kind[u]][label[i]]
            pos = (pos+53) % len(group)
            for shift in range(len(group)):
                a, b = group[(pos+shift) % len(group)]
                w = rows[a][b]
                if a != i and u != w and ok(i, j, w) and ok(a, b, u):
                    change(i, j, w)
                    change(a, b, u)
                    break
            else:
                raise ArithmeticError("no admissible switch")
        check(not any(bad(i, j) for j in range(7)))
    check(max(pair.values()) == 1)
    return sorted(tuple(sorted(e)) for e in rows)


def report():
    valid = [k for k in range(7, 3001) if (2**(k-1)-1) % (k*(k-1)//2) == 0]
    print("Admissible k from 7 through 3000")
    print(*valid)
    print("k, bit lengths of n and m after common scaling, exact mean for k <= 19")
    for k in valid:
        nodes, edges, table, weights, row, col = parameters(k)
        n, m = sum(nodes), sum(edges)
        info = [Fraction(k*m, n)] if k <= 19 else []
        print(k, n.bit_length(), m.bit_length(), *info)
        if k == 7:
            for name, data in (("point counts", nodes), ("edge counts", edges),
                               ("scaled weights", weights), ("point quotas", row),
                               ("edge quotas", col), ("table", table)):
                print(name, *data)
            check((n, m) == (9068, 13575) and gcd(n, m) == 1)


if __name__ == "__main__":
    if sys.argv[1:] == ["--sets"]:
        for edge in construct():
            print(*edge)
    elif len(sys.argv) == 1:
        report()
    else:
        raise SystemExit("usage  python3 central.py [--sets]")
