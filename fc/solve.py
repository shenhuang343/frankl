"""Generate integer certificates for Frankl-completeness on a marked ground.

Input is {"n": N, "rows": [[1, 2, 3], ...]}. Labels run from 1 to N.
The algorithm is exponential in N. The checker is a separate program.
"""
from collections import deque
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
import argparse
import json
import sys


def ensure(condition):
    if not condition:
        raise ArithmeticError("solver invariant failed")


def integers(vals):
    den = lcm(*(v.denominator for v in vals))
    vec = [int(den*v) for v in vals]
    div = gcd(*vec)
    ensure(div > 0 and min(vec) >= 0)
    return [v//div for v in vec]


def optimize(n, rows):
    """Maximize the minimum balance on the simplex, including a zero test.

    Eliminate the last weight, translate the margin by M and start with
    nonnegative slack variables. Use Bland's pivot rule and exact fractions.
    Only nonbasic columns are stored, plus the right side.
    """
    m = 1 << (n-1)
    tab = [[1]*(n-1)+[0, 1], [0]*(n-1)+[1, m]]
    for row in rows:
        tab.append([row[-1]-x for x in row[:-1]] + [1, m+row[-1]])
    basic = list(range(n, n+len(tab)))
    cols = list(range(n))
    tab.append([0]*(n-1)+[-1, 0])
    tab = [[Fraction(x) for x in line] for line in tab]
    while True:
        entering = [i for i in range(n) if tab[-1][i] < 0]
        if not entering:
            break
        j = min(entering, key=cols.__getitem__)
        k = min((r for r in range(len(basic)) if tab[r][j] > 0),
                key=lambda r: (tab[r][-1]/tab[r][j], basic[r]))
        piv, tab[k][j] = tab[k][j], Fraction(1)
        tab[k] = [x/piv for x in tab[k]]
        for r, line in enumerate(tab):
            if r != k and line[j]:
                coef, line[j] = line[j], Fraction(0)
                tab[r] = [x-coef*y for x, y in zip(line, tab[k])]
        cols[j], basic[k] = basic[k], cols[j]
    out = [Fraction(0)]*n
    for r, var in enumerate(basic):
        if var < n:
            out[var] = tab[r][-1]
    margin = out.pop()-m
    out.append(1-sum(out))
    ensure(margin == min([0]+[sum(v*q for v, q in zip(row, out)) for row in rows]))
    return integers(out), margin


def multipliers(rows):
    """Solve R^T z = -1. A strict right witness guarantees z > 0."""
    n = len(rows)
    a = [list(map(Fraction, col))+[Fraction(-1)] for col in zip(*rows)]
    for i in range(n):
        k = next(k for k in range(i, n) if a[k][i])
        a[i], a[k] = a[k], a[i]
        a[i] = [v/a[i][i] for v in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [v-a[k][i]*w for v, w in zip(a[k], a[i])]
    z = integers([r[-1] for r in a])
    ensure(min(z) > 0)
    ensure(all(sum(x*y for x, y in zip(z, col)) < 0 for col in zip(*rows)))
    return z


class Dinic:
    """Directed edges stored in adjacent forward and reverse slots."""
    def __init__(self, n):
        self.adj = [[] for _ in range(n)]
        self.end = []
        self.left = []

    def arc(self, u, v, c):
        i = len(self.left)
        self.adj[u].append(i)
        self.adj[v].append(i+1)
        self.left.extend((c, 0))
        self.end.extend((v, u))
        return i

    def solve(self, s, t):
        end, left, adj = self.end, self.left, self.adj
        value = 0
        while True:
            lev = [-1]*len(adj)
            lev[s] = 0
            todo = deque([s])
            while todo:
                x = todo.popleft()
                for i in adj[x]:
                    y = end[i]
                    if left[i] and lev[y] == -1:
                        lev[y] = lev[x]+1
                        todo.append(y)
            if lev[t] == -1:
                return value, lev
            cur = [0]*len(adj)
            # Augment along one path at a time, with an explicit stack.
            path = []
            x = s
            while True:
                if x == t:
                    inc = min(left[i] for i in path)
                    for i in path:
                        left[i] -= inc
                        left[i ^ 1] += inc
                    value += inc
                    path.clear()
                    x = s
                while cur[x] < len(adj[x]):
                    i = adj[x][cur[x]]
                    if left[i] and lev[end[i]] == lev[x]+1:
                        path.append(i)
                        x = end[i]
                        break
                    cur[x] += 1
                else:
                    if x == s:
                        break
                    x = end[path.pop() ^ 1]
                    cur[x] += 1


class Face:
    def __init__(self, n, p, i):
        self.n, self.i = n, i
        self.rest = [j for j in range(n) if j != i]
        petals = {x ^ (1 << i) for x in p if x & (1 << i)}
        self.nodes = [x for x in range(1 << n)
                      if not (x & (1 << i)) and all(x & y for y in petals)]
        self.index = {x: k for k, x in enumerate(self.nodes)}

    def cut(self, weights):
        """Return (cut vector, minimal vertices) or a feasible flow."""
        if not weights[self.i]:
            return None, []
        s = len(self.nodes)
        t = s+1
        g = Dinic(s+2)
        edges = []
        for k, y in enumerate(self.nodes):
            g.arc(k, t, weights[self.i])
            for j in self.rest:
                if weights[j] and y & (1 << j):
                    x = y ^ (1 << j)
                    u = self.index.get(x, s)
                    edges.append((x, j, g.arc(u, k, weights[j])))
        value, lev = g.solve(s, t)
        if value == s*weights[self.i]:
            return None, [[x, j+1, g.left[a ^ 1]] for x, j, a in edges if g.left[a ^ 1]]
        # Largest sink side of a minimum cut, hence increasing.
        bad = {x for k, x in enumerate(self.nodes) if lev[k] < 0}
        ensure(all(x | (1 << j) in bad for x in bad for j in self.rest))
        vector = tuple(2*sum((x >> j) & 1 for x in bad)-len(bad) for j in range(self.n))
        v = sum(x*y for x, y in zip(vector, weights))
        ensure(v == value-s*weights[self.i] < 0)
        minima = sorted(x for x in bad if not any(
            x & (1 << j) and x ^ (1 << j) in bad for j in self.rest))
        return vector, minima


def prescribe(data):
    n, rows = data["n"], data["rows"]
    if type(n) is not int or n < 1 or type(rows) is not list:
        raise ValueError("expected a positive integer n and a list of rows")
    masks = set()
    for row in rows:
        if (type(row) is not list or any(type(j) is not int or not 1 <= j <= n for j in row)
                or len(set(row)) != len(row)):
            raise ValueError("rows must have distinct labels from 1 through n")
        masks.add(sum(1 << (j-1) for j in row))
    return n, masks


def solve(data):
    n, masks = prescribe(data)
    faces = [Face(n, masks, i) for i in range(n)]
    rows = []
    while True:
        weights, margin = optimize(n, rows)
        checks = [face.cut(weights) for face in faces]
        if margin < 0:
            ensure(all(v is not None for v, _ in checks))
            return {"kind": "non-FC", "potential": weights,
                    "minima": [a for _, a in checks],
                    "multiplicities": multipliers([v for v, _ in checks])}
        added = [v for v, _ in checks if v is not None]
        if not added:
            return {"kind": "FC", "weights": weights, "flows": [f for _, f in checks]}
        ensure(all(v not in rows for v in added))
        rows.extend(added)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    cert = solve(json.loads(parser.parse_args().input.read_text()))
    json.dump(cert, sys.stdout, separators=(",", ":"))
    print()
