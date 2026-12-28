"""Classify connected systems of up to five quadruples, with no support bound."""
from collections import Counter
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
sv = run_path(str(base / "solve.py"))
verify = run_path(str(base / "verify.py"))["check"]


def need(test):
    if not test:
        raise ArithmeticError("connected-system check failed")


def table(k):
    # Compare incidence columns after permuting the k rows.
    out = []
    for p in permutations(range(k)):
        out.append(tuple(sum(1 << j for j in range(k) if t & (1 << p[j]))
                         for t in range(1 << k)))
    return out


def extend(k, parents):
    maps = table(k)
    bit = 1 << (k-1)
    candidates = set()
    for prev in parents:
        for r in range(1, 5):
            for sub in combinations(range(len(prev)), r):
                if r == 4:
                    common = bit-1
                    for j in sub:
                        common &= prev[j]
                    if common:
                        continue  # the proposed row already occurs
                new = [t+bit if j in sub else t for j, t in enumerate(prev)]
                new += [bit]*(4-r)
                candidates.add(tuple(sorted(new)))
    out = set()
    while candidates:
        cols = candidates.pop()
        orbit = {tuple(sorted(mp[c] for c in cols)) for mp in maps}
        candidates.difference_update(orbit)
        out.add(min(orbit))
    return out


def matrix(n, rows):
    # Inclusion-exclusion for the upper half, with -2^(n-1) on the diagonal.
    ans = [[-(1 << (n-1)) if i == j else 0 for j in range(n)] for i in range(n)]
    for k in range(1, len(rows)+1):
        for part in combinations(rows, k):
            union = set.union(*part)
            mass = (1 if k % 2 else -1) * (1 << (n-len(union)))
            for i in set.intersection(*part):
                for j in union:
                    ans[i][j] += mass
    return ans


def reject(q):
    # Attempt Q^T z = -1. The final integer combination is checked directly.
    n = len(q)
    a = [list(col)+[-1] for col in zip(*q)]
    for i, pivot in enumerate(a):
        if pivot[i] >= 0:
            return False
        for j in range(i+1, n):
            if a[j][i]:
                u, v = -pivot[i], a[j][i]
                g = gcd(u, v)
                a[j] = [u//g*x + v//g*y for x, y in zip(a[j], pivot)]
    z, scale = [], 1
    for i in reversed(range(n)):
        row = a[i]
        t = sum(x*y for x, y in zip(row[i+1:n], z))-row[-1]*scale
        g = gcd(-row[i], t)
        z = [t//g]+[(-row[i]//g)*x for x in z]
        scale *= -row[i]//g
    need(min(z) > 0 and scale > 0)
    for col in zip(*q):
        need(sum(x*y for x, y in zip(z, col)) == -scale)
    return True


def classify(k, cols):
    n = len(cols)
    rows = [{i for i, c in enumerate(cols) if c & (1 << j)} for j in range(k)]
    need(all(len(t) == 4 for t in rows) and len(set(map(frozenset, rows))) == k)
    q = matrix(n, rows)
    if reject(q):
        return False
    data = {"n": n, "rows": [[i+1 for i in sorted(t)] for t in rows]}
    cert = sv["solve"](data)
    need(verify(data, cert)[0] == "FC")
    w = cert["weights"]
    need(all(sum(a*b for a, b in zip(w, row)) >= 0 for row in q))
    return True


if __name__ == "__main__":
    print("blocks connected_orbits negative FC (support,FC_count)")
    level = {(1, 1, 1, 1)}
    for k in range(1, 6):
        if k > 1:
            level = extend(k, level)
        yes = Counter(len(cols) for cols in sorted(level) if classify(k, cols))
        count = sum(yes.values())
        print(k, len(level), len(level)-count, count, sorted(yes.items()))
