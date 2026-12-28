"""Check universal finite lists of tests for each non-FC triple component."""
from itertools import combinations
from math import comb, lcm, prod
from pathlib import Path
import json

# Generators, counts of each face test in the long rotation, tag budget.
patterns = {
    "P1": ("123", [1, 1, 1], 3),
    "P2": ("123 345", [1, 1, 3, 1, 1], 17),
    "P3": ("123 345 567", [2, 2, 6, 3, 6, 2, 2], 51),
    "P4": ("123 345 567 789", [8, 8, 23, 11, 27, 11, 23, 8, 8], 255),
    "D2": ("123 124", [3, 3, 1, 1], 22),
    "D3": ("123 124 356", [6, 6, 5, 2, 2, 2], 54),
    "D4": ("123 124 356 678", [46, 46, 42, 14, 17, 35, 12, 12], 449),
}
# A pair of histograms. Fill all unused positions with full cubes.
pairs = {
    "P4": [[0, 0, 3, 1, 3, 3, 5, 1, 1], [2, 2, 3, 2, 4, 0, 1, 1, 1]],
    "D4": [[8, 8, 0, 2, 5, 8, 0, 0], [5, 5, 11, 2, 0, 2, 3, 3]],
}


def require(ok):
    if not ok:
        raise ArithmeticError("invalid list of triple tests")


def compute(tag):
    text, c, _ = patterns[tag]
    n = len(c)
    rows = [set(map(int, s)) for s in text.split()]
    labels = range(1, n+1)
    require(set.union(*rows) == set(labels))
    base = {frozenset()}
    for row in rows:
        base.update({x | row for x in base})
    cube = [set(x) for k in range(n+1) for x in combinations(labels, k)]
    tests = [[x for x in cube if i not in x or any(i in u and u <= x for u in rows)]
             for i in labels]

    def balance(h):
        return [2*sum(j in x for x in h)-len(h) for j in labels]

    return len(base), balance(base), list(map(len, tests)), list(map(balance, tests))


def dot(c, b):
    return sum(x*y for x, y in zip(c, b, strict=True))


def score(counts, rows):
    return [dot(counts, v) for v in zip(*rows)]


def power_table(tag):
    a, initial, sizes, matrix = compute(tag)
    _, c, _ = patterns[tag]
    limit = max(map(sum, pairs[tag])) if tag in pairs else sum(c)
    found = []
    for m in range(1, limit):
        debt = [max(x, 0)*a**(m-1) for x in initial]
        counts = [0]*len(c)
        rows = [[v*s**(m-1) for v in row] for row, s in zip(matrix, sizes)]
        while max(debt) >= 0:
            i = debt.index(max(debt))
            counts[i] += 1
            require(sum(counts) <= 1000)
            debt = [x+y for x, y in zip(debt, rows[i])]
        found.append(counts)
    return found


def certify(tag, short):
    a, initial, sizes, matrix = compute(tag)
    _, c, bound = patterns[tag]
    n = len(c)
    T = sum(c)
    D = lcm(*sizes)
    norm = [[z*(D//s) for z in row] for row, s in zip(matrix, sizes)]
    require(min(c) >= 0 and max(score(c, norm)) <= -1)
    require(min(sizes)**T >= D*a**T)
    k = len(short)+1
    require(k == (max(map(sum, pairs[tag])) if tag in pairs else T))
    for m, times in enumerate(short, 1):
        require(len(times) == n and all(type(z) is int and z >= 0 for z in times))
        weights = [x*h**(m-1) for x, h in zip(times, sizes)]
        net = score(weights, matrix)
        require(all(z+max(u, 0)*a**(m-1) < 0 for z, u in zip(net, initial)))
    if tag in pairs:
        combined = [0]*n
        for counts in pairs[tag]:
            require(len(counts) == n and min(counts) >= 0)
            weight = 2**(n*(k-sum(counts)))*prod(h**v for h, v in zip(sizes, counts))
            net = score(counts, norm)
            combined = [x+weight*y for x, y in zip(combined, net)]
        require(max(combined) <= -D*a**k)
    if tag == "P1":
        require(initial == [0]*n and len(set(sizes)) == 1)
        require(max(score(c, matrix)) < 0 and T == bound)
        return (T, k, max(map(sum, short)), 0, T)
    # At most T(T-1)-1 components remain to check. For larger counts
    # use multiples of T and T+1, with one list per nonzero multiple.
    require(2*T+1 <= bound)
    cap = T*(T-1)
    # Cost of a repeated rotation on any positive multiple of g.
    best = [0]+[bound+1]*(cap-1)
    for g in range(T, bound+1):
        for m in range(g, cap, g):
            best[m] = min(best[m], g)
    # Add any number of groups of sizes below T.
    for r in range(1, T):
        cost = sum(short[r-1]) if r < k else 2*r
        for m in range(r, cap):
            best[m] = min(best[m], best[m-r]+cost)
    require(max(best) <= bound)
    return (T, k, max(map(sum, short)), cap-1, max(best))


if __name__ == "__main__":
    path = Path(__file__).resolve().with_name("triple_powers.json")
    table = json.loads(path.read_text())
    for tag, (_, c, limit) in patterns.items():
        require(power_table(tag) == table[tag])
        print(tag, *certify(tag, table[tag]), limit)
    total = sum(k for _, _, k in patterns.values())
    require(total <= comb(12, 6))
    print("total", total, "available", comb(12, 6))
