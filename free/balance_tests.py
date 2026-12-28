"""Direct tests on finite union-closed families and damaged certificates."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import balance as b
from tests import expect_rejection


def subsets(x):
    i = x
    while True:
        yield i
        if not i:
            return
        i = (i-1) & x


def least(rows, ground):
    return min((m for m in subsets(ground) if all(not y or y & m for y in rows)),
               key=int.bit_count)


def holds(rows, point):
    for expr in rows:
        assert sum(c*point.get(k, 0) for k, c in expr.items()) <= 0


def shifted(r, sets):
    full = (1 << r)-1
    n, a = 13, 13-r
    grouped = {}
    used = 0
    for family in sets:
        u = least(family, full).bit_count()
        if not 0 < u < r:
            continue
        if u not in grouped:
            grouped[u] = [row for row in b.chains(n, u+a-b.free(n, a))
                          if any(len(x) >= 2 and x[0] in ('D', 'S', 'L') and x[1] == a
                                 for x in row)]
        x = defaultdict(Q)
        for z in family:
            i = z.bit_count()
            if i < r:  # The full extension and the empty one share a key.
                x[b.key((n,), a, a+i)] += Q(1, comb(r, i))
        singles = sum(e for e in family if e.bit_count() == 1)
        x['D', a, singles.bit_count()] = 1
        for K in subsets(full):
            k = K.bit_count()
            j = u-r+k
            if j <= 0:
                continue
            L = K & singles
            l = L.bit_count()
            x['L', a, k, l] += Q(1, comb(r, k))
            if l >= j:
                continue
            remainder = [z for z in family if not z & ~(K ^ L)]
            T = least(remainder, K ^ L)
            h = j-l
            assert T.bit_count() >= h
            select = sorted(i for i in subsets(T) if i.bit_count() == 1)[:h]
            witnesses = [min(z for z in remainder if z & T == i) for i in select]
            seen = set(subsets(L))
            for g in range(1, h+1):
                for rows in combinations(witnesses, g):
                    z = 0
                    for y in rows:
                        z |= y
                    e = (z & ~T).bit_count()
                    assert 1 <= e <= k-j
                    x['S', a, k, l, g, e] += Q(1, comb(r, k)*comb(h, g))
                    for part in subsets(L):
                        assert z | part in family and z | part not in seen
                        seen.add(z | part)
        assert all(0 <= v <= 1 for v in x.values())
        holds(grouped[u], x)
        used += 1
    return used


def families(r):
    top = (1 << r)-1
    if r == 4:
        for mask in range(1 << (top-1)):
            rows = {0, top} | {i for i in range(1, top) if mask >> (i-1) & 1}
            if all(x | y in rows for x, y in combinations(rows, 2)):
                yield rows
    else:
        rng = Random(r)
        for _ in range(60):
            rows = {0, top}
            for _ in range(rng.randrange(1, 18)):
                y = rng.randrange(1, top)
                rows |= {z | y for z in rows}
            yield rows


def walk_layer(n, d, rows):
    val = defaultdict(Q)
    level = {frozenset(rows): Q(1)}
    dropped = stopped = 0
    for t in range(d, 0, -1):
        following = defaultdict(Q)
        for layer, chance in level.items():
            root = max(layer)
            s = root.bit_count()
            assert all(not y & ~root for y in layer)
            for i, count in Counter(y.bit_count() for y in layer).items():
                val[b.state(n, d, s, t, i)] += chance*count/comb(s, i)
            if t == 1:
                continue
            for j in range(n):
                if not (root >> j & 1):
                    continue
                reduced = frozenset(y for y in layer if not (y >> j & 1))
                if not reduced:
                    stopped += 1
                    continue
                h = max(reduced).bit_count()
                dropped += h < s-1
                assert h >= b.floor(n, d)[t-1]
                following[reduced] += chance/s
                for i, count in Counter(y.bit_count() for y in reduced).items():
                    val[s, t, h, i] += chance*count/(s*comb(h, i))
        level = following
    assert val[()] == 1 and all(0 <= v <= 1 for v in val.values())
    holds(b.outside(n, d), val)
    return dropped, stopped


def layers():
    totals = [0, 0]
    count = 0
    for n, d, width in [(9, 3, 8), (10, 3, 8), (11, 4, 9), (11, 5, 10)]:
        internal = {s for s in range(1 << width) if s.bit_count() >= width-d+1}
        internal.update([0, (1 << n)-1])
        for i in range(width+1):
            for j in range(n-width+1):
                seed = (1 << i)-1 | (((1 << j)-1) << width)
                layer = {s | seed for s in internal}
                for index, amount in enumerate(walk_layer(n, d, layer)):
                    totals[index] += amount
                count += 1
    assert min(totals) > 0
    print("Exterior layers, support drops and stops", count, *totals)


def mutations():
    checks = 0
    for n, d, p, q, rich, strong, end in b.CASES:
        for inside in ([True, False] if p else [True]):
            data = list(b.inside(n, d, rich, strong) if inside else b.outside(n, d))
            goal = b.goal(n, d, p, q, inside)
            weights = b.load(n, "balance-in" if inside else "balance-out")
            for bad in [weights+[weights[0]], [[0, -1]], [[len(data), 1]]]:
                expect_rejection(lambda: b.lower(goal, data, bad))
                checks += 1
            _, _, value = b.lower(goal, data, [])
            if inside:
                assert -(-value//b.SCALE)-p+p*end <= q*n*((end-1)//2)
            else:
                assert value < 0
            checks += 1
    print("Mutations and empty certificates rejected", checks)


if __name__ == "__main__":
    print("Extension families at sizes 4 to 7", *[shifted(r, families(r)) for r in range(4, 8)])
    layers()
    mutations()
    print("Balance controls passed")
