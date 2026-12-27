"""Additional integer checks, examples and corruptions. Python standard library only."""
import importlib.util
from io import BytesIO
from pathlib import Path
from fractions import Fraction as Q
from math import prod
from collections import Counter

spec = importlib.util.spec_from_file_location('replay', Path(__file__).with_name('replay.py'))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)

def coverage():
    classified = set()
    packed = [0]*65536
    counts = [0,0,0]
    for mask in range(1,65536):
        rows = [x for x in range(16) if mask >> x & 1]
        edges = [(1 << x | 1 << y, x | y) for x in rows for y in rows
                 if x < y and not mask >> (x | y) & 1]
        if not edges:
            classified.add(mask)
        else:
            packed[mask] = 2 if any(not (u & t) and v != w
                for u,v in edges for t,w in edges) else 1
        counts[packed[mask]] += 1
    v.demand(classified == {v.code(r) for r in v.generate()}, "closure")
    tested = 0
    for d in (1,2):
        for a in range(1,1 << (1 << d)):
            for b in range(1,1 << (1 << (4-d))):
                c = v.code(x | (y << d) for x in range(1 << d) if a >> x & 1
                           for y in range(1 << (4-d)) if b >> y & 1)
                v.demand(packed[c] <= packed[a]*b.bit_count() + packed[b]*a.bit_count(),
                         "inconsistent allowance")
                tested += 1
    v.demand(counts == [4959,18876,41700], "packing counts")
    print("packing counts", *counts, "product tests", tested)

def different_pasts():
    # A = {1,2}. For two uniform laws the off-diagonal table (2,1,1,2)
    # in sixths produces three equal output masses. With a uniform first
    # input but a second input fixed at word 1 there is only one coupling.
    first = (1,2)
    other = (1,1)
    counts = Counter(a | b for a,b in zip(first,other))
    v.demand(v.exp_entropy(counts.values()) == 4 < 9, "false common-law shortcut")
    v.demand(11**11 * 2**56 > 2**88, "cube vs lower layers")
    print("unequal-history shortcut and zero allowance rejected")

def entropy_input(rows, w):
    return [v.exp_entropy(Counter(x & s for x in rows).values()) for s in w]

def denominator():
    a = (7, 1)
    b = (15, 14, 11, 10, 9, 8, 7, 1, 0)
    q, l, _ = v.candidates(a)
    r, z, _ = v.candidates(b)
    u, d = v.maximum(l, r)
    x, y = v.maximum(z, q)
    target = Q(u*x, d*y)
    def score(rows, order, counts):
        s = [sum(order[:i]) for i in range(5)]
        h = entropy_input(rows, s)
        return prod((h[j+1]/h[j])**counts[bit.bit_length()-1] for j, bit in enumerate(order))
    v.demand(target == score(a, (1, 4, 2, 8), r)*score(b, (8, 2, 1, 4), q), "maximizers")
    # At mass 18 the two rows of a have nine tokens each.
    # Listing the first row of the transport table determines the second.
    def table(xs, m):
        c = Counter()
        for e, t in zip(xs, b):
            c[a[0] | t] += e
            c[a[1] | t] += 2*m-e
        return tuple(sorted(c.values()))
    def gen(n, left):
        if n == 0:
            if left == 0:
                yield ()
            return
        for t in range(max(0, left-2*(n-1)), min(2, left)+1):
            for tail in gen(n-1, left-t):
                yield (t,)+tail
    count = 0
    best = Q(0)
    for row in gen(9, 9):
        count += 1
        h = v.exp_entropy(table(row, 1))
        best = max(best, h)
    v.demand(best == v.exp_entropy([2, 3, 4, 4, 5]) < target, "bad 18 optimum")
    top = (4, 4, 0, 1, 1, 1, 4, 1, 2)
    v.demand(sum(top) == 18 and all(0 <= t <= 4 for t in top), "bad 36 margins")
    c = table(top, 2)
    v.demand(c == (5, 6, 7, 7, 11) and v.exp_entropy(c) >= target**2, "bad 36 witness")
    print("18-token tables", count, "all fail, 36-token histogram", *c)

def bias():
    rows = (0, 1, 2, 3, 6, 7, 9, 11, 13, 15)
    p = {x:10+(x in (6, 7, 15)) for x in rows}
    v.demand(all(x | y in p and p[x] <= p[x | y] for x in rows for y in rows), "support")
    q = [sum(p[x] for x in rows if not x & i) for i in v.bits]
    v.demand(q == [31, 40, 60, 62], "order")
    def projected(s):
        h = Counter()
        for x in rows:
            h[x & s] += p[x]
        return v.exp_entropy(h.values())
    v.demand(projected(7) / projected(3) > 2**86 > projected(15) / projected(11), "ordering example")
    print("nonuniform example passed with omission counts", *q)

def negative():
    a, b = (1, 0), (1, 0)
    code = bytes([3, 0, 3, 0])
    def test(vs):
        return v.read_table(BytesIO(vs), a, b)
    good = test(code+bytes([4, 0, 0, 4]))
    v.demand(v.compare(good, (4, 1), (4, 1)), "tight case")
    bad = [
        lambda: test(code[:-1]),
        lambda: test(bytes(8)),
        lambda: test(code+bytes(3)),
        lambda: test(code+bytes([3, 0, 0, 4])),
        lambda: test(code+bytes([3, 1, 0, 4])),
        lambda: v.compare(test(code+bytes([2, 2, 2, 2])), (4, 1), (4, 1)),
        lambda: v.compare(good, (5, 1), (4, 1)),
    ]
    for f in bad:
        try:
            f()
        except ValueError:
            continue
        raise AssertionError("corruption accepted")
    print("corruptions rejected", len(bad))

if __name__ == '__main__':
    coverage()
    different_pasts()
    bias()
    denominator()
    negative()
