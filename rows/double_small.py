"""Small tails in the double projection argument. Standard library only."""
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")


def layer(s, k):
    return tuple(x for x in range(1 << s) if x.bit_count() == k)


@lru_cache(None)
def allowed_pairs(s, pairs):
    """Two lists of edges that need not force i and j, respectively."""
    lists = [u for n in range(3) for u in combinations(pairs, n)]
    out = []
    for a, b in combinations(lists + [None], 2):
        if b is None:
            b = a
        if set(a).intersection(b):
            continue
        if len(a) + len(b) == 4:
            d = [sum(bool(x & y) for y in a + b) for x in layer(s, 1)]
            # Three triples through a point, or a family of triples
            # with minimum positive degree two, are forbidden.
            if max(d) > 2 or 1 not in d:
                continue
        out.append(tuple(sum(1 << t for t in range(1 << s)
                             if all(p in e or p & ~t for p in pairs))
                         for e in (a, b)))
    return out


def small(s):
    """Add rows in descending order. Try every union-closed K of interest."""
    top = (1 << s) - 1
    target = 11 if s == 4 else 16
    maximum, count = 0, 0

    def grow(rows, left):
        nonlocal maximum, count
        if len(rows) >= target:
            c = sum(2 * x.bit_count() - s for x in rows)
            if s == 4 or c <= 13:
                count += 1
                pairs = tuple(x for x in rows if x.bit_count() == 2)
                mask = sum(1 << x for x in rows)
                for a, b in allowed_pairs(s, pairs):
                    maximum = max(maximum, min((mask & a).bit_count(), (mask & b).bit_count()))
        # Every required larger union must already be present.
        while left and len(rows) + len(left) >= target:
            q, *left = left
            if all(q | x in rows for x in rows if x):
                grow(rows + [q], [x for x in left if (x | q) == q or (x | q) in rows])

    # By relabelling, fix the rows missing one coordinate.
    for j in range(s + 1):
        start = [0, top] + list(layer(s, s - 1)[:j])
        grow(start, [x for k in reversed(range(2, s - 1)) for x in layer(s, k)])
    assert count > 0 and maximum <= (2 if s == 4 else 4)
    print("Size", s, "internal families", count, "maximum smaller unforced count", maximum)


def six():
    """Use intersections of complements. First enumerate the points and pairs."""
    levels = [layer(6, k) for k in range(7)]
    down = [sum(1 << x for x in range(64) if x & ~y == 0) for y in range(64)]
    graphs = candidates = complete = 0

    def search(known, r, q):
        nonlocal graphs, candidates, complete
        # p counts the four-sets of the complement.
        lo, hi = max(0, q + 2*r - 5), min(8, (q + 2*r + 3)//2)
        need = 21 - r - q
        assert need > 0
        if hi < lo:
            return
        graphs += 1
        small_sets = {x for x in levels[3] if all(x & y in known for y in known)}
        large_sets = {x for x in levels[4] if all(x & y in known for y in known)}
        if len(small_sets) + min(len(large_sets), hi) < need:
            return
        # A three-element intersection may have to be included. Check
        # its presence at the leaf, including leaves we subsequently extend.
        points = sorted(small_sets) + sorted(large_sets)
        edges, large = [], 0
        for i, x in enumerate(points):
            if x in large_sets:
                large |= 1 << i
            edges.append(sum(1 << j for j, y in enumerate(points[:i])
                             if x & y in known or x & y in small_sets))

        def visit(pool, chosen, p):
            nonlocal candidates, complete
            if p > hi:
                return
            if len(chosen) >= need and p >= lo:
                candidates += 1
                sets = known.union(chosen)
                if all(x & y in sets for x, y in combinations(chosen, 2)):
                    complete += 1
                    # If K stops, each of the six downsets has at least 11 points.
                    for b in levels[1]:
                        seen = 0
                        for y in sets:
                            if not b & y:
                                seen |= down[y]
                        if 3 * seen.bit_count() < 32:
                            break
                    else:
                        raise AssertionError(("unexcluded six-coordinate family", sets))
            while pool:
                added = (pool & large).bit_count()
                if p + added < lo or len(chosen) + (pool & ~large).bit_count() + min(added, hi-p) < need:
                    return
                i = pool.bit_length() - 1
                pool ^= 1 << i
                visit(pool & edges[i], chosen + (points[i],), p + ((large >> i) & 1))

        visit((1 << len(points)) - 1, (), 0)

    for r in range(7):
        bottom = {0, *levels[1][:r]}
        for q in range(14 - 2*r):
            assert q <= comb(6, 2)
            for pairs in combinations(levels[2], q):
                if all(x & y in bottom for x, y in combinations(pairs, 2)):
                    search(bottom.union(pairs), r, q)
    print("Size 6 pair graphs", graphs, "candidate lists", candidates,
          "intersection-closed", complete, "stops", 0)


if __name__ == "__main__":
    small(4)
    small(5)
    six()
