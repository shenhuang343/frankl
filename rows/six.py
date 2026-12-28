"""Six final columns of a strict counterexample. Standard library only."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
SIX = range(64)


def load():
    rows = json.loads((HERE / 'six.json').read_text())
    for required, weights in rows:
        assert len(set(required)) == len(required) > 0
        assert all(type(x) is int and x in SIX for x in required)
        assert len(weights) == 6 and sum(weights) > 0
        assert all(type(w) is int and w >= 0 for w in weights)
    return rows


def verify_price(required, weights):
    """Include or exclude a negative row. Price the closures forced so far."""
    cost = [sum(w if x >> j & 1 else -w for j, w in enumerate(weights))
            for x in SIX]
    negative = sorted((x for x in SIX if cost[x] < 0), key=cost.__getitem__)
    generated = {0}
    for y in required:
        generated |= {x | y for x in generated}
    anchor = {x: {x | y for y in generated} for x in negative}

    def visit(family, excluded, j):
        total = sum(cost[x] for x in family)
        assert total >= 0
        left = [x for x in negative[j:] if x not in family]
        if total + sum(cost[x] for x in left) >= 0:
            return 1
        x = left[0]
        k = negative.index(x) + 1
        count = visit(family, excluded | {x}, k)
        new = anchor[x] | {x | y for y in family}
        if not excluded & new:
            count += visit(family | new, excluded, k)
        return count + 1

    return visit(set(), set(), 0)


@cache
def actions(r):
    return {p: tuple(sum(1 << j for j, i in enumerate(p) if x >> i & 1)
                     for x in range(1 << r)) for p in permutations(range(r))}


def representative(family, r):
    # Relabellings preserving an ordered list of column signatures.
    def signature(i):
        return tuple(sum(x >> i & 1 for x in family if x.bit_count() == k)
                     for k in range(3, r))
    groups = {}
    for i in range(r):
        groups.setdefault(signature(i), []).append(i)
    options = [permutations(groups[k]) for k in sorted(groups)]
    maps = actions(r)
    return min(tuple(sorted(g[x] for x in family))
               for ps in product(*options) for g in [maps[sum(ps, ())]])


@cache
def supersets(r, row):
    return frozenset(x for x in range(1 << r) if x & row == row)


def sections(r):
    """Nonempty first sections, including their high bit."""
    bit = 1 << (r-1)
    top = 2*bit-1

    def grow(low, rows, shadow):
        if all(x | y in rows for x, y in combinations(rows, 2)):
            yield tuple(sorted(rows)), len(shadow)
        for x in range(low, top):
            if x.bit_count() < 3:
                continue
            new = shadow | supersets(r, x)
            if 3*len(new) < bit:
                yield from grow(x+1, rows | {x}, new)

    yield from grow(bit, {top}, {top})


def local(family, r):
    counts = Counter(j for x in family if x.bit_count() == 3
                     for j in range(r) if x >> j & 1)
    if any(n > 2 for n in counts.values()):
        return False
    for v in range(1 << r):
        if v.bit_count() == 5:
            meet = v
            for x in family:
                if x and x | v == v:
                    meet &= x
            if meet == 0:
                return False
    return True


def shadow_size(family, r, j):
    return len(set().union(*(supersets(r, x) for x in family if x >> j & 1)))


def candidates():
    old = {(0,)}
    counts = []
    for r in range(3, 7):
        starts = list(sections(r))
        # Empty first section. The new column is absent.
        keep = {representative(h, r) for h in old}
        for h in old:
            for a, d in starts:
                if not all(x | y in a for x in h for y in a):
                    continue
                f = h + a
                if local(f, r) and all(shadow_size(f, r, i) >= d for i in range(r-1)):
                    keep.add(representative(f, r))
        counts.append((len(starts), len(keep)))
        old = keep
    assert counts == [(1, 2), (4, 5), (88, 31), (8572, 10607)]
    print("Sections and representatives", *counts)
    return old


def score(family):
    return sum(107 - 16*x.bit_count() for x in family)


def mask(family):
    return sum(1 << x for x in family)


def remaining(families, rules):
    difficult = {mask(h) for h in families if score(h) > 602}
    for pattern, _ in rules:
        images = {mask(g[x] for x in pattern) for g in actions(6).values()}
        difficult = {h for h in difficult if not any(h & a == a for a in images)}
    return difficult


def main():
    rules = load()
    counts = [verify_price(p, w) for p, w in rules]
    print("Patterns, price nodes and largest search", len(rules), sum(counts), max(counts))
    families = candidates()
    easy = [h for h in families if score(h) <= 602]
    assert len(families)-len(easy) == 3579
    assert not remaining(families, rules)
    print("High scores covered", len(families)-len(easy))
    assert max(map(len, easy)) == 15
    assert max(score(h) for h in easy if len(h) == 15) == 597
    print("Other candidates at most 15 rows and score at most 602, or 597 at size 15")
    try:
        verify_price([63], [1]*6)
    except AssertionError:
        pass
    else:
        raise AssertionError("negative control failed")
    worst = max(families, key=score)
    assert score(worst) == 774 and remaining({worst}, [])
    print("Rejected insufficient prices and omission of the pattern list")


if __name__ == '__main__':
    main()
