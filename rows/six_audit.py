"""A second six-point check using intersections and all ordered labels."""
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")

POINTS = (1, 2, 4, 8, 16, 32)


def groups(pattern, weight):
    # Work on the complements of the actual rows. Force all intersections.
    tests = tuple(63-x for x in pattern)
    values = [sum(weight)-2*sum(w for i, w in zip(POINTS, weight) if x & i)
              for x in range(64)]
    bad = sorted((x for x in range(64) if values[x] < 0),
                 key=lambda x: (-x.bit_count(), x))
    seen = 0

    def search(must, start):
        nonlocal seen
        seen += 1
        assert sum(values[x] for x in must) >= 0
        # An intersection involving the next choice has at most its size.
        # In particular it cannot add an earlier, distinct negative row.
        debt = sum(values[x] for x in must if values[x] > 0)
        debt += sum(values[x] for x in bad[:start] if x in must)
        debt += sum(values[x] for x in bad[start:])
        if debt >= 0:
            return
        for k in range(start, len(bad)):
            y = bad[k]
            if y in must:
                continue
            forced = must.copy()
            queue = [y]
            while queue:
                x = queue.pop()
                if x not in forced:
                    queue.extend(x & a for a in tests if x & a not in forced)
                    queue.extend(x & a for a in forced if x & a not in forced)
                    forced.add(x)
            search(forced, k+1)
            debt -= values[y]
            if debt >= 0:
                break

    search(set(), 0)
    return seen


@cache
def ideals(n):
    # All downsets, including the empty one.
    if not n:
        return [frozenset(), frozenset({0})]
    smaller = ideals(n-1)
    bit = 1 << (n-1)
    return [a | frozenset(x+bit for x in b) for a in smaller for b in smaller if b <= a]


def starts(n):
    for down in ideals(n-1):
        if not down or 3*len(down) >= 1 << (n-1):
            continue
        forced = {0} | {x for x in down if all(x == y or x & y != x for y in down)}
        rest = sorted(down - forced)
        for i in range(len(rest)+1):
            for free in combinations(rest, i):
                block = forced.union(free)
                if all(x & y in block for x, y in combinations(block, 2)):
                    yield block, len(down)


@cache
def below(x):
    return sum(1 << y for y in range(x+1) if x & y == y)


def good(f, n, shadow):
    # The old labels have single-bit masks below 2^(n-1).
    top = (1 << n)-1
    triples = [x for x in f if x.bit_count() == n-3]
    if any(sum(not (x & b) for x in triples) >= 3 for b in POINTS[:n]):
        return False
    for sub in combinations(POINTS[:n], 5):
        outside = top - sum(sub)
        missing = outside
        for x in f:
            if x != top and x & outside == outside:
                missing |= x
        if missing == top:
            return False
    for b in POINTS[:n-1]:
        ideal = 0
        for x in f:
            if not x & b:
                ideal |= below(x)
        if ideal.bit_count() < shadow:
            return False
    return True


def grow(old, n):
    bit = 1 << (n-1)
    blocks = list(starts(n))
    for h in old:
        a = {bit+x for x in h}
        yield a
        for b, d in blocks:
            if all(x & y in b for x in h for y in b):
                f = a | b
                if good(f, n, d):
                    yield f


def missing_tests(pairs):
    # All relabelled tests are indexed by an integer. For a column
    # of the table, mark tests requiring that member.
    tests = set()
    for perm in permutations(POINTS):
        def rename(x):
            return sum(b for b, i in zip(perm, POINTS) if x & i)
        for rows, _ in pairs:
            tests.add(tuple(sorted(63-rename(x) for x in rows)))
    tags = [0]*64
    for i, rows in enumerate(sorted(tests)):
        for x in rows:
            tags[x] |= 1 << i
    all_tests = (1 << len(tests))-1
    # Every accepted pattern only uses columns with a nonzero tag.
    cells = sorted(x for x in range(64) if tags[x])
    chunks = []
    for j in range(0, len(cells), 7):
        block = cells[j:j+7]
        fits = []
        for k in range(1 << len(block)):
            left = all_tests
            for i, y in enumerate(block):
                if not k >> i & 1:
                    left &= ~tags[y]
            fits.append(left)
        chunks.append((block, fits))

    def uncovered(f):
        possible = all_tests
        for block, fits in chunks:
            code = sum(1 << j for j, y in enumerate(block) if y in f)
            possible &= fits[code]
            if not possible:
                return True
        return False

    print("Relabelled patterns", len(tests))
    return uncovered


def main():
    pairs = json.loads((Path(__file__).parent / 'six.json').read_text())
    for p, w in pairs:
        assert len(w) == 6 and all(type(x) is int and x >= 0 for x in w) and any(w)
        assert all(type(x) is int and 0 <= x < 64 for x in p)
    print("Intersection searches", sum(groups(*t) for t in pairs), flush=True)
    assert list(map(len, map(ideals, range(6)))) == [2, 3, 6, 20, 168, 7581]
    assert [len(list(starts(i))) for i in range(3, 7)] == [1, 4, 88, 8572]
    free = missing_tests(pairs)
    old = [{3}]
    for n in range(3, 6):
        old = list(grow(old, n))
        print("Labelled families", n, len(old), flush=True)
    count = high = 0
    peak = {}
    for f in grow(old, 6):
        count += 1
        a = sum(11 + 16*x.bit_count() for x in f)
        if a >= 603:
            assert not free(f)
            high += 1
        else:
            peak[len(f)] = max(peak.get(len(f), 0), a)
    print("Labelled families", 6, count)
    assert (count, high) == (129002, 42957)
    print("High scores covered", high)
    print("Remaining maxima by size", *sorted(peak.items()))
    assert max(peak) == 15 and peak[15] == 597 and max(peak.values()) == 602


if __name__ == '__main__':
    main()
