"""Check the exact internal-family criterion by direct constructions and weights.

AI research draft without independent human peer review.
Only the standard library is used. Bits encode columns and, one level up, rows.
"""
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Run without -O or -OO.")


def subset(x, y):
    return not x & ~y


def columns(n):
    return [1 << j for j in range(n)]


def closed(rows):
    return all(x | y in rows for x, y in combinations(rows, 2))


def marks(n, rows):
    return tuple(2*sum(bool(i & x) for x in rows)-len(rows) for i in columns(n))


def code(rows):
    return sum(1 << x for x in rows)


def family(n, g):
    return frozenset(x for x in range(1 << n) if g >> x & 1)


def dot(mask, b):
    return sum(t for j, t in enumerate(b) if mask >> j & 1)


@lru_cache(None)
def inventory(n):
    """All union-closed families B and all possible nonempty 0/1 weight supports.

    For a fixed support store the stabilizers of all B with negative score.
    The stabilizer of B consists of the rows y for which B union y stays in B.
    """
    cube = range(1 << n)
    data = {}
    for g in range(1 << (1 << n)):
        rows = family(n, g)
        if closed(rows):
            stab = code(y for y in cube if all(x | y in rows for x in rows))
            data[g] = (stab, marks(n, rows))
    bad = {}
    for support in sorted(range(1, 1 << n), key=int.bit_count):
        bad[support] = {s for s, b in data.values() if dot(support, b) < 0}
    return data, bad


def weight(n, g, strict):
    """A weight is used only when all stable families have nonnegative score."""
    data, bad = inventory(n)
    for support, blocks in bad.items():
        if strict and dot(support, data[g][1]) <= 0:
            continue
        if not any(subset(g, s) for s in blocks):
            return support
    return None


def realize(n, rows, layers):
    """Materialize an extension. Distinct tags have equal size.

    Outside traces larger than a tag receive the full marked cube.
    Check the union of every pair of distinct rows in the resulting family.
    """
    result = set(rows)
    if layers:
        s = 1
        while comb(s, (s+1)//2) < len(layers):
            s += 1
        r = (s+1)//2
        tags = (z for z in range(1 << s) if z.bit_count() == r)
        for block in layers:
            prefix = next(tags) << n
            result.update(prefix | x for x in block)
        for z in range(1 << s):
            if z.bit_count() > r:
                result.update((z << n) | x for x in range(1 << n))
    assert closed(result)
    assert {x for x in result if x < 1 << n} == rows
    return result


def witness(n, rows, covered):
    """Search for a short list of layers, then check the actual extension.

    The iteration cutoff affects only this small search. Failure to find a
    witness aborts the check and never counts as evidence of completeness.
    """
    layers = []
    b = list(marks(n, rows))
    if not rows and n:
        layers.append({0})
        b = [-1]*n
    for _ in range(32):
        j = next((j for j in range(n) if not covered >> j & 1 and b[j] >= 0), None)
        if j is None:
            break
        bit = 1 << j
        block = {x for x in range(1 << n) if not bit & x or
                 any(bit & y and subset(y, x) for y in rows)}
        layers.append(block)
        b = [x+y for x, y in zip(b, marks(n, block))]
    expanded = realize(n, rows, layers)
    assert tuple(b) == marks(n, expanded)
    assert all(t == 0 if covered >> j & 1 else t < 0 for j, t in enumerate(b)), (n, rows, b)
    return len(layers)


@lru_cache(None)
def complete(n, rows):
    # A positive answer has a stable-test proof. A negative one has an
    # actual extension with every column strictly below half.
    if weight(n, code(rows), False) is not None:
        return True
    witness(n, rows, 0)
    return False


def criterion(n, rows):
    small = [y for y in rows if y.bit_count() <= 2]
    used = 0
    for y in small:
        used |= y
    if any(x & ~y not in rows for x in rows for y in small):
        return False, used
    remaining = [i for i in columns(n) if not i & used]
    rest = frozenset(sum(1 << j for j, i in enumerate(remaining) if i & x)
                     for x in rows if not x & used)
    return not complete(len(remaining), rest), used


def exercise(n):
    data, _ = inventory(n)
    strict = yes = longest = 0
    for g in data:
        rows = family(n, g)
        allowed, covered = criterion(n, rows)
        if weight(n, g, True) is not None:
            strict += 1
            assert not allowed
        else:
            longest = max(longest, witness(n, rows, covered))
            assert allowed
            yes += 1
    print(n, len(data), strict, yes, longest)
    return len(data), strict, yes


def asymmetric_pair():
    # Columns 1 and 2 have different internal counts, 3 and 2.
    rows = {0, 3, 28, 29, 31}
    assert closed(rows) and marks(5, rows) == (1, -1, 1, 1, 1)
    assert criterion(5, frozenset(rows)) == (True, 3)
    layers = [set(range(32)) - {1}]
    for i in (4, 8, 16):
        layers.append({x for x in range(32) if not x & i or x & 28 == 28})
    result = realize(5, rows, layers)
    counts = [sum(bool(i & x) for x in result) for i in columns(5)]
    assert marks(5, result) == (0, 0, -2, -2, -2)
    print("Five columns with unequal internal pair counts")
    print(len(result), "rows, counts", *counts)


if __name__ == '__main__':
    print("n families force-strict allow-pattern maximum-layers-used")
    totals = list(zip(*(exercise(n) for n in range(1, 5))))
    print("Total", *(sum(x) for x in totals))
    asymmetric_pair()
