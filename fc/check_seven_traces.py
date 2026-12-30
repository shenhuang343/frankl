"""Construct the seven possible traces at 7/32 on seven marks.

No LP is used. The new columns are split into disjoint groups. Each block
is the set of possible internal rows at one type of outside label.
"""
from itertools import permutations

if not __debug__:
    raise RuntimeError("Run without -O")


def closed(a):
    assert all(x | y in a for x in a for y in a)


def balances(a, n):
    return [sum(2*((x >> i) & 1)-1 for x in a) for i in range(n)]


def layer(n, a, i):
    return {x for x in range(1 << n) if not (x >> i & 1)
            or any((y >> i & 1) and x & y == y for y in a)}


def add_free(a, n):
    return {x | (y << n) for x in a for y in range(1 << (7-n))}


def tag_rows(v, a, blocks, copies):
    """Expand the exterior masks and all their marked rows."""
    labels = sum(t.bit_length() for t in copies)
    full = (1 << labels)-1
    assert all(t >= 0 for t in copies) and max(t.bit_length() for t in copies) < labels
    rows = set(a)
    rows.update((full << v) | x for x in range(1 << v))
    start = 0
    for b, t in zip(blocks, copies, strict=True):
        assert a <= b
        closed(b)
        # Within one group the missing labels intersect. A nonempty
        # intersection is still in the range from 1 to t.
        for missing in range(1, t+1):
            outside = full ^ (missing << start)
            rows.update((outside << v) | x for x in b)
        start += t.bit_length()
    assert len(rows) == len(a)+(1 << v)+sum(t*len(b) for t, b in zip(copies, blocks))
    assert {x for x in rows if x < 1 << v} == a
    return rows, labels


def canonical(a):
    return min(tuple(sorted(sum(1 << order[j] for j in range(7) if x >> j & 1)
                            for x in a)) for order in permutations(range(7)))


def check(n, first, copies):
    end = (1 << n)
    tail = {4: 14, 5: 27, 6: 52, 7: 102}[n]
    a = {0, first, *range(tail, end)}
    closed(a)
    blocks = [layer(n, a, i) for i in range(n)]
    extension, labels = tag_rows(n, a, blocks, copies)
    assert max(balances(extension, n)) < 0
    if n == 4:
        # First take the product with a new pair, then delete its singletons.
        extension = {((x >> 4) << 6) | (x & 15) | (p << 4)
                     for x in extension for p in range(4)} - {16, 32}
        a = {x | (p << 4) for x in a for p in range(4)} - {16, 32}
        assert balances(extension, 6)[4:] == [0, 0]
        assert max(balances(extension, 6)[:4]) < 0
        n = 6
        closed(extension)
    trace = add_free(a, n)
    rows = {((x >> n) << 7) | y for x in extension
            for y in add_free({x & ((1 << n)-1)}, n)}
    assert len(rows) == len(extension) << (7-n)
    assert len(trace) == 28 and {x for x in rows if x < 128} == trace
    closed(trace)
    b = balances(rows, 7)
    assert max(b) <= 0 and max(rows) < 1 << (7+labels)
    print(n, first, labels, len(rows), *b)
    return canonical(trace)


def main():
    print("residual first labels rows and seven signed biases")
    examples = [(4, 13, [3, 3, 8, 8]),
                (5, 19, [32, 32, 33, 38, 72]),
                (5, 23, [8, 8, 16, 16, 23]),
                (5, 26, [0, 3, 3, 8, 8]),
                (6, 47, [18, 18, 96, 96, 206, 235]),
                (6, 51, [3, 3, 9, 9, 34, 34]),
                (7, 101, [31, 31, 91, 155, 155, 722, 722])]
    assert len({check(*example) for example in examples}) == 7
    print("Seven distinct classes with actual extensions")


if __name__ == "__main__":
    main()
