"""Independent finite checks for the two triples 123, 124.

Run python3 -IBS fc/check_overlap.py for the checks. Add --rows 10,
--rows 11 or --rows 12 to print an optimum family in one-based notation.
The proofs for all sizes are in Lean. No table here is an input to Lean.
"""
import argparse
from collections import Counter
from functools import reduce
from itertools import combinations
from operator import or_

P = frozenset([0, 7, 11, 15])
M = P | {4, 8, 12}
L = P | set(range(8))
R = P | {x for x in range(16) if not x & 4}
F = frozenset(range(16))


def closed(rows):
    return all(x | y in rows for x, y in combinations(rows, 2))


def degree(rows, i):
    return sum(x >> i & 1 for x in rows)


def ground(rows):
    return reduce(or_, rows, 0)


def biases(rows):
    return tuple(2 * degree(rows, i) - len(rows) for i in range(4))


def local(rows):
    """Compute signs by counting incidences, then test the structural lemmas."""
    a, b, c, d = biases(rows)
    u, v, w = (a+b)//2, (a+b+c+d)//2, (c-d)//2
    assert 2*u == a+b and 2*v == a+b+c+d and 2*w == c-d
    score = len(rows) + 7*u + 24*v
    assert score == (31*sum(degree(rows, i) for i in (0, 1))
                     + 24*sum(degree(rows, i) for i in (2, 3)) - 54*len(rows))
    if u < 0:
        assert u == -1 and M <= rows and v >= 0 and 3 not in rows
    if v < 0:
        assert rows in (L, R)
    assert (score == 0) == (not rows or rows in (M, L, R))
    s = v + (rows in (L, R))
    h = u + (u < 0) - 2*(rows in (L, R))
    assert min(s, h) >= 0 and score >= 24*s + 8*h
    if s == 0:
        assert abs(w - 3*((rows == L) - (rows == R))) <= 3*h
    return (u < 0, v < 0, score == 0)


def combine(groups, full):
    """Omissions use the low bits. Four marked bits are reserved on expansion."""
    tags = {0: P}
    for masks, section in groups:
        for missing in masks:
            assert 0 <= missing < full and (missing | full) == full
            label = full ^ missing
            assert label not in tags
            tags[label] = section
    assert tags[full] == F
    return tags


def checked(tags, k, n, labels, clean=True):
    rows = {(t << 4) | x for t, b in tags.items() for x in b}
    assert ground(rows).bit_count() == labels + 4
    assert len(rows) == n == sum(map(len, tags.values()))
    assert closed(rows) and P == rows & F
    assert (biases(rows) == (-k,)*4)
    if clean:
        assert {x for x in rows if x.bit_count() == 3} == {7, 11}
    return rows


def optimum(k):
    g = [([x for x in range(1, k+2)], L), ([x for x in range(1, k+2)], R),
         ([x for x in range(1, 5*k+7)], M)]
    groups, bits = [], 0
    for masks, section in g:
        groups.append(([x << bits for x in masks], section))
        bits += len(masks).bit_length()
    assert bits == 2*(k+1).bit_length() + (5*k+6).bit_length()
    return combine(groups + [([0], F)], (1 << bits)-1), bits


def sizes():
    for k in range(12):
        tags, bits = optimum(k)
        rows = checked(tags, k, 82+55*k, bits, k > 0)
        if k:
            missing = rows - {0}
            assert closed(missing) and len(missing) == 136+55*(k-1)
            assert biases(missing) == (1-k,)*4
        if k < 2:
            assert max(degree(rows, j) for j in range(4, 4+bits)) == (68, 123)[k]
    print("Optimal sizes for k = 0..11 and empty-row deletions for k = 1..11 verified")


def frontier(announce=True):
    # Ten points, six external bits. Three wing pairs use the last bit.
    pairs = [a | b for a, b in combinations([1, 2, 4, 8, 16], 2)]
    first = combine([([8, 16] + [x for x in pairs if x != 3], M),
                     ([33, 34], L), ([36, 3], R), ([0, 32, 1, 2, 4], F)], 63)
    # Eleven points, seven external bits.
    second = combine([([x for x in range(1, 16) if x.bit_count() <= 2] + [7], M),
                      ([16, 80], L), ([32, 96], R), ([0, 64], F)], 127)
    result = {}
    for labels, n, tags in [(6, 201, first), (7, 153, second), (8, 137, optimum(1)[0])]:
        rows = checked(tags, 1, n, labels)
        result[labels+4] = rows
        if announce:
            print(f"{labels+4} points  {n} rows  exactly 123,124  marked counts {(n-1)//2} each")
    # Blok, MathOverflow 490227. Use the stated swap of the two tips in T4.
    blok = combine([([64+x for x in range(0, 64, 4) if x.bit_count() <= 2], M),
                    ([1, 5], L), ([2, 6], R), ([0, 4], F)], 127)
    assert checked(blok, 1, 153, 7) != result[11]
    extra = combine([(list(range(1, 8)) + list(range(33, 37)), M),
                     ([8, 40], L), ([16, 48], R), ([0, 32], F)], 63)
    rows = checked(extra, 1, 153, 6, False)
    assert sum(x.bit_count() == 3 for x in rows) == 4
    if announce:
        print("Blok example verified separately, also 153 rows on ten points with four triples")
    return result


def lift(rows, expand):
    """Encode an arbitrary closed input as a sharp example and recover the peak."""
    n = len(rows)
    k = n-2
    q = max(degree(rows, i) for i in range(4))
    if n == 2:
        aux = M
    else:
        product = {x | (b << 4) for x in rows for b in (0, 1, 2, 3, 15)}
        aux = product - set(sorted(product, key=lambda x: (x.bit_count(), x))[:3])
    assert len(aux) == 5*n-3 and closed(aux)
    assert all(7*(len(aux) - degree(aux, i)) >= 10*(n-q) for i in range(8))
    groups = []
    full = 0
    for shift, source, section in [(0, rows, L), (4, rows, R), (8, aux, M)]:
        top = ground(source)
        assert top in source
        full |= (top << shift)
        groups.append(([(top ^ x) << shift for x in source if x != top], section))
    tags = combine(groups + [([0], F)], full)
    for shift, source, section in [(0, rows, L), (4, rows, R), (8, aux, M)]:
        anchor = ground(source)
        recovered = {anchor} | {(tag >> shift) & anchor
                                for tag, part in tags.items() if part == section}
        assert recovered == source
    peak = max(sum(len(b) for x, b in tags.items() if x >> i & 1) for i in range(16))
    assert peak == 58 + 45*k + 10*q
    if expand:
        test = checked(tags, k, 82+55*k, full.bit_count(), k > 0)
        assert max(degree(test, i+4) for i in range(16)) == peak


def exhaustive():
    signs = Counter()
    tested = Counter()
    for bits in range(1 << 16):
        rows = frozenset(i for i in range(16) if bits >> i & 1)
        if not closed(rows):
            continue
        if all((x | y) in rows for x in rows for y in P):
            signs[local(rows)] += 1
        if len(rows) >= 2:
            lift(rows, tested[len(rows)] == 0)
            tested[len(rows)] += 1
    assert sum(signs.values()) == 2217
    assert sum(c for (_, _, zero), c in signs.items() if zero) == 4
    assert set(tested) == set(range(2, 17))
    print(f"Local sections  {sum(signs.values())} stable, four zero scores including the empty family")
    print(f"Outer reduction  {sum(tested.values())} closed inputs, {len(tested)} expanded lifts")


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, choices=[10, 11, 12])
    args = parser.parse_args()
    examples = frontier(args.rows is None)
    if args.rows:
        for x in sorted(examples[args.rows], key=lambda x: (x.bit_count(), x)):
            print("{" + ",".join(str(i+1) for i in range(args.rows) if x >> i & 1) + "}")
        return
    sizes()
    exhaustive()


if __name__ == "__main__":
    main()
