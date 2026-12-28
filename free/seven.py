"""Seven columns. Enumerate covers by augmentation and check integer charges.

Run with python3 -IBS free/seven.py. No solver or third-party library.
"""
from collections import defaultdict
from functools import cache
from itertools import permutations, product
from pathlib import Path
import lzma

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

TOP = 127
BITS = tuple(1 << j for j in range(7))
RANK = tuple(tuple(x for x in range(128) if x.bit_count() == r) for r in range(8))
FIVE = RANK[5]
LOW = sum(RANK[:4], ())
HIGH = RANK[4] + FIVE
SMALL = RANK[3] + RANK[4]
SUB = {y: tuple(x for x in range(128) if x | y == y) for y in range(128)}
COV = {x: sum(1 << i for i, y in enumerate(FIVE) if x in SUB[y]) for x in SMALL}
FILE = Path(__file__).resolve().parent / "weights" / "seven.txt.xz"


def records():
    with lzma.open(FILE, "rt", encoding="ascii") as stream:
        for line in stream:
            a = list(map(int, line.split()))
            n = a[0]
            assert 1 <= n <= 21
            m = a[8+n]
            assert m >= 0 and len(a) == 9+n+3*m
            it = iter(a[9+n:])
            yield tuple(a[1:1+n]), a[1+n:8+n], list(zip(it, it, it))


def prices(w):
    assert len(w) == 7 and min(w) >= 0 and sum(w) > 0
    c = [sum(t if x & b else -t for b, t in zip(BITS, w)) for x in range(128)]
    assert max(c[x] for x in LOW) <= 0 <= min(c[x] for x in HIGH)
    assert sum(c) == 0
    return c


def one_point(c, i):
    """The intersection of the fibre equals {i}. Values are scaled by 30."""
    forced = [x for x in RANK[6]+RANK[7] if x & i]
    loss = [x for x in LOW if x & i]
    total = 30 * sum(c[x] for x in forced+loss)
    for y in FIVE:
        if not y & i:
            continue
        choices = [30*c[y]]
        for j in BITS:
            if y & j and j != i:
                payment = -3*c[i | j]
                for k in BITS:
                    if y & k and k not in (i, j):
                        payment -= 5*c[i | j | k]
                choices.append(payment)
        total += min(choices)
    return total


def check_row(rows, w, entries):
    c = prices(w)
    # Intersection empty. A missing Y forces a group of missing small rows.
    budget = [-v for v in c]
    shares = defaultdict(list)
    for y, x, a in entries:
        assert y in HIGH and x in LOW and x | y == y and a > 0
        budget[x] -= a
        assert budget[x] >= 0
        shares[y].append((x, a))
    for y in HIGH:
        uncovered = y
        for u in rows:
            if u | y == y:
                uncovered &= ~u
        if uncovered == 0:
            assert sum(a for x, a in shares[y]) >= c[y]
        for bit in BITS:
            if uncovered & bit:
                assert sum(a for x, a in shares[y] if x & bit) >= c[y]

    # Arbitrary nonempty intersection. Only the singleton case needs transfers.
    for i in BITS:
        assert one_point(c, i) >= 0
    for z in RANK[2]:
        assert sum(c[x] for x in LOW+RANK[6]+RANK[7] if x & z == z) >= 0
    assert min(c[x] for x in RANK[3]) + c[TOP] >= 0


@cache
def action(order):
    return tuple(sum(1 << j for j, bit in enumerate(order) if x & bit) for x in range(128))


def canonical(rows):
    # Label vertices by their two degrees, trying every tie resolution.
    # Degree comparison just selects an order for the classes.
    groups = defaultdict(list)
    for bit in BITS:
        d = sum((32 if x.bit_count() == 3 else 1) for x in rows if x & bit)
        groups[d].append(bit)
    choices = [permutations(groups[d]) for d in sorted(groups)]
    return min(tuple(sorted(g[x] for x in rows))
               for blocks in product(*choices) for g in (action(sum(blocks, ())),))


def augment(rows):
    """All one-row extensions, modulo relabelling after each step."""
    once = twice = 0
    for x in rows:
        twice |= once & COV[x]
        once |= COV[x]
    triples = tuple(x for x in rows if x.bit_count() == 3)
    full = sum(i for i in BITS if sum(bool(x & i) for x in triples) >= 2)
    meets = [y for y in FIVE]
    for x in rows:
        for k, y in enumerate(FIVE):
            if x | y == y:
                meets[k] &= x
    for a in SMALL:
        if not COV[a] & ~once:
            continue
        if a.bit_count() == 3 and a & full:
            continue
        new_twice = twice | (once & COV[a])
        if not all(COV[x] & ~new_twice for x in rows):
            continue
        if not all(a & meet for y, meet in zip(FIVE, meets) if a | y == y):
            continue
        yield canonical(rows + (a,))


def verify():
    expected = defaultdict(set)
    terms = 0
    same = 0
    example = None
    for rows, w, entries in records():
        assert len(set(rows)) == len(rows) and all(x in SMALL+FIVE for x in rows)
        part = tuple(x for x in rows if x.bit_count() < 5)
        rest = {y for y in FIVE if not any(x | y == y for x in part)}
        assert rest == set(rows)-set(part)
        code = canonical(part)
        assert code not in expected[len(part)]
        expected[len(part)].add(code)
        check_row(rows, w, entries)
        terms += len(entries)
        same += int(len(set(w)) == 1)
        if example is None:
            example = rows, w, entries

    level = {()}
    k = 0
    counts = []
    while level:
        assert level == expected.pop(k)
        counts.append(len(level))
        level = {child for rows in level for child in augment(rows)}
        k += 1
    assert not expected and sum(counts) == 18922
    print("Covers by number of triples and quadruples", *counts)
    print("Total covers, equal weight certificates, positive shares", sum(counts), same, terms)
    rows, w, entries = example
    for bad in ((rows, w, []), (rows, [0]*7, entries), (rows, w, entries+[(15, 1, 10**12)])):
        try:
            check_row(*bad)
        except AssertionError:
            continue
        raise AssertionError("Bad certificate passed")
    print("Missing charges, zero weights and overspending rejected")
    print("All seven-column checks passed")


if __name__ == "__main__":
    verify()
