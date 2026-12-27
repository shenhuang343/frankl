"""Small local exclusions for a strict counterexample. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb

if not __debug__:
    raise SystemExit("Assertions must be enabled")

# Sets on five points are five-bit masks. In each entry the first tuple
# contains required members. The second tuple gives the five point weights.
COVERS = (
    ((30, 29, 27, 23, 15), (1, 1, 1, 1, 1)),
    ((30, 29, 27, 7), (2, 2, 2, 1, 1)),
    ((30, 29, 19, 11), (2, 2, 1, 1, 2)),
    ((30, 25, 21, 13), (1, 0, 1, 1, 1)),
    ((30, 25, 7), (4, 3, 3, 3, 3)),
    ((28, 26, 22, 14), (0, 1, 1, 1, 1)),
    ((28, 26, 7), (1, 2, 2, 2, 2)),
)
TRIPLES = (
    ((7, 11, 13), (1, 1, 1, 1, 0)),
    ((7, 11, 19), (3, 3, 2, 2, 2)),
    ((7, 11, 21), (4, 3, 3, 2, 2)),
    ((7, 11, 28), (2, 2, 2, 2, 1)),
)


def images(table):
    for members, _ in table:
        for perm in permutations((1, 2, 4, 8, 16)):
            yield tuple(sorted(sum(b for i, b in enumerate(perm) if s >> i & 1)
                               for s in members))


def no_common(members):
    mask = 31
    for s in members:
        mask &= s
    return mask == 0


def verify_tables():
    choices = [s for s in range(32) if s.bit_count() in (3, 4)]
    all_covers = {t for k in range(1, 6) for t in combinations(choices, k)
                  if no_common(t) and all(not no_common(t[:i] + t[i+1:]) for i in range(k))}
    all_triples = set(combinations([s for s in choices if s.bit_count() == 3], 3))
    assert set(images(COVERS)) == all_covers
    assert set(images(TRIPLES)) == all_triples
    return len(all_covers), len(all_triples)


def check_fibres(required, weights):
    """Close only the negative rows. Positive rows can be discarded for the test."""
    assert len(weights) == 5 and min(weights) >= 0 and sum(weights) > 0
    value = [sum(w if s >> i & 1 else -w for i, w in enumerate(weights))
             for s in range(32)]
    bad = [s for s, w in enumerate(value) if w < 0]
    orbit = {s: {s} for s in bad}
    for row in required:
        for group in orbit.values():
            group.update(x | row for x in tuple(group))

    def extend(fibre, start):
        count = 1
        assert sum(value[s] for s in fibre) >= 0
        for j in range(start, len(bad)):
            s = bad[j]
            if s not in fibre:
                # The old family is already stable under all required joins.
                bigger = fibre | orbit[s] | {s | x for x in fibre}
                count += extend(bigger, j+1)
        return count
    return extend(set(), 0)


def verify_eight():
    # For each i < 4, x_i <= (1-i/5) x_6 + (i/5) x_5.
    a, b = [sum((4-i)*comb(8, i)*F(j(i), 5) for i in range(4))
            for j in (lambda i: 5-i, lambda i: i)]
    c = sum((i-4)*comb(8, i) for i in range(6, 9))
    assert c-a == b-comb(8, 5) == F(24, 5)


def check():
    print("Five points, labelled minimal lists and triple lists", *verify_tables())
    print("Closures of negative rows", *(check_fibres(*args) for args in COVERS + TRIPLES))
    verify_eight()
    print("Eight points, surplus coefficient 24/5")


if __name__ == "__main__":
    check()
