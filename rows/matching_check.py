"""Count full coverage by a separate two-face enumeration, on at most five points."""
from collections import Counter
from itertools import permutations, product


def joined(family):
    return all(x | y in family for x in family for y in family)


def stabilizer(family, cube):
    return frozenset(x for x in cube if all(x | y in family for y in family))


def checks(family, n):
    cube = range(1 << n)
    top = cube[-1]
    allowed = stabilizer(family, cube)
    whole = local = True
    data = []
    direct = other = 0
    for k in range(n):
        j = 1 << k
        # Only inclusion-minimal witnesses matter for membership in the shadow.
        sets = [a for a in allowed if a & j]
        minimal = [a for a in sets if all(b == a or b & a != b for b in sets)]
        shadow = {a for a in cube if any(a & b == b for b in minimal)}
        pending = [x for x in family if (x | j) not in family]
        other += len(pending)
        direct += sum(1 for x in family if not x & j) - len(pending)
        # The largest possible common base is best. If a smaller one
        # suffices, fixing more bits to 1 preserves the event probability.
        base = top ^ j
        for x in pending:
            base &= x
        good = sum(x & base == base for x in shadow)
        denom = 1 << (n - 1 - base.bit_count())
        whole &= 3 * len(shadow) >= 1 << (n - 1)
        local &= not pending or 3 * good >= denom
        data.append((len(shadow), len(pending), base, good, denom))
    return whole, local, direct, other, data


def split(n):
    """Permute the first n-1 coordinates to reduce only the upper face."""
    high = 1 << (n - 1)
    cube = range(high)
    closed = []
    for mask in range(1 << high):
        h = frozenset(y for y in cube if mask >> y & 1)
        if joined(h):
            closed.append(h)
    perms = [[sum(1 << p[k] for k in range(n - 1) if x >> k & 1) for x in cube]
             for p in permutations(range(n - 1))]
    seen = set()
    for u in closed:
        if high - 1 not in u or u in seen:
            continue
        orbit = {frozenset(p[x] for x in u) for p in perms}
        seen.update(orbit)
        k = stabilizer(u, cube)
        upper = frozenset(x | high for x in u)
        for lower in closed:
            if lower <= k:
                yield upper | lower, len(orbit)


def count(n):
    total = stopped = new = direct = other = 0
    sizes = Counter()
    for h, multiplicity in split(n):
        total += multiplicity
        global_ok, local_ok, a, b, _ = checks(h, n)
        if global_ok:
            assert local_ok
            stopped += multiplicity
            direct += multiplicity * a
            other += multiplicity * b
        elif local_ok:
            new += multiplicity
            sizes[len(h)] += multiplicity
    print(n, total, stopped, direct, other, new, sorted(sizes.items()))


def examples():
    # The seven-row example and all its maximal common bases.
    h = frozenset((1, 14, 15, 17, 23, 25, 31))
    assert joined(h) and stabilizer(h, range(32)) == h | {0}
    global_ok, local_ok, _, _, data = checks(h, 5)
    assert not global_ok and local_ok
    print("seven rows", data)
    # Give each hole a different base. Count its possible targets by (2).
    j = 64
    h = frozenset(range(64)) | frozenset(x | j for x in range(64) if x.bit_count() >= 5)
    assert joined(h)
    requests = [y for y in h if not y & j and y.bit_count() >= 3]
    targets = set()
    for y in requests:
        face = [x for x in range(128) if x & j and y & x == y]
        assert 3 * sum(x in h for x in face) >= len(face)
        for x, i in product(h, (1 << k for k in range(7))):
            if not (x & j and x & i and not y & i and y & x == y):
                continue
            if all(w & i for w in h if w & j and w & x == w):
                targets.add((x, i))
    print("changing bases", len(requests), len(targets))
    assert len(requests) > len(targets)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    examples()
    for dim in range(1, 6):
        count(dim)
