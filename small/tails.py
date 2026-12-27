"""Check the last sections and the nine-point sum, without numerical solvers."""
from itertools import combinations_with_replacement


def ideals(d):
    """Generate intersection-closed families containing the empty set.

    Prune only when the shadow exceeds the strict cap. Test closure on
    each candidate. Every proper subset of a new set has a lower index.
    """
    limit = ((1 << d)-1)//3
    masks = {x: sum(1 << y for y in range(1 << d) if x & y == y)
             for x in range(1 << d) if 1 << x.bit_count() <= limit}

    def visit(rows, shadow, last):
        yield rows
        for x, add in masks.items():
            if x <= last or (shadow | add).bit_count() > limit:
                continue
            if all((x & y) in rows for y in rows):
                yield from visit(rows | {x}, shadow | add, x)
    yield from visit({0}, 1, 0)


def tails():
    caps = {2: 3, 3: 4, 4: 5, 5: 2}
    for d in caps:
        count = 0
        best = 0
        for rows in ideals(d):
            score = sum(7-2*d+2*x.bit_count() for x in rows)
            best = max(best, score)
            count += 1
            if d == 4:
                for mask in range(1, 1 << d):
                    if all((x & mask) in (0, mask) for x in rows):
                        if score > 6 - mask.bit_count():
                            raise ArithmeticError((rows, mask))
        if best != caps[d]:
            raise ArithmeticError((d, best))
        print(d, 'tail bits,', count, 'families, maximum', best)
    return caps


def seven_bits():
    # The earlier S(1/2) test gives sign <= -rows/2, so only
    # row counts through eight can require additional restrictions.
    limits = {1: -5, 2: -4, 3: -3, 4: -3, 5: -3}
    for t in range(2, 9):
        for sizes in combinations_with_replacement(range(1, 6), t-1):
            if sizes.count(5) >= 2:
                continue
            # Two four-sets must have a proper nonempty intersection.
            if sizes.count(4) >= 2 and min(sizes) >= 4:
                continue
            # Three four-sets cannot all meet only at a common singleton.
            if sizes.count(4) >= 3 and sizes.count(1) == 1 and min(sizes[1:]) >= 4:
                continue
            raw = 2*sum(sizes)-7*t
            if 2*raw+t > 0:
                continue
            if raw > limits[min(sizes)]:
                raise ArithmeticError(sizes)
    print('Seven-bit sign caps by smallest nonempty row', limits)
    return limits


def main():
    caps = tails()
    limits = seven_bits()
    for m, sign in limits.items():
        for atom in combinations_with_replacement(range(3, 10), m):
            if len(set(atom)) != m:
                continue
            value = 1 + sign + 9
            for s in range(4, 8):
                if s in atom[1:] or min(atom) < s < max(atom):
                    # In the second case an empty tail would split the atom.
                    continue
                cap = caps[9-s]
                if s == 5 and min(atom) > 5:
                    cap = min(cap, 6-m) if m >= 2 else cap
                value += cap
            if value > 19:
                raise ArithmeticError((m, atom, value))
    if 1+sum(caps.values()) != 15:
        raise ArithmeticError('level without the top')
    print('PASS, nine-point cap 19 at levels containing the top and 15 otherwise')


if __name__ == '__main__':
    main()
