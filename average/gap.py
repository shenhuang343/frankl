"""Exact checks of the asymmetric cube and logarithmic estimates."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit("Enable assertions.")


def cube(s):
    return frozenset(x for x in range(s + 1) if x & s == x)


def downsets(n):
    if not n:
        yield frozenset()
        yield frozenset([0])
        return
    smaller = list(downsets(n - 1))
    bit = 1 << (n - 1)
    for a, b in product(smaller, repeat=2):
        if b <= a:
            yield a | {x | bit for x in b}


def ideals(n):
    cubes = [cube(s) for s in range(2**n)]
    count = tight = 0
    seen = set()
    for h in downsets(n):
        if not h:
            continue
        assert h not in seen
        seen.add(h)
        assert all(cubes[x] <= h for x in h)
        m, w = len(h), sum(x.bit_count() for x in h)
        d = min(2*len(h-c)+len(c-h) for c in cubes)
        lhs, rhs = 2**(7*d+30*w), m**(15*m)
        assert lhs <= rhs
        assert (lhs == rhs) == (h in cubes)
        tight += lhs == rhs
        count += 1
    print(n, count, tight)


def polygon():
    # The two transcendental endpoint comparisons after exponentiation.
    assert 2**44*3**15*7**35 < 10**50
    assert 2**19 < 3**12
    # s=N/m, c=missing/m. For fixed s the slope in c switches
    # from -3/10 to 7/10 or starts positive at its lower endpoint.
    rates = [Q(1, 2), Q(3, 4), Q(1), Q(3, 2), Q(2)]
    height = [-1, Q(-5, 12), 0, Q(7, 12), 1]
    constraints = [lambda s: Q(0), lambda s: s-1,
                   lambda s: 4*s/3-1, lambda s: s/3]
    assert Q(7, 30)*3-1 < 0 < Q(7, 30)*3
    # Verify the active affine functions throughout each interval by
    # checking both ends. Ties at a common endpoint are harmless.
    for i, index in enumerate([0, 2, 3, 1]):
        for s in rates[i:i+2]:
            switch = min(constraints[2](s), constraints[3](s))
            lower = max(constraints[0](s), constraints[1](s))
            assert constraints[index](s) == max(switch, lower)
            assert switch == constraints[2 if i < 2 else 3](s)
            assert lower == constraints[0 if i < 2 else 1](s)
    for s, v in zip(rates, height):
        c = max(0, s-1, min(4*s/3-1, s/3))
        b = 1-s+c
        g = max(1-s, 2*(1-s), 1-2*s/3-c)
        bound = Q(7, 30)*(2*b+c)+g+v
        assert bound >= Q(1, 5)
        print(s, b, c, g, v, bound)


def cutoffs():
    for m in range(1, 33):
        target = m**(5*m)*2**(2*m)
        w = min(k for k in range(6*m+1) if 2**(10*k) >= target)
        assert w == ((target-1).bit_length()+9)//10
        yield w


if __name__ == "__main__":
    print("n, nonempty ideals, exact equalities")
    for d in range(6):
        ideals(d)
    print("s, outside, missing, integer line, logarithm floor, bound")
    polygon()
    print("First total size outside the low range for m=1,...,32")
    print(*cutoffs())
