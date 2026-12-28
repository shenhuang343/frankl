"""Rank inequalities for restrictions and exterior fibres.

A row is an integer linear form bounded above by zero. The special key ()
denotes the constant one. All other variables are probabilities in [0,1].
"""
from collections import Counter
from functools import cache
from math import comb

# A hitting number t forces support of size at least FLOOR[t].
FLOOR = (0, 3, 6, 7, 9, 10, 11, 12, 13, 14)


def free(n):
    return min(n, 2) if n <= 3 else 3 if n == 4 else 4 if n <= 7 else 5


def line(*terms):
    c = Counter()
    for a, x in terms:
        c[x] += a
    return {x: a for x, a in c.items() if a}


def split_counts(r, k):
    """g(D) = binom(r-D,k) + binom(D,k) for D singleton extensions."""
    return [comb(r-j, k) + comb(j, k) for j in range(r+1)]


@cache
def key(path, a=0, b=0):
    """Probability of this path and of two nested rows of sizes a <= b."""
    n = path[-1]
    assert 0 <= a <= b <= n
    if a == b:
        a = 0
    if b == n:
        a, b = 0, a
    if len(path) == 1:
        if b == 0:
            return ()
    elif path[-2] == n+1 and a == 0:
        return key(path[:-1], b, n)
    return (path, a, b)


def extensions(path, t, available=None):
    if available is None:
        available = free
    n = path[-1]
    for a in range(3, n):
        r = n-a
        k = n-t-available(a)+1
        if not 1 <= k <= r:
            continue

        def e(j):
            return key(path, a, a+j)

        # Every extension family contains all subsets of the D singletons.
        for j in range(2, r+1):
            for d in range(j-1, r):
                slope = comb(d, j-1)
                yield line((slope*r, e(1)), (comb(d, j)-slope*d, e(0)),
                           (-comb(r, j), e(j)))

        # A k-set containing all or none of its points among the singletons
        # contributes at least one extension of size at least two.
        if k >= 2:
            g = split_counts(r, k)
            for d in range(r):
                slope = g[d+1]-g[d]
                yield line((slope*r, e(1)), (g[d]-slope*d, e(0)),
                           *[(-comb(r, j)*comb(r-j, k-j), e(j)) for j in range(2, k+1)])


def interior(n, d, rich=True, *, available=None, limits=None):
    """Start on n points with hitting number at least d."""

    if limits is None:
        limits = FLOOR

    def visit(path):
        t = d+1-len(path)
        bmax = path[-1]
        assert bmax >= limits[t] and t >= 2
        children = range(limits[t-1], bmax)
        for b in [0, *range(3, bmax)]:
            for a in [0, *range(3, b)]:
                event = key(path, a, b)
                eq = line((-comb(bmax-1, b), event),
                          *[(comb(j, b), key(path+(j,), a, b))
                            for j in children if j >= b])
                yield eq
                yield {x: -w for x, w in eq.items()}
                if rich:
                    if a:
                        for rank in (a, b):
                            yield line((1, event), (-1, key(path, 0, rank)))
                    elif b:
                        yield line((1, event), (-1, key(path)))
        if rich:
            yield from extensions(path, t, available)
        if t > 2:
            for j in children:
                yield from visit(path+(j,))

    yield from visit((n,))
    # A point can be in at most two internal triples.
    yield line((comb(n, 3), key((n,), 0, 3)), (-(2*n//3), ()))


def exterior(n, d):
    """The variables are the fractions of each rank present in one layer."""
    for a in range(n):
        r = n-a
        for k in range(1, r+1):
            j = d-r+k
            if j <= 0:
                continue
            # The largest internal row on those a+k points is large.
            mind = FLOOR[j]
            if mind > a:
                yield line((1, a), *[(-comb(k, i), a+i) for i in range(mind-a, k+1)])
            # Nonempty traces on a transversal in the k new positions.
            u = j-a+free(a)
            if u > 0:
                assert u <= k
                yield line((2**u-1, a), *[(-comb(k, i), a+i) for i in range(1, k+1)])

    if (n, d) == (11, 6):
        # Every nine-set is an internal row.
        for b in range(2, n+1):
            for i in range(1, b):
                yield line((b, i), (i-b, max(9, b)), (-i, b))


def target(n, p, q, inside):
    if inside:
        return {key((n,), 0, i): (q*i-p)*comb(n, i) for i in range(3, n+1)}
    return {i: (q*i-p)*comb(n, i) for i in range(n+1)}
