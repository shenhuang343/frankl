"""Independent small-cube checks for the image bound and the rising intervals."""
from itertools import combinations, permutations

if not __debug__:
    raise SystemExit("Enable assertions.")


def subsets(rows):
    return (set(t) for n in range(len(rows)+1) for t in combinations(rows, n))


def join(a, b):
    return {x | y for x in a for y in b}


def pair_check(n):
    v = set(range(2**n))
    count = tight = 0
    for b in subsets(v):
        u = len(join(v, b))
        for a in subsets(v):
            gap = len(v)*len(join(a, b))-len(a)*u
            assert gap >= 0
            tight += gap == 0
            count += 1
    print(n, count, tight)


def interval_check(n, p, v, u, q, order, profile):
    f = {x: x for x in p}
    for i in order:
        a = set(f.values())
        f = {x: y if (y | 1 << i) in a else (y | 1 << i) for x, y in f.items()}
        assert len(set(f.values())) == len(p)
    up = set(f.values())
    assert join(up, v) == up
    assert sum(n-x.bit_count() for x in up) <= profile
    spent = set()
    for x in p:
        assert x | f[x] == f[x]
        cube = {y for y in v if y | f[x] == f[x] and y & x == x}
        assert len(cube) == 2**(f[x]-x).bit_count()
        assert not spent & cube and cube <= u
        spent |= cube
    assert len(q)*len(spent) <= len(p)*len(v)


def verify(n):
    v = set(range(2**n))
    total = cone_equal = rank_equal = real_equal = 0
    orders = list(permutations(range(n)))
    for p in subsets(v):
        if not p or join(p, p) != p:
            continue
        q = {y for y in v if all(y | x in p for x in p)}
        u = join(p, v)
        e, k = len(p), len(q)
        w = sum(x.bit_count() for x in p)
        profile = sum(x.bit_count() for x in range(e))
        for order in orders:
            interval_check(n, p, v, u, q, order, profile)
        rank = max(e*((r+1)*k-2**r) for r in range(n+1))
        assert k*len(u) <= e*len(v)
        assert k*(w+profile) >= rank
        assert 2**(w+profile) >= k**e
        assert 2**(2*w)*e**e >= k**(2*e)
        top = max(p)
        base = min(p)
        interval = {x for x in v if x & base == base and x | top == top}
        full = {x for x in v if x & top == x}
        equal = 2**(2*w)*e**e == k**(2*e)
        assert equal == (p == interval and q == full)
        total += 1
        cone_equal += k*len(u) == e*len(v)
        rank_equal += k*(w+profile) == rank
        real_equal += equal
    assert real_equal == 3**n
    print(n, total, cone_equal, rank_equal, real_equal, total*len(orders))


def scores():
    q = 366
    for e in range(5, 27):
        minimum = max(-(-(e*((r+1)*q-2**r))//q) for r in range(15))
        j = minimum-sum(x.bit_count() for x in range(e))
        assert 8*731+99-133*e+16*j > 5149
        if e == 15:
            assert j == 102
    print("All 22 complete-order comparisons passed")


if __name__ == "__main__":
    print("Dimension, ordered pairs, product equalities")
    for n in range(4):
        pair_check(n)
    print("Dimension, families, cone, rank, log equalities, rising orders checked")
    for n in range(5):
        verify(n)
    scores()
