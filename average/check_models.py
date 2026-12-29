"""Direct construction, lattice tests and exact counts for the limiting families."""
from math import log2


if not __debug__:
    raise RuntimeError("Enable assertions")


def count(t):
    H = 1 << t
    s = 2*t+4
    m, r = divmod(15*H**2-10*H+1, 3)
    assert r == 0
    T, r = divmod(28*H**2-10*H+2*t*(4*H-1), 3)
    assert r == 0
    w, r = divmod(s*m+T, 2)
    assert r == 0
    # Compare logs via (m/2^s)/(5/16), with no cancellation.
    assert 4*H**2 <= m < 5*H**2
    assert 28*m < 15*T
    assert t*(15*T-28*m+30*(5*H**2-m)) <= 60*m
    return s, m, w, T


def population(start, stop):
    """Number of bits set in [start, stop), by summing runs in each column."""
    def before(n):
        return sum((n//(2*j))*j + max(0, n%(2*j)-j)
                   for j in (1 << k for k in range(n.bit_length())))
    return before(stop)-before(start)


def filled(t, k):
    assert t >= 2*k+4 and k >= 0 and t % 2 == 0
    H = 1 << t
    M = 4**(t-k)
    s = 2*t+4
    a, b, e, add, m = ((8*H*H-10*H+2)//3, (8*H*H-M-1)//3,
                       (H*H-M)//3, (10*H-1)//3, (16*H*H-M)//3)
    assert 3*add+1 == 10*H and 3*(e+add) < H*H
    assert 3*m*4**(k+2) == (4**(k+2)-1)*2**s and m == a+b+add
    assert 2*(a+2*H*H) > m
    raw, rem = divmod(32*H*H-4*M-10*H+2*t*(4*H-1), 3)
    assert rem == 0
    T = raw + 2*population(H*H-e-add, H*H-e)+(2-2*t)*add
    w, rem = divmod(T+s*m, 2)
    assert rem == 0
    loss = 3*(T-4*m)+32*H*H
    assert 0 < loss <= (30+28*t)*H and loss*H < 12*t*m
    return s, m, w, T


def make(t, k=0, fill=False):
    H = 1 << t
    low = H-1
    j = 4*H*H
    i = 2*j
    last = (H**2-4**(t-k))//3 + ((10*H-1)//3 if fill else 0)
    family = set()
    for mask in range(2*i):
        x = bool(mask & H)
        u = bool(mask & (2*H))
        a = mask & low
        b = (mask >> (t+2)) & low
        if mask & i:
            limit = last if mask & j else (H**2-1)//3
            if x and (u or a+H*b >= H**2-limit):
                family.add(mask)
        elif b and u and (x or 3*a > 2*H):
            family.add(mask)
    return family


def check(t, index=None):
    if index is None:
        s, m, w, T = count(t)
        rows = make(t)
    else:
        s, m, w, T = filled(t, index)
        rows = make(t, index, True)
    assert len(rows) == m and sum(x.bit_count() for x in rows) == w
    assert 0 not in rows and 2*sum(bool(x & (2 << t)) for x in rows) > m
    # Compute the union of all subrows of each cube point by a subset transform.
    # The nonzero such unions belong to the family exactly for union closure.
    best = [i if i in rows else 0 for i in range(1 << s)]
    for k in range(s):
        d = 1 << k
        for a in range(0, len(best), 2*d):
            for i in range(a, a+d):
                best[i+d] |= best[i]
    assert all(x == 0 or x in rows for x in best)
    if t <= 4:
        assert all(x | y in rows for x in rows for y in rows)
    # On each prefix of lower bits take its last point. The largest subrow
    # contains that bit precisely on the upper shadow being counted.
    sizes = []
    for k in reversed(range(s)):
        bit = 1 << k
        h = sum(bool(best[i] & bit) for i in range(bit, 2*bit))
        assert 6*h < 2*bit
        sizes.append(h)
    assert 3*sizes[0]+2 == 1 << (s-1)
    if t == 2:
        for v in range(1, 1 << s):
            counts = []
            for j in range(s):
                if v >> j & 1:
                    forced = [x for x in rows if x | v == v and x >> j & 1]
                    counts.append(sum(any(x | y == y for x in forced)
                                      for y in range(1 << s) if y | v == v))
            assert 6*min(counts) < 1 << v.bit_count()
    print("direct", t, "index", index, "points", s, "rows", m, "total", w, "shadows", *sizes)


if __name__ == "__main__":
    for t in (2, 4, 6, 8):
        check(t)
        for k in range(t//2-1):
            check(t, k)
    for t in range(4, 122, 2):
        for k in range(t//2-1):
            filled(t, k)
    for t in (2, 4, 6, 8, 12, 16, 20, 24, 32, 48, 64):
        s, m, w, T = count(t)
        print("formula", t, m, f"{(T/m+log2(2**s/m))/2:.12f}")
    for t in range(2, 4097, 2):
        count(t)
    print("PASS")
