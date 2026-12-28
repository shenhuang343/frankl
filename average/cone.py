"""Direct small-family checks and an integer replay of the split argument."""
from itertools import combinations

if not __debug__:
    raise SystemExit("Enable assertions.")


def powerset(items):
    for size in range(len(items)+1):
        yield from combinations(items, size)


def closed(f):
    return all(x | y in f for x, y in combinations(f, 2))


def upper(f, v, i):
    return {y for y in range(v+1) if y & v == y and
            any(x & i and x & y == x for x in f)}


def reduces(f, n):
    # Directly use the subground definition. A row contained in y
    # is automatically internal to v.
    return all(any(6*len(upper(f, v, i)) < 2**v.bit_count()
                   for i in (1 << j for j in range(n)) if v & i)
               for v in range(1, 2**n))


def eligible(m, w):
    # Clear the logarithms in goal(m) <= w without negative powers.
    return m**(3*m)*2**66*3**(9*m) <= 2**(6*w+8*m)*3**36


def minimum(m):
    lo, hi = -1, m*(m.bit_length()+4)
    assert not eligible(m, lo+1) and eligible(m, hi)
    while hi > lo+1:
        x = (lo+hi)//2
        if eligible(m, x):
            hi = x
        else:
            lo = x
    return hi


def families(n):
    n_closed = n_low = n_reduced = n_price = ties = 0
    pool = [x for x in range(2**n) if n < 5 or x == 0 or x.bit_count() >= 3]
    for c in powerset(pool):
        f = set(c)
        if not f or not closed(f):
            continue
        n_closed += 1
        m, w = len(f), sum(x.bit_count() for x in f)
        if m >= 5 and not eligible(m, w):
            n_low += 1
            assert any(2*sum((x >> i) & 1 for x in f) >= m for i in range(n))
        if 3*sum(any(x & y == x for x in f) for y in range(2**n)) <= 2**n:
            assert 2**(6*w) >= m**(3*m)*2**(10*m)
            n_price += 1
        if reduces(f, n):
            n_reduced += 1
            if m >= 3:
                assert eligible(m, w)
                if 2**(6*w+8*m)*3**36 == m**(3*m)*2**66*3**(9*m):
                    assert m == 3 and w == 7
                    ties += 1
    print(n, n_closed, n_low, n_price, n_reduced, ties)


def recursion(n, full):
    # Use the best integer supporting line at each split, omitting
    # geometric or closure constraints on the two cardinalities.
    ones = [sum(x.bit_count() for x in range(b)) for b in range(n+1)]
    dp = [0, 0, 3, 7, 10]
    cases = 0
    for m in range(5, n+1):
        costs = []
        needed = minimum(m)
        for b in range(1, m+1):
            a = m-b
            q = max(a, 3*b)
            r = (q-1).bit_length()
            cost = dp[a]+(r+2)*b-(b*2**r)//q-ones[b]
            assert cost >= needed
            cases += 1
            costs.append(cost)
        dp.append(min(costs))
        # On ties use the least a.
        if full:
            print(m, dp[-1], costs[::-1].index(dp[-1]))
        assert eligible(m, dp[-1]) and not eligible(m, needed-1)
    if full:
        return
    print("splits", cases, "up to m", n)
    print("m, logarithmic bound rounded up, integer recursion")
    for m in (5, 16, 32, 64, 128, 256, 512, 731, 1024):
        if m <= n:
            print(m, minimum(m), dp[m])


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--table"]:
        print("m lower_bound minimizing_lower_face")
        recursion(1024, True)
        raise SystemExit(0)
    assert len(sys.argv) == 1
    assert 2**19 < 3**12 and 3**5 < 2**8
    print("n families low_m>=5 cone_1/3 reduces tight")
    for dim in range(5):
        families(dim)
    print("Restricted to no rows of size one or two")
    families(5)
    recursion(1024, False)
    print("Minimum integer weight in the internal bound, m=3,...,64")
    print(*(minimum(j) for j in range(3, 65)))
