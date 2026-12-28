"""Independent check of the seven-column tail using intersections."""
from functools import lru_cache
from itertools import combinations
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions")


def sets(k):
    return tuple(sum(1 << i for i in s) for s in combinations(range(7), k))


@lru_cache(None)
def upper(u, r):
    """How many original triples fit these singleton and pair counts?

    In the complement, the four-sets must form a clique. Their pairwise
    intersections of size at least three are unrestricted here.
    """
    four = sets(4)
    singleton = set(sets(1)[:u])
    best = total = 0
    for edges in combinations(sets(2), r):
        if any(a & b and (a & b) not in singleton for a, b in combinations(edges, 2)):
            continue
        total += 1
        permitted = singleton | set(edges)
        graph = [sum(1 << j for j, b in enumerate(four)
                     if b < a and ((a & b).bit_count() == 3 or a & b in permitted))
                 for a in four]
        def visit(mask, length):
            nonlocal best
            best = max(best, length)
            while mask and length+mask.bit_count() > best:
                # Use the numerically largest four-set, then only smaller sets.
                j = max(bits(mask), key=four.__getitem__)
                mask ^= 1 << j
                visit(mask & graph[j], length+1)
        visit((1 << len(four))-1, 0)
    return total, best


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length()-1
        mask &= mask-1


def main():
    # Work with complement rows from the smallest size upwards. Deduce
    # the necessary range of the fourth level from score and target size.
    limits = {}
    for u in range(8):
        for r in range(22):
            for q in range(36):
                for p in range(3):
                    t = max(0, 34-(2+p+q+r+u), q+3*r+5*u-3*p-3)
                    if t > 35 or comb(t, 2) > 10*u+15*r+6*q:
                        continue
                    limits[u, r] = min(t, limits.get((u, r), 36))
    assert limits
    for key, demand in sorted(limits.items()):
        count, possible = upper(*key)
        print("One- and two-sets", *key, "graphs", count, "clique at most", possible,
              "four-sets required", demand)
        assert possible < demand
    print("Intersection check excludes all tails of size at least 34")


if __name__ == "__main__":
    main()
