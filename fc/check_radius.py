"""Check the directed covering lemma by complete search through four vertices.

Also compute the stated sufficient grid denominators. Standard library only.
"""

from fractions import Fraction
from itertools import product
from math import lcm


def check(test, *labels):
    if not test:
        raise ValueError(labels)


def masks(z):
    while z:
        p = z & -z
        yield p.bit_length()-1
        z ^= p


def balls(n, edges, a):
    b = [1 << i for i in range(n)]
    for _ in range(a):
        for i, old in enumerate(b):
            for j in masks(old):
                b[i] |= edges[j]
    return b


def check_graph(n, edges, a):
    """Check every possible set of exceptional targets and every greedy tie."""
    u = (1 << n)-1
    b, large = (balls(n, edges, t) for t in (a, 2*a))
    c = [sum(1 << i for i in range(n) if b[i] >> j & 1) for j in range(n)]
    small = [x for x in b if x.bit_count() <= a]
    sets = [(0, u)]
    seen = {0}
    count = leaves = 0
    # The capacity bound at each step follows from covering a+1 new points.
    for selected, rem in sets:
        check((a+1)*selected.bit_count() <= n-rem.bit_count(), n, edges, a, selected)
        further = False
        for j in range(n):
            if (c[j] & rem).bit_count() <= a:
                continue
            further = True
            s = selected | (1 << j)
            if s not in seen:
                seen.add(s)
                sets.append((s, rem & ~c[j]))
        if further:
            continue
        leaves += 1
        for targets in range(1 << n):
            if any(not x & targets for x in small):
                continue
            for i in range(n):
                check(large[i] & selected or b[i] & targets, n, edges, a, selected, i, targets)
            count += 1
    return leaves, count


def exhaustive(n):
    # Loops do not affect balls. At radii >= n every ball is small.
    words = [[x for x in range(1 << n) if not x >> i & 1] for i in range(n)]
    graphs = leaves = cases = 0
    for e in product(*words):
        graphs += 1
        for a in range(1, n+1):
            l, c = check_graph(n, e, a)
            leaves += l
            cases += c
    print(n, "vertices,", graphs, "digraphs,", leaves, "terminal selections,", cases, "tests")


def cycles():
    for a in range(1, 51):
        n = 2*a+1
        edges = [1 << ((i+1) % n) for i in range(n)]
        check(n//(a+1) == 1, a)
        for r in (a, 2*a-1, 2*a):
            check(all(x.bit_count() == r+1 for x in balls(n, edges, r)), a, r)
    print("Directed cycles of length 3, 5, ..., 101 need the full radius.")


def grid(k, a):
    d = 2**(k-1)-1
    q = lcm(*(2**s-1 for s in range(1, k)))
    h = max((3*q*d**2)**a, d**(4*a+2))
    m = d*(2*a+1)*h
    # Compare the two bounds on the cost of a path and the final rounding cost.
    check(h >= (3*q)**a*d**a*d**a, k, a)
    check(h >= d**2*d**(2*a)*d**(2*a), k, a)
    check(Fraction(d-1, m) < Fraction(1, (2*a+1)*h), k, a)
    digits = 1+m.bit_length()*30103//100000
    while m >= 10**digits:
        digits += 1
    while m < 10**(digits-1):
        digits -= 1
    print(k, a, Fraction(k, a+1), q, m if m < 10**60 else f"{digits} digits")


if __name__ == "__main__":
    for n in range(1, 5):
        exhaustive(n)
    cycles()
    print("k a error Q M")
    for k in (3, 4, 5, 7, 15):
        for a in (1, k-1, 10*k-1):
            grid(k, a)
