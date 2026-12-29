"""Exact tests and a price LP for the average degree threshold on a grid.

Use --lp k M for the lower program and --upper k M for the upper one.
With no arguments
replay the finite part of the proof for all triple grids. Python 3.10+.
"""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import gcd
from collections import Counter
import argparse


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def feasible(rows, strict=False):
    """Homogeneous Fourier-Motzkin elimination. A flag indicates strictness."""
    n = len(rows)
    forms = [(tuple(row), strict) for row in rows]
    for i in range(n):
        forms.append((tuple(int(j == i) for j in range(n)), True))
    for _ in range(n):
        new = {}
        pos = [(r, s) for r, s in forms if r[-1] > 0]
        for u, t in forms:
            if u[-1] > 0:
                continue
            if not u[-1]:
                new[u[:-1]] = new.get(u[:-1], False) or t
                continue
            for r, s in pos:
                v = tuple(r[-1]*x-u[-1]*y for x, y in zip(u[:-1], r[:-1]))
                d = gcd(*v)
                if not d:
                    if s or t:
                        return False
                    continue
                v = tuple(x//d for x in v)
                new[v] = new.get(v, False) or s or t
        forms = list(new.items())
    return all(not s for _, s in forms)


def generic(labels, m, strict=False):
    """The largest bill goes to the smallest weight, and so on."""
    n = len(labels)
    order = tuple(sorted(labels, reverse=True))
    for sizes in product(range(2, n), repeat=n):
        rows = []
        for i, s in enumerate(sizes):
            row = [0]*n
            row[i] = order[i]*(2**s-1)
            other = [j for j in range(n) if j != i]
            for j in other[:s]:
                row[j] = -m
            rows.append(row)
        if feasible(rows, strict):
            return True
    return False


def min_last(m, num, den, upper):
    """Smallest final label, with m indicating impossibility."""
    if den <= 0:
        return m
    return min(m, num//den if upper else (num+den-1)//den)


def triple_last(m, i, j, upper=False):
    x, y = i+upper, j+upper
    return min_last(m, m*m*(2*m+3*(x+y)), 3*(9*x*y-m*m), upper)


def next_bill(m, i, j):
    return triple_last(m, i, j)


def triples(m, upper=False):
    for i in range(m//3+1-upper, m):
        for j in range(i, m):
            b = max(j, triple_last(m, i, j, upper))
            if b < m:
                yield i, j, b


def cheaper(m, x, a, b):
    """Smaller of a/(m+3x) and b/(m+7x), represented by integer pairs."""
    n, d = a[0], a[1]*(m+3*x)
    r, s = b[0], b[1]*(m+7*x)
    return (n, d) if n*s <= d*r else (r, s)


def threshold(m, c, a, b, upper):
    """Least x with cheaper(x) at most c, strictly below c in the upper LP."""
    u, v = c
    if u <= 0:
        return m
    return min(min_last(m, n*v-u*d*m, r*d*u, upper)
               for (n, d), r in ((a, 3), (b, 7)))


def quad_last(m, i, j, l, upper=False):
    """Final coordinate for a quadruple by two explicit inequalities."""
    d, c, b = i+upper, j+upper, l+upper
    x = (m, 1)
    z = (m*(7*d+m), 7*d)
    n, v = cheaper(m, b, x, z)
    r, s = cheaper(m, c, x, z)
    first = threshold(m, (v*s-n*s-r*v, v*s), x, z, upper)
    x = (m*(3*c+m), 3*c)
    z = (m*(9*c*d+3*(c+d)*m), 9*c*d)
    n, v = cheaper(m, b, x, z)
    second = threshold(m, (v-n, v), x, z, upper)
    return max(l, min(first, second))


def edges(k, m, upper=False):
    """An antichain is unnecessary. Prices in the LP are nondecreasing."""
    yield from triples(m, upper)
    for n in range(4, k+1):
        start = m//(2**(n-1)-1)+1-upper
        for prefix in combinations_with_replacement(range(start, m), n-1):
            if n == 4:
                lo = quad_last(m, *prefix, upper)
            else:
                lo, hi = prefix[-1], m
                fixed = tuple(i+upper for i in prefix)
                while lo < hi:
                    mid = (lo+hi)//2
                    if generic(fixed+(mid+upper,), m, upper):
                        hi = mid
                    else:
                        lo = mid+1
            if lo != m:
                yield prefix+(lo,)


def write_lp(k, m, upper=False):
    # Variables are nonnegative. Per-row score at least k, per-point at most v.
    print("Minimize\n obj: v\nSubject To")
    print(" cap: p"+str(m-1)+" - v <= 0")
    for j in range(2, m):
        for i in range(1, 1+j//2):
            print(f" c{i}_{j}:", f"p{i} + p{j-i}" if 2*i != j else f"2 p{i}",
                  f"- p{j} <= 0")
    for index, e in enumerate(edges(k, m, upper)):
        terms = " + ".join(f"{count} p{i}" for i, count in Counter(e).items())
        print(f" r{index}: {terms} >= {k}")
    print("End")


def greedy(m):
    b = a = m-1
    path = []
    while a > 0:
        q = next_bill(m, a, b)
        if q == m:
            break
        check(not path or q > path[-1], (m, a, q))
        path.append(q)
        a = b-q
    return path


def exact(m):
    """A path and an independent integer score check on all minimal triples."""
    path = greedy(m)
    d = len(path)
    b = m-1
    if d == 0:
        check(m <= 2 and not list(triples(m)), m)
        return d
    check(d <= 4, (m, path))
    a = b
    for q in path:
        check(sum(Fraction(m, m+3*x) for x in (a, b, q)) <= 1, (m, a, b, q))
        check(3*min(a, b, q) > m, (m, a, b, q))
        a = b-q
    ranks = [sum(q <= i for q in path) for i in range(m)]
    # A unit here is half a token.
    score = [0 if i < path[0] else 2*d if i > b-path[0]
             else ranks[i]+d-ranks[b-i] for i in range(m)]
    best = [0]
    for i in range(1, m):
        best.append(max(best[i-j]+score[j] for j in range(1, i+1)))
    check(max(best) <= 2*d, (m, best))
    check(score == sorted(score), (m, score))
    for e in triples(m):
        check(sum(score[i] for i in e) >= 4*d+2, (m, e, score))
    return d


def four(labels, m):
    """Independent closed-form feasibility test from Section 7."""
    d, c, b, a = (Fraction(i, m) for i in labels)
    z = 1/(7*d)
    first = sum(min(1/(1+3*t), (1+z)/(1+7*t)) for t in (a, b, c))
    w, z = 1/(3*c), 1/(3*d)
    second = sum(min((1+w)/(1+3*t), (1+w+z)/(1+7*t)) for t in (a, b))
    return first <= 1 or second <= 1


def test_four():
    n = 0
    for m in range(2, 19):
        for labels in combinations_with_replacement(range(1, m), 4):
            check(generic(labels, m) == four(labels, m), (m, labels))
            n += 1
    print(n, "quadruple label lists checked at denominators 2 through 18.")


def test():
    for m in range(2, 19):
        for i, j, l in combinations_with_replacement(range(1, m), 3):
            check(generic((i, j, l), m) == (next_bill(m, i, j) <= l), (m, i, j, l))
    for m in range(1, 123):
        n = exact(m)
        if m == 1 or n != previous:
            print("M", m, "path", greedy(m), "mean", Fraction(3*n, 2*n+1))
        previous = n
    check(greedy(61) == [21, 30, 39, 60], "61-grid path")
    check(2*61 < 123, "rounding")
    print("All M >= 123 follow by rounding the path at M = 61.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    side = parser.add_mutually_exclusive_group()
    side.add_argument("--upper", nargs=2, type=int, metavar=("K", "M"))
    side.add_argument("--lp", nargs=2, type=int, metavar=("K", "M"))
    parser.add_argument("--check-four", action="store_true",
                        help="Cross-check the general row test at small denominators.")
    options = parser.parse_args()
    if options.check_four:
        test_four()
    elif options.lp or options.upper:
        k, m = options.lp or options.upper
        if k < 3 or m < 2:
            parser.error("use K >= 3 and M >= 2")
        if options.upper and m < 2**(k-1)-1:
            parser.error("the upper program requires M >= 2^(K-1)-1")
        write_lp(k, m, bool(options.upper))
    else:
        test()
