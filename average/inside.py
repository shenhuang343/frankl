"""Independent small checks on the largest increasing subfamily."""
from fractions import Fraction as Q
from itertools import combinations


def check(p):
    if not p:
        raise ArithmeticError("inside count failed")


def subsets(v):
    return {frozenset(t) for k in range(len(v)+1) for t in combinations(v, k)}


def inside(v, p):
    return {x for x in p if all(x | {i} in p for i in v-x)}


def inspect(v, p):
    cube = subsets(v)
    n = len(cube)
    u = inside(v, p)
    check(u == {x for x in p if all(y in p for y in cube if x <= y)})
    check(30*len(p) <= 7*n+15*len(u))
    check(5*len(p) <= n+5*len(u))
    for i in v:
        w = v-{i}
        a = {x for x in p if i not in x}
        b = {x-{i} for x in p if i in x}
        h = {y for y in subsets(w) if any(x <= y for x in b)}
        x, y = inside(w, a), inside(w, b)
        check(2*len(b) <= len(h)+len(y))
        check(x & h == x & y)
        check(len(x)*len(h) <= len(x & h)*(n//2))
        check(u == (x & h) | {z | {i} for z in y})
        for z in b-y:
            for t in w-z:
                if z | {t} not in b:
                    check(set().union(*(s for s in b if s <= z | {t})) == z)
    return 2*len(p)-len(u), len(p)-len(u)


def internal(v, p):
    cube = subsets(v)
    shadow = {i: {y for y in cube if any(i in x <= y for x in p)} for i in v}
    return all(not s or min(6*sum(y <= s for y in shadow[i]) for i in s) < 2**len(s)
               for s in cube)


def small(n):
    v = frozenset(range(n))
    rows = [x for x in subsets(v) if len(x) >= 3]
    count = best = holes = 0
    floor = {}
    for k in range(len(rows)+1):
        for group in combinations(rows, k):
            p = set(group)
            if any(x | y not in p for x, y in combinations(p, 2)) or not internal(v, p):
                continue
            for q in [p, p | {frozenset()}]:
                count += 1
                score, miss = inspect(v, q)
                best, holes = max(best, score), max(holes, miss)
                m = len(q)
                if m >= 5:
                    floor[m] = min(floor.get(m, 10**4), sum(map(len, q)))
    print(n, count, count*n, best, holes)
    if n == 5:
        check(floor == {5: 15, 6: 18, 7: 22, 8: 26, 9: 30})
        print("minimum total size", sorted(floor.items()))


def witness(t, k):
    # Each block takes the last (4^t-1)/3 binary numbers.
    q = 4**t
    z = (q-1)//3
    a = x = 0
    size = 1
    for _ in range(k):
        a, x = q*a+z*size, z*(x+size)
        size *= 2*q
    d = Q(z, q)
    check(Q(a, size) == d*(1-Q(1, 2**k)))
    check(Q(x, size) == d/(2-d)*(1-(d/2)**k))
    check(5*x <= size)
    check(0 < Q(7, 15)-Q(2*a-x, size) < Q(2, 2**t) if t == k else 30*a < 7*size+15*x)
    if size <= 1024:
        p, n = set(), 1
        for _ in range(k):
            p = {y*n+u for u in p for y in range(q)} | set(range((2*q-z)*n, 2*q*n))
            n *= 2*q
        check(len(p) == a and sum(all(u | y in p for y in range(n)) for u in p) == x)
        check(all(u | y in p for y in p for u in p))
        v = frozenset(range(n.bit_length()-1))
        check(internal(v, {frozenset(i for i in v if u >> i & 1) for u in p}))


if __name__ == "__main__":
    print("s families all_splits max_2a_minus_x max_a_minus_x")
    for n in (3, 4, 5):
        small(n)
    for t in range(1, 17):
        for k in range(1, 17):
            witness(t, k)
    print("256 exact recurrences checked")
