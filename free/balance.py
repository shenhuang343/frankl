"""Deletion, rank caps and witness chains. Verify using integer arithmetic."""
from functools import cache, partial
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import SCALE, load, lower
from system import interior, key, line, target


def fives():
    """Seven points with 17 prescribed five-sets. The intersection is empty."""
    checks = 0
    for missing4 in range(36):
        for missing5 in range(22):
            forced = max(0, missing5-4)
            if 3*missing4 < 4*missing5+forced:
                continue
            loss = 0
            for i in range(4):
                a = comb(3, i-1) if i else 0
                b = comb(4, i-1) if i else 0
                from4 = -(-a*missing4 // comb(7-i, 4-i))
                from5 = -(-(b*missing5+comb(4, i)*forced) // comb(7-i, 5-i))
                face = comb(5, i) if forced else b if missing5 else int(i > 0 and missing4 > 0)
                loss += (7-2*i)*max(from4, from5, face)
            assert loss >= missing4+3*missing5
            checks += 1
    print("Seven points with 17 five-sets, feasible count pairs checked", checks)


def free(n, s):
    """Only invoke the previous odd orders, and only on smaller sets."""
    assert 0 <= s <= n
    ranks = ((0, 0), (1, 1), (2, 2), (4, 3), (5, 4), (7, 5),
             (11, 6), (13, 7), (15, 8), (17, 9), (19, 10))
    return max(have for need, have in ranks if need <= s and need < n)


@cache
def floor(n, d):
    return tuple(next(s for s in range(n+1) if s-free(n, s) >= t)
                 for t in range(d+1))


@cache
def cap(i, b):
    if i == b:
        return 1
    bound = b*cap(i, b-1)//(b-i)
    if i == 3:
        return min(bound, 2 if b <= 5 else 2*b//3)
    return min(bound, {(4, 5): 4, (4, 6): 6, (5, 7): 16,
                       (6, 11): comb(11, 6)-1}.get((i, b), bound))


def caps(n, d):
    limits = floor(n, d)

    def visit(path, t):
        s = path[-1]

        def rank(i, w):
            return w*comb(s, i), key(path, 0, i)

        for i in range(3, s):
            for b in range(i+1, s+1):
                count = comb(s, b)*comb(b, i)
                event = key(path, i, b)
                bound = cap(i, b)
                if bound < comb(b, i):
                    yield line((count, event), rank(b, -bound))
                if b < s:
                    bound = cap(i, b-1)
                    yield line(rank(i, comb(s-i, b-i)), (-count, event),
                               rank(b, bound), rank(0, -comb(s, b)*bound))
        if t >= 2:
            for h in range(limits[t-1], s):
                yield from visit(path+(h,), t-1)
    yield from visit((n,), d)


def equality(*terms):
    form = line(*terms)
    yield form
    yield {x: -w for x, w in form.items()}


def chains(n, d):
    """A random k-set among r positions, l singletons, h more witnesses."""
    path = (n,)
    for a in range(3, n):
        r = n-a
        u = d-a+free(n, a)
        if not 0 < u < r:
            continue

        def ext(i, w):
            return w, key(path, a, a+i)

        def singles(m, w):
            return w, ('D', a, m)

        yield from equality(ext(0, -1), *[singles(m, 1) for m in range(r+1)])
        yield from equality(ext(1, -r), *[singles(m, m) for m in range(r+1)])

        for k in range(r-u+1, r+1):
            j = u-r+k

            def local(l, w):
                return w, ('L', a, k, l)

            def shift(l, g, e, w):
                return w, ('S', a, k, l, g, e)

            for l in range(k+1):
                yield from equality(local(l, -comb(r, k)),
                                    *[singles(m, comb(m, l)*comb(r-m, k-l))
                                      for m in range(r+1)])
                h = j-l
                for g in range(1, h+1):
                    yield from equality(local(l, -1),
                                        *[shift(l, g, e, 1) for e in range(1, k-j+1)])
                    if g > 1:
                        for b in range(1, k-j):
                            yield line(*[shift(l, g, e, 1) for e in range(1, b+1)],
                                       *[shift(l, g-1, e, -1) for e in range(1, b+1)])

            for i in range(2, k+1):
                terms = [ext(i, -comb(k, i))]
                terms += [local(l, comb(l, i)) for l in range(i, k+1)]
                for l in range(j):
                    for g in range(1, j-l+1):
                        for e in range(1, k-j+1):
                            if 0 <= i-e-g <= l:
                                terms.append(shift(l, g, e, comb(j-l, g)*comb(l, i-e-g)))
                yield line(*terms)


def inside(n, d, rich, strong):
    yield from interior(n, d, rich, available=partial(free, n), limits=floor(n, d))
    if strong:
        yield from caps(n, d)
        yield from chains(n, d)


def state(n, d, s, t, i):
    return () if (s, t, i) == (n, d, n) else (s, t, i)


def outside(n, d):
    limits = floor(n, d)
    for t in range(d, 0, -1):
        end = n-d+t
        for s in range(n if t == d else limits[t], end+1):
            def x(i, w=1):
                return w, state(n, d, s, t, i)

            for i in range(s):
                yield line(x(i), x(s, -1))
            if t < d:
                parents = [b for b in range(max(s+1, limits[t+1]), end+2)
                           if t+1 < d or b == n]
                for i in range(s+1):
                    yield from equality(x(i, -1), *[(1, (b, t+1, s, i)) for b in parents])
            if t > 1:
                children = range(limits[t-1], s)
                yield line(x(s, -1), *[(1, (s, t, h, h)) for h in children])
                for i in range(s):
                    yield from equality(x(i, -comb(s-1, i)),
                                        *[(comb(h, i), (s, t, h, i)) for h in children if h >= i])
                    full = s, t, s-1, i
                    yield line((1, full), x(i, -1))
                    yield line(x(i), x(s-1), x(s, -1), (-1, full))
                for h in children:
                    for i in range(h):
                        yield line((1, (s, t, h, i)), (-1, (s, t, h, h)))


def goal(n, d, p, q, internal):
    if internal:
        return target(n, p, q, True)
    return {state(n, d, n, d, i): (q*i-p)*comb(n, i) for i in range(n+1)}


# n, d, numerator, denominator, include extensions, include caps and chains, end.
CASES = ((13, 7, 1153, 200, True, True, 2084),
         (15, 8, 65, 11, True, True, 2084),
         (17, 9, 0, 1, True, False, 2084),
         (19, 10, 0, 1, False, False, 2084),
         (16, 8, 57, 10, True, True, 1128),
         (18, 9, 59, 11, True, True, 1754))


def verify():
    fives()
    covered = {7: 5, 11: 6}
    for n, d, p, q, rich, strong, end in CASES:
        assert all(covered.get(j, 0) == (j+1)//2 for j in range(11, n, 2))
        assert free(n, n-1) == n-d
        a, b, bound = lower(goal(n, d, p, q, True), inside(n, d, rich, strong),
                            load(n, "balance-in"))
        print(n, "inside, constraints, multipliers, bound times scale", a, b, bound)
        if p > 0:
            a, b, extra = lower(goal(n, d, p, q, False), outside(n, d),
                                load(n, "balance-out"))
            assert extra >= 0
            print(n, "outside, constraints, multipliers, bound times scale", a, b, extra)
        total = -(-bound//SCALE)-p
        margin = min(total+p*m-q*n*((m-1)//2) for m in range(1, end+1))
        assert margin > 0
        print(n, "total, end, minimum contradiction, free points", total, end, margin, n-d+1)
        if n % 2:
            assert end == 2084
            covered[n] = n-d+1
    # At 21 columns and transversal number 11 a point outside the
    # transversal is in at least three of the eleven witnessing rows.
    assert 11*2 > (21-11)*2
    assert (2**11-1)+(2**10-1)-(2**8-1) == 2815 > 2084
    assert 2**12-1 > 2084
    print("All balance checks passed")


if __name__ == "__main__":
    verify()
