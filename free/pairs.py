"""One more free column on even grounds. Exact integer verification."""
from functools import partial
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import SCALE, load, lower
from balance import free, floor, goal, inside, state, outside, equality
from residues import cuts
from system import line, split_counts

# Ground, hitting number, price numerator and denominator, size limit.
CASES = ((12, 6, 1079, 200, 750),
         (13, 7, 599, 100, 2478),
         (14, 7, 289, 50, 800),
         (16, 8, 57, 10, 1168))
SINGLES = ((0, 0), (1, 1), (2, 2), (3, 4), (5, 5), (6, 12))


def internal(n, d):
    yield from inside(n, d, True, True)
    yield from cuts(n, d, partial(free, n), floor(n, d))


def nested(n, d):
    """Joint probabilities on a deletion state and on each incoming edge."""
    limits = floor(n, d)

    def pair(s, t, a, b):
        if a == b or b == s:
            return state(n, d, s, t, a)
        return ('row', s, t, a, b)

    def flow(s, t, h, a, b):
        if a == b or b == h:
            return (s, t, h, a)
        return ('edge', s, t, h, a, b)

    for t in range(d, 0, -1):
        end = n-d+t
        for s in range(n if t == d else limits[t], end+1):
            def prob(a, b, coef=1):
                return coef, pair(s, t, a, b)

            def x(i, coef=1):
                return prob(i, i, coef)

            for b in range(1, s):
                for a in range(b):
                    yield line(prob(a, b), x(a, -1))
                    yield line(prob(a, b), x(b, -1))
                    yield line(x(a), x(b), x(s, -1), prob(a, b, -1))
                    if t < d:
                        parents = [j for j in range(max(s+1, limits[t+1]), end+2)
                                   if t+1 < d or j == n]
                        yield from equality(prob(a, b, -1),
                                            *[(1, flow(j, t+1, s, a, b)) for j in parents])
                    if t > 1:
                        children = range(max(b, limits[t-1]), s)
                        yield from equality(prob(a, b, -comb(s-1, b)),
                                            *[(comb(h, b), flow(s, t, h, a, b))
                                              for h in children])
                        full = flow(s, t, s-1, a, b)
                        if b == s-1:
                            yield from equality(prob(a, b, -1), (1, full))
                        else:
                            yield line((1, full), prob(a, b, -1))
                            yield line((-1, full), prob(a, b), x(s-1), x(s, -1))

            for a in range(s):
                r, u = s-a, t-a+free(n, a)

                def count(i, coef=1):
                    return prob(a, a+i, coef*comb(r, i))

                for i in range(2, r+1):
                    for j in range(i-1, r):
                        w = comb(j, i-1)
                        yield line(count(1, w), count(0, comb(j, i)-j*w), count(i, -1))

                for k in range(r-u+1, r+1):
                    j = u-r+k
                    # The nonempty witness unions and their total number of points.
                    yield line(count(0, (2**j-1)*comb(r, k)),
                               *[count(i, -comb(r-i, k-i)) for i in range(1, k+1)])
                    yield line(count(0, j*2**(j-1)*comb(r, k)),
                               *[count(i, -i*comb(r-i, k-i)) for i in range(1, k+1)])
                    if j == 1 and k >= 2:
                        g = split_counts(r, k)
                        for b in range(r):
                            slope = g[b+1]-g[b]
                            yield line(count(0, g[b]-b*slope), count(1, slope),
                                       *[count(i, -comb(r-i, k-i)) for i in range(2, k+1)])


def branches(n):
    if n == 16:
        yield "balance-out", None
    elif n != 12:
        yield "pair-out", None
    else:
        yield "pair-empty", ()
        for low, high in SINGLES:
            yield f"pair-{low}", (low, high)


def external(n, d, branch):
    yield from outside(n, d)
    if n == 16:
        return
    yield from nested(n, d)
    if n != 12:
        return

    def rank(i, w=1):
        return w*comb(n, i), state(n, d, n, d, i)

    # The exterior pattern contains a column. Its fibre has at most 374 members.
    yield line(rank(n, -374), *[rank(i) for i in range(n+1)])
    if not branch:
        yield line(rank(n), rank(0, -1))
        return
    low, high = branch
    yield line(rank(0))
    yield line(rank(1), rank(n, -high))
    yield line(rank(1, -1), rank(n, low))
    if low:
        for i in range(2, n):
            yield line((i*comb(n, i), ('row', n, d, 1, i)), rank(i, -high))
            if low == 6:
                yield line(rank(n, comb(low, i)), rank(i, -1))


def verify():
    assert [x for a, b in SINGLES for x in range(a, b+1)] == list(range(13))
    assert (750-1)//2 == 374
    for n, d, p, q, end in CASES:
        assert free(n, n-1) == n-d
        assert n <= 13 or end <= 2084
        def check(label, ins, rows):
            vals = lower(goal(n, d, p, q, ins), rows, load(n, label))
            print(n, label, *vals)
            assert vals[-1] >= 0
            return vals[-1]

        amount = check("pair-in", True, internal(n, d))
        for name, branch in branches(n):
            check(name, False, external(n, d, branch))
        bound = -(-amount//SCALE)
        gap = min(bound-p+p*m-n*q*((m-1)//2) for m in range(1, end+1))
        print(n, "nonempty score", bound, "through", end, "gap", gap, "free", n-d+1)
        assert gap > 0
    print("All pair certificates passed")


if __name__ == "__main__":
    verify()
