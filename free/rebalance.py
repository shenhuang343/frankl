"""Repeat balance.py in expected counts. No imports from that verifier."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import partial
from math import comb as C
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from recount import UNIT, payments, recount


def check_fives():
    tested = 0
    # Use direct incidence tests, including all the faces of a missing four-set.
    for b in range(22):
        for c in range(36):
            t = max(b-4, 0)
            if c < (4*b+t+2)//3:
                continue
            result = 0
            for i in range(4):
                d = 0
                while (d*C(7-i, 4-i)*4 < c*i*C(4, i)
                       or d*C(7-i, 5-i)*5 < ((b-t)*i+5*t)*C(5, i)
                       or t and d < C(5, i)
                       or b and d*5 < i*C(5, i)
                       or c and d*4 < i*C(4, i)):
                    d += 1
                result += d*(7-2*i)
            assert result >= c+3*b
            tested += 1
    print("Seven-point incidence comparison", tested)


def available(n, s):
    if s <= 2:
        return s
    if s == 3:
        return 2
    if s == 4:
        return 3
    if s <= 6:
        return 4
    if s <= 10:
        return 5
    return (min(s, n-1)+1)//2


def minimum(n, t):
    return min(s for s in range(n+1) if s-available(n, s) >= t)


def caps_only(n, d, add, take):
    # Bounds are computed up one layer at a time.
    cap = {}
    for i in range(3, n+1):
        for j in range(i, n+1):
            x = C(j, i)
            if j > i:
                x = cap[i, j-1]*j//(j-i)
            if i == 3:
                x = min(x, (2*j)//3, 2 if j == 5 else x)
            if (i, j) in [(4, 5), (6, 11)]:
                x = min(x, C(j, i)-1)
            if (i, j) == (4, 6):
                x = 6
            if (i, j) == (5, 7):
                x = 16
            cap[i, j] = x

    def descend(p, t):
        m = p[-1]
        for i in range(3, m):
            for j in range(i+1, m+1):
                w = take() if cap[i, j] < C(j, i) else 0
                v = take() if j < m else 0
                if w or v:
                    add(w-v, p, i, j)
                    add(v*C(m-i, j-i), p, 0, i)
                    add(v*cap[i, j-1]-w*cap[i, j], p, 0, j)
                    add(-v*cap[i, j-1]*C(m, j), p, 0, 0)
        if t > 1:
            for h in range(minimum(n, t-1), m):
                descend(p+(h,), t-1)

    descend((n,), d)


def caps_and_chains(n, d, add, take):
    path = (n,)
    caps_only(n, d, add, take)
    # D counts rows, L counts pairs of rows and sets of k positions.
    # G also counts the choices of g witnesses from the h available.
    extra = defaultdict(Q)
    for a in range(3, n):
        r = n-a
        gap = n-d-available(n, a)
        if not 0 < gap < r:
            continue
        rows = C(n, a)
        u, v = (take()-take())/rows, (take()-take())/rows
        add(-u, path, 0, a)
        add(-v, path, a, a+1)
        for m in range(r+1):
            extra[a, m] += u+m*v

        for k in range(gap+1, r+1):
            pairs = rows*C(r, k)
            for l in range(k+1):
                w = (take()-take())/rows
                extra[a, k, l] -= w
                for m in range(r+1):
                    extra[a, m] += w*C(m, l)*C(r-m, k-l)
                h = k-gap-l
                for g in range(1, h+1):
                    w = (take()-take())/pairs
                    extra[a, k, l] -= w
                    for e in range(1, gap+1):
                        extra[a, k, l, g, e] += w/C(h, g)
                    if g >= 2:
                        for upper in range(1, gap):
                            w = take()/pairs
                            for e in range(1, upper+1):
                                extra[a, k, l, g, e] += w/C(h, g)
                                extra[a, k, l, g-1, e] -= w/C(h, g-1)
            for rank in range(2, k+1):
                w = take()/pairs
                if not w:
                    continue
                add(-w*C(r-rank, k-rank), path, a, a+rank)
                for l in range(k+1):
                    extra[a, k, l] += w*C(l, rank)
                    for g in range(1, k-gap-l+1):
                        for b in range(l+1):
                            e = rank-b-g
                            if 1 <= e <= gap:
                                extra[a, k, l, g, e] += w*C(l, b)
    loss = Q(0)
    for indices, value in extra.items():
        if value >= 0:
            continue
        a = indices[0]
        count = C(n, a)
        if len(indices) >= 3:
            k, l = indices[1:3]
            count *= C(n-a, k)
            if len(indices) == 5:
                count *= C(k-(n-d-available(n, a))-l, indices[3])
        loss += count*value
    return loss


def outgoing_ranks(n, d, num, den, table):
    order = 0

    def next_weight():
        nonlocal order
        order += 1
        return Q(table.pop(order-1, 0), UNIT)

    # Index a state by its number of previous deletions and its size.
    # An incoming edge gets one additional coordinate for the parent's size.
    cost = defaultdict(Q)
    for i in range(n+1):
        cost[0, n, i] = Q(den*i-num)
    sizes = [[n]] + [list(range(minimum(n, d-z), n-z+1)) for z in range(1, d)]
    for z, ground in enumerate(sizes):
        for s in ground:
            for i in range(s):
                w = next_weight()
                cost[z, s, i] += w/C(s, i)
                cost[z, s, s] -= w
            if z > 0:
                for i in range(s+1):
                    w = (next_weight()-next_weight())/C(s, i)
                    cost[z, s, i] -= w
                    for b in sizes[z-1]:
                        if b > s:
                            cost[z, s, i, b] += w
            if z+1 == d:
                continue
            children = [h for h in sizes[z+1] if h < s]
            w = next_weight()
            cost[z, s, s] -= w
            for h in children:
                cost[z+1, h, h, s] += w
            for i in range(s):
                w = next_weight()-next_weight()
                upper, lower = next_weight(), next_weight()
                cost[z, s, i] += (lower-upper)/C(s, i)-w*(s-i)/s
                for h in children:
                    if h >= i:
                        cost[z+1, h, i, s] += w
                cost[z+1, s-1, i, s] += (upper-lower)/C(s-1, i)
                cost[z, s, s-1] += lower/s
                cost[z, s, s] -= lower
            for h in children:
                for i in range(h):
                    w = next_weight()
                    cost[z+1, h, i, s] += w/C(h, i)
                    cost[z+1, h, h, s] -= w
    return cost, sizes, next_weight


def outgoing(n, d, num, den):
    table = payments(n, "balance-out")
    cost, _, _ = outgoing_ranks(n, d, num, den, table)
    assert not table
    return cost.pop((0, n, n))+sum(min(w, 0)*C(k[1], k[2]) for k, w in cost.items())


def main():
    check_fives()
    for n, d, p, q, first, second in (
        (13, 7, 1153, 200, 3062725418096472, 1652999998032),
        (15, 8, 65, 11, 369395383340513, 999999994123),
        (16, 8, 57, 10, 259194128597609, 1029999985935),
        (17, 9, 0, 1, 182644194601668, 0),
        (18, 9, 59, 11, 700843942513688, 1389999936727),
        (19, 10, 0, 1, 299485263330731, 0)):
        extra = partial(caps_and_chains, n, d) if p else None
        value = recount(n, d, p, q, n < 19, side="balance-in", profile=partial(available, n),
                        supplement=extra)
        assert value*UNIT == first, (n, value*UNIT, first)
        if p:
            assert outgoing(n, d, p, q)*UNIT == second
        print(n, "expected counts reproduce", first, second)
    print("All balance recounts passed")


if __name__ == "__main__":
    main()
