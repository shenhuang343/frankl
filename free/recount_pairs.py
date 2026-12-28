"""Exact rational checks in row counts and counts of nested pairs."""
from functools import partial
from fractions import Fraction as Q
from math import comb as C
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from recount import recount, UNIT, payments
from rebalance import available, caps_and_chains, outgoing_ranks
from recount_mod import residue_part


def interior(n, t, add, get):
    loss = caps_and_chains(n, t, add, get)
    residue_part(n, t, add, get, partial(available, n))
    return loss


def groups(n, d, p, q, name, singles):
    ledger = payments(n, name)
    bill, sizes, get = outgoing_ranks(n, d, p, q, ledger)

    # Entry (z,s,i,parent) counts i-sets on an incoming transition.
    # Entry (z,s,a,b,parent) counts nested pairs with a < b < s.
    # For a pair, zero for the parent denotes the state itself.
    def one(z, s, i, v, parent=0):
        k = (z, s, i, parent) if parent else (z, s, i)
        bill[k] += v

    def two(z, s, a, b, v, parent=0):
        if b == s or b == a:
            one(z, s, a, v, parent)
        else:
            bill[z, s, a, b, parent] += v

    def finish():
        assert not ledger
        total = bill.pop((0, n, n))
        for key, w in bill.items():
            if w < 0:
                z, s, a = key[:3]
                bound = C(s, a)
                if len(key) == 5:
                    bound *= C(s-a, key[3]-a)
                total += w*bound
        return total

    if n == 16:
        return finish()

    for z, grounds in enumerate(sizes):
        for s in grounds:
            t = d-z
            children = [h for h in sizes[z+1] if h < s] if t > 1 else []
            for b in range(1, s):
                for a in range(b):
                    pairs = C(s, a)*C(s-a, b-a)
                    x, y, u = get(), get(), get()
                    two(z, s, a, b, (x+y-u)/pairs)
                    one(z, s, a, (u-x)/C(s, a))
                    one(z, s, b, (u-y)/C(s, b))
                    one(z, s, s, -u)
                    if z:
                        v = (get()-get())/pairs
                        two(z, s, a, b, -v)
                        for parent in sizes[z-1]:
                            if parent > s:
                                two(z, s, a, b, v, parent)
                    if not children:
                        continue
                    # Survival of the larger row is sufficient for both.
                    w = (get()-get())/C(b, a)
                    two(z, s, a, b, -w*(s-b)/s)
                    for h in children:
                        if b <= h:
                            two(z+1, h, a, b, w, s)
                    pos, neg = get(), get()
                    two(z, s, a, b, (neg-pos)/pairs)
                    two(z+1, s-1, a, b, (pos-neg)*s/((s-b)*pairs), s)
                    if b < s-1:
                        one(z, s, s-1, neg/s)
                        one(z, s, s, -neg)

            for a in range(s):
                rows = C(s, a)

                def ext(j, w):
                    two(z, s, a, a+j, w/rows)

                def curve(values, left):
                    w = get()
                    if w:
                        slope = values[left+1]-values[left]
                        base = values[left]-slope*left
                        assert min(value-base-slope*i for i, value in enumerate(values)) == 0
                        ext(1, w*slope)
                        ext(0, w*base)
                    return w

                r = s-a
                for size in range(2, r+1):
                    y = [C(i, size) for i in range(r+1)]
                    for i in range(size-1, r):
                        w = curve(y, i)
                        if w:
                            ext(size, -w)
                for k in range(1, r+1):
                    h = t-(s-k)+available(n, a)
                    if h <= 0:
                        continue
                    x, y = get(), get()
                    # Sum over the nonempty subsets of the h witnesses.
                    number = sum(C(h, j) for j in range(1, h+1))
                    total = sum(j*C(h, j) for j in range(1, h+1))
                    ext(0, C(r, k)*(number*x+total*y))
                    for j in range(1, k+1):
                        ext(j, -(x+j*y)*C(r-j, k-j))
                    if h == 1 and k > 1:
                        same = [C(i, k)+C(r-i, k) for i in range(r+1)]
                        for i in range(r):
                            w = curve(same, i)
                            if w:
                                for j in range(2, k+1):
                                    ext(j, -w*C(r-j, k-j))

    if n != 12:
        return finish()

    w = get()
    for i in range(13):
        one(0, n, i, w)
    one(0, n, n, -((750-1)//2)*w)
    if singles is None:
        w = get()
        one(0, n, 0, -w)
        one(0, n, n, w)
        return finish()
    one(0, n, 0, get())
    a, b = min(singles), max(singles)
    u, v = get(), get()
    one(0, n, 1, u-v)
    one(0, n, n, a*v-b*u)
    if a > 0:
        for j in range(2, n):
            w = get()
            two(0, n, 1, j, w)
            one(0, n, j, -w*b)
            if a == 6:
                v = get()
                one(0, n, j, -v)
                one(0, n, n, v*C(6, j))
    return finish()


def main():
    branches = [('pair-empty', None)]
    for part in [[0], [1], [2], [3, 4], [5], list(range(6, 13))]:
        branches.append((f'pair-{part[0]}', part))
    for n, p, q, end in [(12, 1079, 200, 750), (13, 599, 100, 2478),
                          (14, 289, 50, 800), (16, 57, 10, 1168)]:
        d = (n+1)//2
        w = recount(n, d, p, q, True, 'pair-in', profile=partial(available, n),
                    supplement=partial(interior, n, d))
        print(n, 'pair-in', w*UNIT)
        for name, part in branches if n == 12 else [('balance-out' if n == 16 else 'pair-out', None)]:
            val = groups(n, d, p, q, name, part)
            assert val >= 0 and (val*UNIT).denominator == 1
            print(n, name, val*UNIT)
        # Largest odd size is the tightest in this range.
        assert p*2 < n*q and not end % 2
        assert Q(-(-w//1))-p+p*(end-1) > n*q*(end//2-1)
    print("Exterior pair recounts passed")


if __name__ == "__main__":
    main()
