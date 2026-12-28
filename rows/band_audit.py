"""Independent checks of the tabulated reference, row score and target in band.md.

Use one ledger and one matching stream per dimension. The ledger supplies
the chosen coefficients and comparison. No suffix output is read here.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import lift

getcontext().prec = 64
N, S, C, D = 4000, 10**11, 10**8, 10**36
K = D//S
F, M, COUNT = 701, 729, 1827
lift.F, lift.M, lift.COUNT = F, M, COUNT
TERMS = lift.TERMS
unit = Decimal(D)
phi = Q(D+isqrt(5*D*D), 2*D)
assert phi*(phi-1) < 1 < (phi+Q(1, D))*(phi-1+Q(1, D))


def ceil(a, b):
    return -(-a//b)


def exp_grid(a, b):
    """Scaled endpoints. Decimal.exp is correctly rounded at the given precision."""
    assert -10000*D < a <= b <= 20*D and b-a <= D//2
    if a == b == 0:
        return D, D
    # a/D has a terminating expansion with fewer than 64 digits.
    v = (Decimal(a)/unit).exp()
    low = int(v.next_minus()*unit)
    high = int(v.next_plus()*unit)+1
    # exp(t) <= 1+2t for 0 <= t <= 1/2.
    return low, high+ceil(2*high*(b-a), D)


def basis():
    x = [D*j//N for j in range(N+1)]
    sq = [j*j//D for j in x]
    f = [exp_grid(z, z) for s, v in zip(x, sq) for z in [-(178*s+327*v)//100]]

    @lru_cache(None)
    def source(b):
        if b > 0:
            return [exp_grid(-b*s, -b*s) for s in x]
        k = -b
        return [(a//q, ceil(a, q)) for j in range(N+1)
                for a, q in [(D*(N-j)**k, N**k)]]

    result = []
    for b, a, d in TERMS:
        y = source(b)
        if b > 0:
            z = [2*a*l//100 for l, _ in source(d)]
        else:
            r = b*(b+1)//2*d
            assert 14*a >= r >= 0
            z = [(2*(14*a-r)*l+2*r*v)//14000
                 for (l, _), (v, _) in zip(y, source(b+1))]
        result.append([(l, h, t) for (l, h), t in zip(y, z)])
    return x, sq, f, result


def values(base, co, y, j):
    x, sq, f, functions = base
    c, a, b, t, z, u, v, mark, *beta = co
    assert 0 <= b and 0 <= t and 0 <= mark and min(beta, default=0) >= 0
    active = [(w, row) for w, row in zip(beta, functions) if w]
    highest = 0
    for k, s in enumerate(x):
        p = c*D+a*s-b*sq[k]
        gap = 0
        h = z*D+u*s+v*sq[k]
        for w, term in active:
            l, r, g = term[k]
            p += w*l
            gap += w*(r-l)
            h += w*g
        low, high = exp_grid(p//C, ceil(p+gap, C))
        highest = max(high, highest)
        assert y[k]*K <= low, ("reference", k, y[k]*K-low)
        j_upper = high-(t*s+h*f[k][int(h < 0)]//D)//C
        assert j_upper <= j[k]*K, ("score", k, j_upper-j[k]*K)
    return Q(highest, D)


def reject(check):
    try:
        check()
    except AssertionError:
        return
    raise AssertionError("altered value accepted")


def verify(paths):
    assert len(paths) == 6, "supply (ledger, stream) for 15, 16, 17 in order"
    base = basis()
    tables = [(open(l, "rb"), open(s, "rb")) for l, s in zip(paths[::2], paths[1::2])]
    negatives = [0]*len(tables)
    checked = 0
    for k in range(COUNT):
        previous = {}
        for col, (ledger, stream) in enumerate(tables):
            record = json.loads(ledger.readline())
            row, box, co, before, y0, rate = record
            streamrow = list(map(int, stream.readline().split()))
            assert len(row) == 18 and row == streamrow
            n = row[5]
            assert n == 15+col
            lift.N = n
            negatives[col] += lift.verify(record[:5])
            if k == 0:
                lift.controls(record[:5])
            yy, jj = stream.readline(), stream.readline()
            key = (tuple(co), yy, jj)
            if key not in previous:
                y, j = list(map(int, yy.split())), list(map(int, jj.split()))
                assert len(y) == len(j) == N+1 and min(y) >= 0
                if k == 0:
                    reject(lambda: values(base, co, [y[0]+S]+y[1:], j))
                    reject(lambda: values(base, co, y, [j[0]-S]+j[1:]))
                peak = values(base, co, y, j)
                mx = max(j)
                mr = max(v-co[7]*(N-i)*(S//C)//N for i, v in enumerate(j))
                previous[key] = peak, mx, mr, j[0], j[N], y[0]
                checked += 1
            peak, mx, mr, start, end, first = previous[key]
            assert [mx, mr, first] == [row[14], row[15], y0]
            curvature = sum(w*b*b for w, (b, _, _) in zip(co[8:], TERMS))
            assert row[13] == curvature*(S//C)
            if k == 0:
                altered = [row, box, co, -10**19, y0, rate]
                reject(lambda: price(altered, peak, start, end))
            price(record, peak, start, end)
    for (ledger, stream), count in zip(tables, negatives):
        assert ledger.read() == b"" and 0 < count < COUNT
        assert stream.read() == b"complete\n"
        stream.close()
        ledger.close()
    print("Dimension runs", len(tables), "negative corrections", *negatives)
    print("Grid checks", checked, "distinct rows by box,", N+1, "nodes each")
    print("All row functions and targets passed, six altered values rejected per dimension")


@lru_cache(None)
def log_lower(x):
    assert x > 0 and D % x.denominator == 0
    return Q((Decimal(x.numerator)/Decimal(x.denominator)).ln().next_minus())


@lru_cache(None)
def log_upper(x):
    assert x > 0 and D % x.denominator == 0
    return Q((Decimal(x.numerator)/Decimal(x.denominator)).ln().next_plus())


@lru_cache(None)
def exp_upper(x):
    return Q(exp_grid(x*D//1, -((-x)*D//1))[1], D)


@lru_cache(None)
def pairs(i):
    p = Q(i, 1000)
    q, a = 1-p, Q(1, 50)

    def tangent(x):
        return -x*log_lower(x) if x >= a else a-x-x*log_lower(a)

    def ent(x):
        return -x*log_upper(x)

    table = [(Q(0), Q(0)), (Q(23, 100), Q(0))]
    for k in range(230, 483):
        d = Q(k, 1000)
        x, y = (q-d)**2, q*q-(q-d)**2
        z = 1-x-2*y
        h = tangent(q-d)+2*tangent(d)+tangent(p-d)
        assert h > 0
        lo = ent(x)+2*ent(y)+ent(z)-(phi+Q(1, D))*q*h-Q(1, 20000)
        table.append((d, Q(lo*D//1, D)))
    return table


def triangle(mode, i, box, b, w, rate, original):
    p = Q(i, 1000)
    if mode == 0:
        cap = Q(465 if box[0] >= 476 and box[1] <= 500 and b <= 10
                and box[0] >= box[5] and original in (1746, 1752)
                else box[1], 1000)
        return -b*cap*max(Q(0), p-w)
    if mode == 1:
        mu = Q(box[0]-box[5], 1000)
        eps = Q(1, 1000)
        return min(g-b*(d*(p-w)-max(Q(0), d-eps-Q(1, 3))*max(Q(0), mu-(d+eps)/2))
                   for d, g in pairs(i))
    l, r, coeff, cap, _, tl, tr, *rest = rate
    assert l <= i <= r and coeff == 1000*b
    if rest:
        assert rest[0] <= box[0]-box[5] and box[1]-box[4] <= rest[1]
    return -b*Q(cap, 10**5)*(p-w)-Q((i-l)*tr+(r-i)*tl, (r-l)*C)


def curvature_cost(co, vmax):
    _, _, b, _, z, u, v, _, *beta = co
    # |F''| <= max(6.54, 8.32^2-6.54) < 64
    bound = 2*b*vmax*exp_upper(b/(4*N*N))+2*abs(v)
    bound += 18*(abs(u)+2*abs(v))+64*(abs(z)+abs(u)+abs(v))
    cost, fee = Q(0), Q(0)

    def term(k):
        return 64+18*k+k*k

    for w, (k, a, d) in zip(beta, TERMS):
        if not w:
            continue
        if k > 0:
            cost += w*Q(a, 100)**2*exp_upper(Q((k-d)**2, k))
            bound += 2*w*Q(a, 100)*term(d)
        else:
            k = -k
            t = k*(k-1)//2
            fee += w*t*Q(d, 14000)**2
            cost += w*Q(a, 1000)**2
            g = t*Q(d, 14000)
            bound += 2*w*((Q(a, 1000)-g)*term(k)+g*term(k-1))
    return bound/(8*N*N), cost+14*fee, fee


def price(record, peak, start, end):
    row, box, coeff, before, _, rate = record
    i, h0, charge, mode, m, n = row[:6]
    if n == 17 and h0 == 1500 and charge > 0:
        assert box[0]*100+rate[3] >= 61000
    assert (rate is None) == (mode <= 1)
    co = [Q(x, C) for x in coeff]
    c, a, b, t, z, u, v, mark = co[:8]
    pad, cost, fee = curvature_cost(co, peak)
    c0, c2 = [Q(x, S)+pad for x in row[14:16]]
    assert c0 >= c2 and m == M
    l, r, y, yh, s, sh = box
    unit_fee = fee*Q(yh, 1000)**2
    extra = min(Q(0), (c0-c2)/M-unit_fee)*(M//2-17) if n == 17 else Q(0)
    count_price = n*(c2-c0)+Q(start+end, S)+mark-2*c0-t/2
    step = (r-l) if mode == 0 else 1
    allowance = max(Q(0), -a-b-phi*Q(89, 50))*Q(step*step, 4000000)
    for ix in range(l, r+1, step):
        p, q = Q(ix, 1000), 1-Q(ix, 1000)
        lam = phi*q
        ln = log_lower if lam >= 1 else log_upper
        size = min((lam-1)*ln(Q(count))-count_price/count for count in range(F, M+1, 2))
        base = 1+size-c0-t/2+c+a*(2*p-p*p)+extra-(n-15)*unit_fee-allowance
        for w in [Q(s, 1000), Q(sh, 1000)]:
            val = base+triangle(mode, ix, box, b, w, rate, i)-b*(p*p+2*q*w)
            for h in [Q(y, 1000), Q(yh, 1000)]:
                ent = log_lower(h)+Q(89, 50)*p+Q(327, 100)*w
                value = val+lam*ent-h*(z+u*p+v*w)-h*h*cost
                assert isinstance(value, Q) and -M*value*S <= before, (
                    "target", row[:6], ix, w, h, -M*value*S-before)


if __name__ == "__main__":
    verify(sys.argv[1:])
