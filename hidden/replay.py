"""Independent rational replay for the finite-size estimate.

The tree supplies cuts and exponential test parameters. Intervals use
Fractions throughout the algebra. For logarithms alone use a one-sided
series for -log(1-y) with fixed-point rounding. No floating point.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


BITS = 100
ONE = 1 << BITS
GRID = 10**10
UNIT = 10**6
a0, B, penalty0 = F(".4042"), F(".888628"), F(".123628")*F("1.1316")
K = B + F(1, 2)
alpha = a0*K/(K-F(".000344"))
q = 1-alpha
require(alpha == F(701604297, 1735355000), "baseline")


def small(n, d):
    """ln(n/d) for 1 <= n/d <= 2. Return integers scaled by 2^100."""
    require(d <= n <= 2*d, "series range")
    l, h = (n-d)*ONE//n, ONE - d*ONE//n
    x = y = 0
    for j in range(BITS, 0, -1):
        x = (l*(x+ONE//j)) >> BITS
        y = -((-h*(y-(-ONE//j))) >> BITS)
    # sum_{k>100} 2^(-k)/k < 2^(-100)
    return x, y+1


two = small(2, 1)


@lru_cache(20000)
def log(x):
    require(x > 0, "log domain")
    if x == 1:
        return F(0), F(0)
    if x < 1:
        a, b = log(1/F(x))
        return -b, -a
    n, d = x.numerator, x.denominator
    shift = (n//d).bit_length()-1
    a, b = small(n, d << shift)
    return F(a+shift*two[0], ONE), F(b+shift*two[1], ONE)


def u(p, refined):
    v = 1-p
    if not refined:
        return p/v
    return p/v - (3*p-1)*(v-F(1, 2))/v**2


def trial(raw, j, Pl, Ph, pmax, gap):
    A, delta, key = (F(a, UNIT) for a in raw)
    scaled = raw[2] == -1
    require(1 <= A <= 10**6 and 0 <= delta <= 10 and
            (scaled or 0 <= key <= 20), "test parameter")
    refined = Pl >= F(2, 5)
    bl, bh = (u(Pl, refined), u(Ph, refined)) if scaled else (F(1), F(1))
    require(0 < bl <= bh <= 1, "scale interval")
    l, h = log(A)
    if scaled:
        require(A > 1 and delta > 0, "scaled contact")
        kl = ((A+1)*l-2*(A-1))/(A-1+delta)
        kh = ((A+1)*h-2*(A-1))/(A-1+delta)
    else:
        kl = kh = key
    require(0 <= kl <= kh <= l, "monotonicity")
    eta = kh*delta
    if not scaled:
        require((A+1)*l-2*(A-1) >= kh*(A-1+delta), "right derivative")
    require(A-1 >= h+kh+eta, "quadratic coefficient")
    require(2*(A-1-h-eta) >= (h+kh)**2, "left derivative")
    if kh:
        require(kl > 0, "positive curvature")
        t = F(9, 8) if scaled else F(1)
        val = 1-(h+kh)*t+(A-1-h-kh)*t*t-eta*t*t*(1+t)
        if delta:
            require(val >= 1/A, "negative endpoint")
    else:
        require(not scaled, "linear score range")
    # Use the identity M*b^2=A-1-(1-b)(lambda+kappa)+(1/b-1)eta.
    M = (A-1-(1-bh)*(l+kl)+(1/bl-1)*eta)/bl**2
    require(M >= 0, "generating function")
    tau = (1+M)/(1-pmax)
    if kh:
        coefficient = ((F(1) if refined else 2-3*Pl)+j)/(j+1)
        if delta:
            require(delta >= bh*coefficient*(1+tau*gap), "variance budget")
        else:
            require(kh*coefficient*(1 if j else B) <= (F(".1") if j else F(".32")),
                    "variance from input divergence")
    if scaled:
        val = min(Pl/bl, Ph/bh)*l
    else:
        val = Pl*(l+kl*(1-u(Ph, refined)))
    return tau, val/(1+j)


def bound(L, fixed):
    if fixed:
        return (fixed-alpha)*L, (fixed-alpha)*L
    lo, hi = log((60*L+40)/100)
    return F(13, 50)*lo, F(13, 50)*hi


def cell(L0, L1, s0, s1, fixed, line):
    a, b, l, h = (F(x, GRID) for x in (L0, L1, s0, s1))
    dl = bound(a, fixed)[0]
    dh = bound(b, fixed)[1]
    if line == "x":
        require(l > dh+1, "unproved pruning")
        return None
    tokens = line.split()
    require(len(tokens) == 6, "two triples")
    tests = [int(z) for z in tokens]
    pmin = fixed or alpha+bound(b, fixed)[0]/b
    pmax = fixed or alpha+bound(a, fixed)[1]/a
    Pl = max(F(0), pmin-h/a, alpha+min((dl-h)/a, (dl-h)/b))
    Ph = min(pmax-l/b, alpha+max((dh-l)/a, (dh-l)/b))
    require(0 <= Pl <= Ph <= pmax <= F(".473"), "P domain")
    mid = F((L0+L1)//2, GRID)
    pole = F((s0+s1)//2, GRID)
    rows = [trial(tests[3*j:3*j+3], j, Pl, Ph, pmax, h/a) for j in (0, 1)]
    penalty = penalty0*max(Ph/a0, (1-Pl)/(1-a0))*log(1/(1-Ph))[1]
    low = log(1+l/(b*(1-pmin)))[0]
    high = log(1+h/(a*(1-pmax)))[1]
    penalty += max(F(0), a0-Pl)*high/(2*(1-a0))
    corr = min((Pl-alpha)*low, (Pl-alpha)*high)
    mval = bound(mid, fixed)[1]
    slope = fixed-alpha if fixed else F(13, 50)*60/(60*mid+40)
    # Log tangents and the convex chord bound are checked at the four
    # vertices, with the two possible slopes of the entropy multiplier.
    margins = []
    for L in (a, b):
        D = mval + slope*(L-mid)
        for s in (l, h):
            rhs = penalty+K*max((D-s-corr)/d for d in (alpha, q))
            for weight, (tau, score) in zip((B, 1), rows):
                center = mid+pole*tau
                tangent = log(center)[1]+(L+s*tau)/center-1
                rhs += weight*(tangent-log(L)[0]-score)
            margins.append(-rhs)
    require(min(margins) > 0, "insufficient entropy gap")
    return min(margins)


# Each small interval contains the logs of the integers in the named range.
ranges = [
    (24, 25, 31700, 32200, 4590),
    (26, 27, 32500, 33000, 4620),
    (28, 29, 33300, 33700, 4650),
    (30, 31, 34000, 34400, 4670),
    (32, 33, 34600, 35000, 4690),
    (34, 41, 35263, 37400, 4706),
    (42, None, 37000, 10**9, 0),
]


def replay(rows, report=False):
    counter = 0
    least = 1

    def walk(a, b, l, h, fixed, depth):
        nonlocal counter, least
        require(depth <= 70, "excess depth")
        label = next(rows).strip()
        if label == "s":
            t = (l+h)//2
            require(l < t < h, "s split")
            walk(a, b, l, t, fixed, depth+1)
            walk(a, b, t, h, fixed, depth+1)
        elif label == "L":
            t = (a+b)//2
            require(a < t < b, "L split")
            walk(a, t, l, h, fixed, depth+1)
            walk(t, b, l, h, fixed, depth+1)
        else:
            gap = cell(a, b, l, h, fixed, label)
            counter += 1
            if gap is not None:
                least = min(least, gap)

    for lo, hi, start, end, cap in ranges:
        n = counter
        walk(GRID*start//10000, GRID*end//10000, 0, 4*GRID, F(cap, 10000), 0)
        if report:
            print(f"L from {start}/10000, {counter-n} leaves")
    require(next(rows, None) is None, "trailing nodes")
    return counter, least


if __name__ == "__main__":
    file = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("tree.txt")
    with file.open(encoding="ascii") as f:
        count, gap = replay(f, True)
    print(f"PASS {count} leaves, positive margin >= {int(gap*10**12)} e-12")
