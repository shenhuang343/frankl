"""Projection test for clipped binary entropy. Exact rational enclosures.

Run with python3 -ESB collision/clipped.py. The only shared numeric
primitive is the local rational log enclosure in audit/entropy/rigor.py.
"""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit" / "entropy"))
from rigor import entropy, log

q = F(595699, 10**6)
p = 1-q
delta = F(206, 1000)
beta = F(62, 100)
v = beta * delta/q
k = 1+F(1, 100000)
xmin = F(52, 1000)
xmax = 1-xmin


@lru_cache(None)
def g(x):
    a, b = entropy(x)
    return a/x, b/x


@lru_cache(None)
def neglog(x):
    a, b = log(1-x)
    return -b, -a


def partial(lo, hi, other_lo, other_hi):
    # Bounds on d B(x,y)/d G(x). Both variables range over closed
    # intervals. The bound also passes to x=1 by continuity of B.
    mn = (0 if hi == 1 else
          neglog(hi*other_lo)[0] / (other_lo*neglog(hi)[1]))
    mx = (1 if other_hi == 1 or lo == 1 else
          neglog(lo*other_hi)[1] / (other_hi*neglog(lo)[0]))
    return q*mn-k/2, q*mx-k/2


def cost(a, b, c, d):
    # At the right endpoint the change in G is nonnegative.
    # At the left endpoint it is nonpositive.
    low, high = partial(a, b, c, d)
    width = g(a)[1]-g(b)[0]
    return (b, min(0, low)*width) if low+high >= 0 else (a, -max(0, high)*width)


@lru_cache(50000)
def lower(a, b, c, d):
    x, sx = cost(a, b, c, d)
    y, sy = cost(c, d, a, b)
    return q*g(x*y)[0] - k*(g(x)[1]+g(y)[1])/2 + sx + sy


def one():
    # G(x) = h(x)/x. The saturated class has G-price delta/x.
    stack = [(xmin, xmax)]
    count = 0
    while stack:
        a, b = stack.pop()
        z = lower(a, b, a, b) + (k-1)*g(b)[0] + p*(delta/b-v)
        if z > 0:
            count += 1
            continue
        assert b-a > F(1, 10**12), (a, b, z)
        mid = (a+b)/2
        stack.extend([(a, mid), (mid, b)])
    return count


def portion(x, low_g):
    # Increasing in x and decreasing in G(y) on G(y) <= v.
    return ((v-low_g)/(delta/x-low_g) if low_g < v else F(0))


def test(a, b, c, d):
    if g(d)[0] > v:
        return True
    lo = portion(a, g(c)[1])
    hi = portion(b, g(d)[0])
    assert 0 <= lo <= hi <= 1
    r = lower(a, b, a, b)
    s = lower(a, b, c, d)
    t = lower(c, d, c, d)
    # The true quadratic is concave in the mixture probability.
    return all(u*u*r+2*u*(1-u)*s+(1-u)**2*t > 0 for u in (lo, hi))


def two():
    stack = [(xmin, xmax, xmax, F(1))]
    count = 0
    while stack:
        a, b, c, d = stack.pop()
        if test(a, b, c, d):
            count += 1
            continue
        assert max(b-a, d-c) > F(1, 10**12), (a, b, c, d)
        if b-a >= 3*(d-c):
            x = (a+b)/2
            stack.extend([(a, x, c, d), (x, b, c, d)])
        else:
            y = (c+d)/2
            stack.extend([(a, b, c, y), (a, b, y, d)])
    return count


if __name__ == "__main__":
    assert 0 < q < F(1, 2)+F(1, 10)
    assert q < 1-F(701604297, 1735355000)
    assert entropy(xmax)[1] < delta
    assert delta/xmax > v and g(xmax)[0] > v
    # At G(y)<=v the product ratio G(y^2)/G(y) is minimized
    # no earlier than xmax, on its strictly increasing branch.
    assert xmax*xmax > 1-xmax
    assert q*g(xmax**2)[0] > k*g(xmax)[1]
    print("q0 =", q, "clip =", delta, "fraction =", beta, "growth =", k)
    print("saturated endpoint:", one(), "closed intervals")
    print("two forecast values:", two(), "closed rectangles")
    print("PASS")
