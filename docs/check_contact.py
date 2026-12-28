"""Rational certificate for the contact point in the Chase–Lovett remainder.

Run with Python 3.10+ and its standard library. This checks the signs and
the numerical interval in the accompanying note. The supporting-line proof,
the diagonal reduction and the equality argument are mathematical steps.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt


@dataclass(frozen=True)
class Bounds:
    lo: Q
    hi: Q

    def __post_init__(self):
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    def __add__(self, other):
        return Bounds(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Bounds(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        values = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Bounds(min(values), max(values))

    def __truediv__(self, other):
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("interval contains zero")
        return self * Bounds(1/other.hi, 1/other.lo)

    def inside(self, left, right):
        if not left < self.lo <= self.hi < right:
            raise ArithmeticError("failed strict enclosure")


def point(x):
    return Bounds(Q(x), Q(x))


def neg_log(x):
    """Bound -log(x) for 0 < x < 1, with the tail bounded geometrically."""
    if not 0 < x < 1:
        raise ValueError("expected 0 < x < 1")
    z = (1-x)/(1+x)
    n = 100
    s = sum(2*z**(2*i+1)/(2*i+1) for i in range(n))
    return Bounds(s, s + 2*z**(2*n+1)/(1-z*z))


def entropy(x):
    a, b = neg_log(x), neg_log(1-x)
    return point(x)*a + point(1-x)*b, a-b


def quotient(x):
    scale = 10**40
    k = isqrt(5*scale**2)
    root = Bounds(Q(k, scale), Q(k+1, scale))
    r = (root-point(1))/point(2)
    if not 0 < x < r.lo:
        raise ValueError("expected 0 < x < r")
    phi = point(1)+r
    h, hp = entropy(x)
    h2, hp2 = entropy(x*x)
    f = h2 - phi*point(x)*h
    fp = point(2*x)*hp2 - phi*(h + point(x)*hp)
    d = point(x)-r
    m = point(x*x*(1-x))*d*d
    mp = point(x*(2-3*x))*d*d + point(2*x*x*(1-x))*d
    q = f/m
    return q, (fp-mp*q)/m


def verify():
    a = Q("0.440962734457241551")
    b = Q("0.440962734457241552")
    _, da = quotient(a)
    qb, db = quotient(b)
    unit = Q(1, 10**18)
    da.inside(-4*unit, -3*unit)
    db.inside(unit, 2*unit)
    lower = "0.8915492851892689028451"
    upper = "0.8915492851892689028452"
    # Strict support at b and a < t* < b give Q(b) - (b-a)Q'(b) < c* < Q(b).
    tangent = qb - point(b-a)*db
    if not Q(lower) < tangent.lo < qb.hi < Q(upper):
        raise ArithmeticError("failed coefficient bounds")
    print("PASS: -4 < 10^18 Q'(a) < -3 and 1 < 10^18 Q'(b) < 2")
    print(f"PASS: {lower} < Q(b) - (b-a)Q'(b) < Q(b) < {upper}")


if __name__ == "__main__":
    verify()
