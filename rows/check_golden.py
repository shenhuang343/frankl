"""Check the coefficient certificate in rows/golden.md using rational arithmetic.

Run with Python 3.10 or later. No packages or network access are needed.
This verifies the numerical step only. The analytic argument and the Lean
proofs have separate checks. All displayed decimals are rounded outwards.
"""

from fractions import Fraction as F
from math import isqrt


class Interval:
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        if self.lo > self.hi:
            raise ValueError("reversed interval")

    @staticmethod
    def of(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self.of(other))

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.of(other)
        products = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.of(other)
        if other.lo <= 0 <= other.hi:
            raise ZeroDivisionError("divisor interval contains zero")
        return self * Interval(1/other.hi, 1/other.lo)

    def display(self, digits=22):
        scale = 10**digits
        def show(n):
            head, tail = divmod(abs(n), scale)
            return f"{'-' if n < 0 else ''}{head}.{tail:0{digits}d}"
        return f"[{show(self.lo*scale//1)}, {show(-((-self.hi*scale)//1))}]"


def log_ratio(z, n):
    """Enclose log((1+z)/(1-z)) by truncating twice the atanh series."""
    if not 0 < z < 1 or n < 1:
        raise ValueError("expected 0 < z < 1, n >= 1")
    s = sum(2*z**(2*k+1)/(2*k+1) for k in range(n))
    return Interval(s, s+2*z**(2*n+1)/(1-z*z))


def certificate():
    scale = 10**32
    k = isqrt(5*scale**2)
    r = (Interval(F(k, scale), F(k+1, scale))-1)/2
    t = F("0.440962734457241552")
    if not 0 < t < r.lo:
        raise ArithmeticError("t must lie strictly between zero and r")
    u = -log_ratio((1-t)/(1+t), 35)
    v = -log_ratio(t/(2-t), 27)
    w = log_ratio(t/(2+t), 19)
    h = -t*u - (1-t)*v
    f = (1-r)*t*h - (1-t)*((1+t)*w+(1-t)*v)
    fp = (1-r)*(h+t*(v-u)) + 2*(t*w+(1-t)*v)
    m = t*t*(1-t)*(t-r)*(t-r)
    mp = t*(2-3*t)*(t-r)*(t-r) + 2*t*t*(1-t)*(t-r)
    q = f/m
    slope = (fp-mp*q)/m
    intercept = q-t*slope
    if not F("0.89154928518926890284") <= q.lo <= q.hi <= F("0.89154928518926890285"):
        raise ArithmeticError("value bound failed")
    if not 0 <= slope.lo <= slope.hi <= F("0.0000000000000000016"):
        raise ArithmeticError("slope bound failed")
    if not F("0.891549285189268902") <= intercept.lo <= q.hi < F("0.891549285189268903"):
        raise ArithmeticError("coefficient bound failed")
    return q, slope, intercept


if __name__ == "__main__":
    for label, value in zip(("q", "B", "A"), certificate()):
        print(f"{label} in {value.display()}")
    print("PASS: rational bounds for the tangent certificate")
