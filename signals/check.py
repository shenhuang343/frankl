"""Companion check for the diagonal inequality. Python 3.10+, standard library.

Differentiate polynomial times log polynomial by a recurrence. No formula
for the fourth or fifth derivative and no table from Lean is read here.
All coefficients and all logarithm enclosures use integer arithmetic.
"""

from collections import defaultdict
from fractions import Fraction as Q
from math import comb


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


class Poly(dict):
    """Bivariate integer polynomial in x and k, indexed by its exponents."""

    @staticmethod
    def clean(terms):
        out = defaultdict(int)
        for index, value in terms:
            out[index] += value
        return Poly({index: c for index, c in out.items() if c})

    def __add__(self, other):
        if isinstance(other, int):
            other = Poly({(0, 0): other})
        return Poly.clean([*self.items(), *other.items()])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1)*other

    def __rsub__(self, other):
        return other + (-1)*self

    def __mul__(self, other):
        if isinstance(other, int):
            other = Poly({(0, 0): other})
        return Poly.clean(((a+c, b+d), u*v) for (a, b), u in self.items()
                          for (c, d), v in other.items())

    __rmul__ = __mul__

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "invalid exponent")
        result = Poly({(0, 0): 1})
        for _ in range(n):
            result *= self
        return result

    def dx(self):
        return Poly.clean(((i-1, j), i*v) for (i, j), v in self.items() if i)

    def bernstein(self):
        # P(x,k), x = a/(1+a), k = b/(1+2b).
        # Multiply by (1+a)^n (1+2b)^m.
        n = max(i for i, _ in self)
        m = max(j for _, j in self)
        a = Poly.clean(((i+r, j), c*comb(n-i, r)) for (i, j), c in self.items()
                       for r in range(n-i+1))
        return Poly.clean(((i, j+s), c*comb(m-j, s)*2**s)
                          for (i, j), c in a.items() for s in range(m-j+1))


def fifth(p, z):
    # The n-th derivative of P log Z is P^(n) log Z + T_n / Z^n.
    t = Poly()
    for n in range(5):
        t, p = p*z.dx()*z**n + t.dx()*z - n*t*z.dx(), p.dx()
    require(not p, "residual logarithm")
    return t


def sign(coefficient):
    x, k = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    g = x**2 * (1+k*(1-x)**2)
    # The multiplier is 100 * [g(1-g)(1-x)(1+x)]^5.
    # The tested expression is D^(5) - (coefficient/100) (h(g))^(5).
    terms = [(100, 1-x**2, 1+x), (100, (1-x)**2, 1-x),
             (coefficient, g, g), (coefficient, 1-g, 1-g)]
    total = Poly()
    for i, (weight, p, z) in enumerate(terms):
        part = weight*fifth(p, z)
        for j, (_, _, w) in enumerate(terms):
            if i != j:
                part *= w**5
        total += part
    test = total.bernstein()
    require(min(test.values()) > 0 and any(j == 0 for _, j in test), "fifth sign")
    return len(test), min(test.values()), max(test.values())


def log_bounds(z):
    require(1 <= z <= 2, "log argument")
    v = (z-1)/(z+1)
    lower = sum(2*v**n/n for n in range(1, 62, 2))
    return lower, lower + 2*v**63/(1-v*v)


def logs(x):
    a, b = log_bounds(Q(2))
    l, u = log_bounds(2/(1+x))
    i, j = log_bounds(4*(1-x))
    return (a-u, b-l), (i-2*b, j-2*a)


def slope(x):
    (p, q), (r, s) = logs(x)
    return -2*(x*q+(1-x)*s), -2*(x*p+(1-x)*r)


def constants():
    lo = Q(690907738725407754, 10**18)
    hi = lo + Q(1, 10**18)
    require(slope(lo)[0] > 0 > slope(hi)[1], "stationary bracket")
    require(hi**2 < Q(1, 2) < lo**2*(1+(1-hi)**2/2), "sign parameter")
    a, b = log_bounds(Q(2))
    d = (1-hi)*logs(lo)[0][0]/b
    e = (1-lo)*logs(hi)[0][1]/a
    for l, r, label in [
        (d, e, "0.23422948006640440"),
        ((1-e)/2, (1-d)/2, "0.38288525996679779"),
        (2/(1+e), 2/(1+d), "1.6204441980209347"),
        (1/(4-2/(1+e)), 1/(4-2/(1+d)), "0.42024650111937058"),
    ]:
        require(Q(label) < l <= r < Q(label)+Q(1, 10**(len(label)-2)), label)
        print("certified prefix", label)


if __name__ == "__main__":
    constants()
    print("positive coefficients, minimum, maximum", *sign(23))
    try:
        sign(0)
    except ArithmeticError as err:
        require(str(err) == "fifth sign", str(err))
        print("negative control rejected the zero coefficient")
    else:
        raise ArithmeticError("negative control unexpectedly passed")
