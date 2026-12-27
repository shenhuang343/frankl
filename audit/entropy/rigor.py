"""Small rational bounds for the independent audit. Standard library only."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise SystemExit("Enable assertions by omitting -O and -OO.")


def floor(x):
    assert isinstance(x, (int, F))
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def low(x, scale):
    return F(floor(x * scale), scale)


def high(x, scale):
    return -low(-x, scale)


# Enclose powers by integers, summing at the very end to avoid compounding
# a sign error. For 1 <= n/d <= 2 set z = (n-d)/(n+d) in [0, 1/3].
# After the odd powers 1,...,95, the tail in units of R is bounded by
# 2*R / (97*3^97) * 9/8 < 1.
R = 10**42
assert 18 * R < 8 * 97 * 3**97


def log12(n, d):
    assert 0 < d <= n <= 2*d
    if n == d:
        return (0, 0)
    a = n-d
    b = n+d
    left, right = R*a//b, -(-R*a//b)
    a *= a
    b *= b
    lo, hi = 0, 0
    for j in range(1, 96, 2):
        lo += (2*left)//j
        hi -= (-2*right)//j
        left = left*a//b
        right = -(-right*a//b)
    return lo, hi + 1


LN2 = log12(2, 1)


@lru_cache(262144)
def log(x):
    """Enclosure in fractions of ln(x) for arbitrary positive rationals."""
    assert isinstance(x, (int, F)) and x > 0
    if x < 1:
        a, b = log(F(1, x))
        return -b, -a
    n, d = x.numerator, x.denominator
    k = n.bit_length() - d.bit_length()
    if n < (d << k):
        k -= 1
    a, b = log12(n, d << k)
    return F(k*LN2[0] + a, R), F(k*LN2[1] + b, R)


@lru_cache(131072)
def entropy(x):
    assert isinstance(x, (int, F)) and 0 <= x <= 1
    if x in (0, 1):
        return F(0), F(0)
    a, b = log(x)
    c, d = log(1-x)
    return -x*b-(1-x)*d, -x*a-(1-x)*c


def root(x, scale=10**30):
    assert isinstance(x, (int, F)) and x >= 0
    q = isqrt(floor(scale**2 * x))
    return F(q, scale), F(q+1, scale)


def fmt(x, places=10):
    n = floor(x * 10**places)
    return f"{n//10**places}.{n%10**places:0{places}d}"


def partition(ranges, left, right):
    boxes = sorted(ranges)
    assert boxes and boxes[0][0] == left and boxes[-1][1] == right
    assert all(a < b for a, b in boxes)
    assert all(r == s for (_, r), (s, _) in zip(boxes, boxes[1:]))
