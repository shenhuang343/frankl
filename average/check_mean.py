"""Exact checks for sharp.md. Run with python3 -IBS average/check_mean.py."""
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from layers import verify, exact

if not __debug__:
    raise RuntimeError("Enable assertions.")

DATA = [
    ("M5", "5/2", "0", "1/3", ".19", 5),
    ("M3a", "3/2", "1/6", "1/5", ".021", 51),
    ("M3b", "3/2", "1/5", "2/9", ".0255", 9),
    ("M3c", "3/2", "2/9", "4/17", ".0285", 10),
    ("P", "3/2", "0", "1/3", ".03", 481),
]


def faces():
    total = 0
    for key, a, b, h, u, count in DATA:
        root = HERE.parent/"layers"/"sections" if key == "P" else HERE/"faces"
        assert verify.table(key, (a, b, h, 0, u), root) == count
        assert exact.replay(key, F(a), F(u), root, F(b), F(h)) == count
        total += count
    print("two checks agree on", total, "leaves")


def upper(x, y):
    # Integer powers suffice for all logarithmic comparisons in the proof.
    assert x > 0 and y > 0
    assert x**y.denominator <= 2**y.numerator
    return y


def lower(x, y):
    assert x > 0 and y > 0
    assert x**y.denominator >= 2**y.numerator
    return y


def arithmetic():
    r, e = F(171, 50), F(343, 100)
    l3 = lower(3, F(19, 12))
    u3 = upper(3, F(317, 200))
    assert 5-l3 < r and (r-5+u3)*6 <= 3*(e-r)
    assert 3-7*upper(F(7, 6), F(51, 229))+2 > e
    assert 2+3-F(3, 2) > e
    assert 4*3+(4+l3)*5 > (1+r)*9
    assert 4+l3 > 4 > 0 and 4+l3 > 1+r
    assert 8*5-12 < 30 and 5*(upper(5, F(7, 3))+r) <= 30
    for m in range(7, 10):
        assert m**(50*m)*2**(171*m) < 2**(50*(8*m-12))
    assert 6**6*2**30 == 3**6*2**36
    # The score on the 5-cube and the half-integrality at the next step.
    d = (F(5, 6)+F(19, 100))/2
    f = (d+F(3, 100))/2
    assert d == F(307, 600) and f == F(13, 48)
    assert F(21+12, 2)+32*F(3, 100) < F(35, 2) and F(17, 64) <= f
    assert 21+F(9, 2) <= F(5, 6)*32 and 40+F(19, 2) <= F(5, 6)*64
    h = lower(F(83, 20), F(41, 20))
    k = lower(F(27, 4), F(157, 57))
    lo = min(l3+F(7, 2)-3*d, h+F(7, 2)-F(83, 20)*d,
             h+F(5, 2)-F(83, 20)*f, k+F(5, 2)-F(27, 4)*f)
    print("dense minimum slack", lo-r)
    assert lo > r
    for c, x, u in ((F(6), F(51, 229), F(".021")),
                    (F(5), F(5, 19), F(".0255")),
                    (F(9, 2), F(20, 69), F(".0285")),
                    (F(17, 4), F(18, 59), F(".03")),
                    (F(3), F(5, 12), F(".03"))):
        charge = c*upper(1+1/c, x)
        prices = [1+y+F(3, 2)-charge-u*(1+c)*R/2
                  for y, R in ((k, F(27, 4)), (F(5), F(32)))]
        if c in (3, 6):
            prices += [1+y-charge-F(1, 100)*(1+c)*R/2
                       for y, R in ((5, 32), (6, 64))]
        gap = min(prices)-(e if c == 3 else r)
        print("c", c, "minimum slack", gap)
        assert gap > 0


def minimum(m, p, q):
    # 2*w > m*(log m+p/q)
    length = (m**(q*m)).bit_length()+m*p
    return (length+2*q-1)//(2*q)


def counts():
    for m in (64, 128, 731, 1024):
        out = []
        for p, q in ((16, 5), (171, 50)):
            for a in (m, m+1):
                w = minimum(a, p, q)
                assert 2**(2*q*(w-1)) <= a**(a*q)*2**(p*a) < 2**(2*q*w)
                out.append(w)
        print(m, *out)


def example(k):
    # Tail has two fixed bits and k disjoint triple blocks.
    # Lower A consists of unions of whole blocks.
    # Upper B chooses nothing, one designated bit or the whole block.
    from itertools import product
    n = 2+3*k
    N = 1 << n
    a = {sum(x << (2+3*i) for i, x in enumerate(t)) for t in product((0, 7), repeat=k)}
    b = {3+sum(x << (2+3*i) for i, x in enumerate(t))
         for t in product((0, 1, 7), repeat=k)}
    assert all(x | y in b for x in a | b for y in b)
    assert all(x | y in a for x in a for y in a)
    def shadow(p):
        seen = set(p)
        for i in range(n):
            seen |= {x | (1 << i) for x in seen}
        return len(seen)
    h = shadow(b)
    assert 4*h == N
    for i in range(n):
        assert 2*shadow({x for x in a | b if x & (1 << i)}) >= h
    full = a | {x | N for x in b}
    for i in range(n):
        total = sum(any(x & (1 << i) and x | y == y for x in full) for y in range(2*N))
        assert total >= h
    T = 2*sum(x.bit_count() for x in b)-n*len(b)
    assert 3*T == (6-k)*len(b)
    print("dimension", n, "upper count", len(b), "T", T, "S(3/2)", F(3*len(b)-2*T, 2*N))
    if k == 2:
        assert F(3*len(b)-2*T, 2*N) == F(3, 512)


if __name__ == "__main__":
    faces()
    arithmetic()
    counts()
    for k in (1, 2, 3):
        example(k)
    print("PASS")
