"""Independent integer checks of the edge profile, gap estimates and model counts."""
from math import factorial
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_models import make

if not __debug__:
    raise RuntimeError("Enable assertions")


def edge(n, steps):
    # Direct bit sums for all initial intervals. Compare the two integral
    # bounds after clearing the common denominator D = 3*4^(j+1).
    denoms = [(3*4**(j+1), 4*(4**j-1), 4**(j+1)-1)
              for j in range(steps)]
    prev = []
    total = 0
    for i in range(n+1):
        size = 1 << i
        profile = []
        w = 0
        for m in range(size//3+1):
            t = i*m-2*w
            w += m.bit_count()
            profile.append(t)
            assert t >= 2*m
            if 4*m >= size:
                assert i >= 2 and t == size//2+prev[-2][m-size//4]
            for d, a, b in denoms:
                assert d*(4*m-t) <= 2*a*size or d*(t-m) >= b*size
        prev = prev[-1:]+[profile]
        total += len(profile)
    print("dimensions 0 to", n, "sizes", total, "line checks", total*steps)


def bounds():
    assert sum(F(7, 10)**j/factorial(j) for j in range(5)) > 2
    p, q = F(10, 37), F(5, 16)
    assert 2*(p-F(1, 4)) >= F(9, 10)*(q-p)
    assert F(7, 10)*(F(2, 3)-F(9, 10)*q) == F(259, 960) < p
    for k in range(100):
        p, q = q, (1+q)/4
        assert p == (1-F(1, 4**(k+2)))/3
        x = (3*p+q)/4
        assert 2*(x-p) == F(2, 3)*(q-x)
        assert 0 < F(7, 10)*(F(2, 3)-F(2, 3)*q) < x
    print("logarithmic comparison endpoints 101")


def models():
    total = 0
    for t in (2, 4, 6, 8):
        for j in range(-1, t//2-1):
            rows = make(t, max(j, 0), j >= 0)
            m = len(rows)
            w = sum(x.bit_count() for x in rows)
            s = 2*t+4
            size = 1 << s
            p = F(m, size)
            loss = F(2, 3)-F((s+4)*m-2*w, size)
            assert loss > max(0, min(F(1, 30), F(5, 16)-p))
            q = F(5, 16)
            for k in range(101):
                if k == j:
                    assert p == q
                u = (1+q)/4
                assert loss > min(2*(p-q), u-p)
                q = u
            total += 1
            print("dimension", s, "index", j, "density", p, "loss", loss)
    assert total == 10


if __name__ == "__main__":
    edge(20, 11)
    bounds()
    models()
    print("PASS")
