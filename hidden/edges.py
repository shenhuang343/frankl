"""Checks outside the score trees, with a separate logarithm implementation.

Only exact integers and fractions. This file also checks the examples and
the numerical comparison to the reported decimal in the paper.
"""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
from pathlib import Path
import runpy

ranges = runpy.run_path(str(Path(__file__).with_name("replay.py")))["ranges"]
B = F(".888628")
K = B + F(".5")
a = F(".4042")
alpha = F(701604297, 1735355000)
q = 1-alpha
g = F(".123628")*F("1.1316")
t = F(".26")
pmax = F(".473")


def test(cond, msg):
    if not cond:
        raise ValueError(msg)


@lru_cache(None)
def series(r):
    """Lower and upper bounds from ln(r) = 2 atanh((r-1)/(r+1))."""
    test(1 <= r <= 2, "log range")
    y = (r-1)/(r+1)
    total = 2*sum(y**j/j for j in range(1, 43, 2))
    return total, total+2*y**43/(43*(1-y*y))


@lru_cache(None)
def ln(x):
    x = F(x)
    test(x > 0, "log domain")
    if x < 1:
        l, u = ln(1/x)
        return -u, -l
    k = (x.numerator//x.denominator).bit_length()-1
    v = series(x/2**k)
    low, high = (a+k*b for a, b in zip(v, series(F(2))))
    grid = 10**19
    return F(int(low*grid), grid), F(int(high*grid)+1, grid)


def D(L):
    return tuple(t*x for x in ln((3*L+2)/5))


def target(m):
    if m >= 10**15:
        k = len(str(m))-1
        test(m == 10**k, "power of ten")
        lo, hi = (k*x for x in ln(10))
    else:
        lo, hi = ln(m)
    test(lo > 3, "example range")
    return alpha+D(lo)[0]/hi, alpha+D(hi)[1]/lo


def finite():
    x = F("3.13")
    slope = t*3/(3*x+2)
    test(D(x)[1] < slope*x and alpha+slope < pmax, "global tangent")
    x = F("3.7")
    test(D(x)[0] > t*3*x/(3*x+2), "decreasing frequency cap")
    test(ln(42)[0] > x and ranges[-1] == (42, None, 37000, 10**9, 0), "large root")
    for m in range(2, 24):
        d = int(m*pmax)
        n = 1+d*d//m
        test(m+n+comb(n, 2) > 2**n, "smallest subfamily")
    covered = []
    for first, last, start, stop, cap in ranges[:-1]:
        for m in range(first, last+1):
            covered.append(m)
            test(F(start, 10000) <= ln(m)[0] <= ln(m)[1] <= F(stop, 10000), "L band")
            # Take the floor only *after* enclosing the logarithms.
            test(int(m*target(m)[1]) <= m*F(cap, 10000), "frequency rounding")
    test(covered == list(range(24, 42)), "missing size")
    test(F(".4722209") < target(36)[0] < target(36)[1] < F(17, 36), "36")
    print("PASS small cardinalities and frequency caps")


def constants():
    rho = F(".000344")
    test(a*K/(K-rho) == alpha and 1-(1-a)*K/(K+rho) > alpha, "switches")
    test(ln(1/(1-pmax))[1] < F(".65"), "maximum entropy loss")
    test(g*max(pmax/a, 1/(1-a)) < F(".235"), "information")
    test(a/(2*(1-a)) < F(".34"), "top cost")
    loss = B+1-K*(pmax-alpha)/alpha-F(".235")
    test(loss*F(".30") > F(".42") and ln(2)[1] < F(".70"), "variance credit")
    L = F("3.17")
    test(q*(B+1+F(".34"))/K*F(".65")*L/(L-F(".65")) < 1, "lower bound on P")
    test(D(10**5)[1]+1 < 4 and (pmax-alpha)*4+1 < 4, "root upper endpoint")
    print("PASS entropy constants and pruning")


def tail():
    L = F(10**5)
    lo, hi = ln(L)
    test(F("11.5") < lo < hi < F("11.52"), "J at infinity cutoff")
    z0, z1 = F(".40428"), F(".40434")
    v = F(".595")
    b = F(".622")
    test(z0 < alpha-1/L and alpha+t*hi/L < z1 and 1-z1 > v, "P in tail")
    test(a < z0 and g*z1/a < F(".1401"), "thinning cost")
    test((4*z1*z1-3*z1+1)/(2*(1-z1)**2) < b, "moment scale")
    test(z1/(1-z1) < b*F(9, 8), "negative endpoint")
    z = z0/b
    eps = F(".005")
    A, E = F(".425"), F(".111")
    R, S = F("2.87"), F("1.50")
    test(E*L/(t*hi+1+eps) > 2000 and ln(A/eps)[1] < 5, "tilts")
    test(7 < ln(2000)[0] and ln(2000)[1] < 8, "large exponential")
    test(5*(t*hi+1)*(hi+5)/L < F(".004"), "normalizers")
    for r, M in [(A, R), (E, S)]:
        test(1+(r+F(".004"))/(b*b*v) <= M and b*M <= 3, "cost cap")
    negative = 7*z + (F(".1401")*ln(v)[0] - B*ln(R)[1] - ln(S)[1])/K
    test(L > F(".65") and negative > F("3.53"), "P below alpha")
    print("PASS P below alpha, normalized margin > 3.53")
    test(F(".6")+F(".4")/L < F(".60001") and z > t/alpha, "tail slope")
    lower = (z-t/alpha)*F("11.5") + z*(1-ln(alpha*z)[1]) - eps/alpha
    lower += (z*(B*ln(A)[0]+ln(E)[0]/2) - B*ln(R)[1]-ln(S)[1]
              + F(".1401")*ln(v)[0])/K - t*ln(F(".60001"))[1]/alpha
    test(lower > F(".024"), "tail tangent")
    print("PASS P at or above alpha, normalized margin > 0.024")


def examples():
    def display(x):
        d = 10**10
        y = int(x*d)
        return f"{y//d}.{y%d:010d}"

    for m in (100, 601, 1000, 10**6, 10**12, 10**100, 10**4200):
        l, r = target(m)
        test(display(l) == display(r), "uncertain decimal")
        print(f"m = {m if m<10**15 else '10^'+str(len(str(m))-1)}, bound > {display(l)}")
    test(D(ln(42)[0])[0] > F(40420, 347071), "comparison to previous bound")
    test(target(10**4200)[0] > F(".4045301879"), "reported comparison")


if __name__ == "__main__":
    finite()
    constants()
    tail()
    examples()
