"""Checks analytic endpoints and the mixed derivative polynomial.

Recover the Bernstein coefficients from values on a rectangular grid.
This script uses neither the two row checkers nor their log routines.
"""
from fractions import Fraction as Q
from math import comb


def need(ok):
    if not ok:
        raise ValueError("sign or endpoint check")


def bernstein(row):
    # Successive differences at i/n give the Newton coefficients.
    n = len(row)-1
    monomial = [0]*(n+1)
    basis = [Q(1)]
    for j in range(n+1):
        for i, b in enumerate(basis):
            monomial[i] += row[0]*b
        if j == n:
            break
        row = [u-v for u, v in zip(row[1:], row)]
        basis = [(n*a-j*b)/(j+1) for a, b in
                 zip([Q(0)]+basis, basis+[Q(0)])]
    # z^i = sum_{k=i}^n binom(k,i)/binom(n,i) B_{n,k}(z).
    return [sum(monomial[i]*comb(k, i)/comb(n, i) for i in range(k+1))
            for k in range(n+1)]


def mixed(p, t):
    v = 1-p
    d = p*v+t*p*p
    z = v-d
    m = z*(p-d)
    b = 1-2*v*v+z*z
    need(z*b-(2*v-d)**2*(p-d) == p*p*t*(2-4*p+p*p*(1-t)))
    renorm = b*(2*v-d)
    der = -4*renorm+4*z*(2*v-z)*(2*v-d)+8*z*b
    num = Q(809, 500)*v*(v-p)*d*d-Q(191, 1000)*(d-p*v)*(d*d+m)
    return num*renorm-d*d*m*der


def coefficients():
    # Degree at most 12 in p and 6 in t by inspection.
    points = [[mixed(Q(3, 10)+Q(4*i, 25*12), Q(j, 6)) for j in range(7)]
              for i in range(13)]
    rows = [bernstein(x) for x in points]
    mat = [bernstein(list(x)) for x in zip(*rows)]
    need(min(map(min, mat)) > 0)
    for p, t in [(Q(1, 7), Q(2, 3)), (Q(13, 21), Q(1, 4)), (Q(9, 10), Q(7, 8))]:
        h = sum(c*comb(12, i)*p**i*(1-p)**(12-i)*comb(6, j)*t**j*(1-t)**(6-j)
                for j, r in enumerate(mat) for i, c in enumerate(r))
        need(h == mixed(Q(3, 10)+Q(4, 25)*p, t))
    print("PASS 91 positive Bernstein coefficients, least", min(map(min, mat)))


def checks():
    for m in range(2, 23):
        n = 1+((m-1)//2)**2//m
        need(m+n+comb(n, 2) > 2**n)
    need(5 > (2*Q(809, 500)-1)**2)
    for n, k in [(23, 310), (4096, 832), (10000, 922), (32768, 1040)]:
        x = Q(k, 100)
        y = Q(1)
        s = y
        for j in range(1, 75):
            y = y*x/j
            s += y
        if n == 23:
            need(s+(x*y/75)/(1-x/76) < n)
        else:
            need(s > n)
    print("PASS small sizes, golden ratio and log cutoffs")


if __name__ == "__main__":
    checks()
    coefficients()
