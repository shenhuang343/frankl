"""Check both endpoint bounds and the conditional proportions in the construction.

Quadratic-field identities are checked before a rational approximation is made.
The subsequent sampling design uses exact rational arithmetic.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from runpy import run_path

ops = run_path(str(Path(__file__).with_name("integer_degree.py")))
sqrt = ops["square_root"]
ceil_units = ops["ceil_units"]
show = ops["show"]
frac = ops["fractional"]


def check(ok):
    if not ok:
        raise ArithmeticError("second rounding check failed")


def below(y, radicand, bits):
    """Return a strict rational lower approximation with error below 2^-bits."""
    m = 2**(bits+2)
    if isinstance(y, Q):
        value = y
    else:
        guard = max(0, abs(y.y.numerator).bit_length()-y.y.denominator.bit_length()+2)
        scale = m << guard
        l = isqrt(radicand*scale**2)
        value = y.x+y.y*Q(l+(y.y < 0), scale)
    p = Q(int(value*m)-1, m)
    check(p < y < p+Q(1, 2**bits))
    return p


def verify(k, design=False):
    r, D = k-1, 2**(k-1)-1
    a, h = divmod(D, r)
    d, b = a+1, r-h
    check(0 < h < r and 3 <= a and h <= a)
    n = D*D+4*k*a*d
    z = (sqrt(n)-D)/(2*k)
    x = a+z
    p = h*x/(r*x+b)
    K = r*x*x-Q(h*(h+1), k)+D+2*b*z
    m, q = (a+p)/k, d*p-h*(a+p)/k
    levels = [h*z, d-b*z]
    f = [frac(levels[0], h*a//k), frac(levels[1], d-b*d//k-1)]
    floors = [i-j for i, j in zip(levels, f)]
    check(b*levels[0]+h*levels[1] == h*d)
    check(b*q == (1-p)*levels[0] and (h+1)*q == p*levels[1])
    check(0 < q < m and K >= 2*D and 0 < p < 1)

    v = [i*(1-i) for i in f]
    zeta = [1-2*i for i in f]
    V = (1-p)*v[0]+p*v[1]
    g = zeta[1]-zeta[0]
    check(Q(1, 8*k*(k+1)) <= V <= Q(1, 4) and -2 <= g <= 2)
    mid = k*x+h
    U = a+p

    def old():
        B = [zeta[s]/(D+a+s) for s in (0, 1)]
        A = [v[s]/(D+a+s)-B[s]*levels[s] for s in (0, 1)]
        W = b*B[0]+(h+1)*B[1]
        C = A[1]-A[0]+(d-Q(h, k))*W
        vd = (1-p)*v[0]/(D+a)+p*v[1]/(D+d)
        check(-4 <= C <= 4)
        return U-vd/(K+C)

    def upper(F):
        check(D+Q(D, k) <= F <= D+a and F >= 4*d+2)
        H = [2*F-D-a-s+g for s in (0, 1)]
        B = [(H[s]*zeta[s]+zeta[0]*(a+s)+g*levels[s])/F**2 for s in (0, 1)]
        A = [H[s]*v[s]/F**2-B[s]*levels[s] for s in (0, 1)]
        W = b*B[0]+(h+1)*B[1]+(v[1]-v[0])/F**2
        C = A[1]-A[0]+(d-Q(h, k))*W+v[0]/(k*F**2)
        P = ((1-p)*H[0]*v[0]+p*H[1]*v[1]+(m-q)*v[0]+q*v[1])/F**2
        corrected = U-P/(K+C)
        unit = d*(2*r*x+2*h+W)-D*(2*x+1)+A[1]-A[0]
        bill = D*x*x+a*unit-A[0]
        profit = k*(2*x*mid-x*x+unit)-mid*mid-h*(1+W)+v[0]/F**2
        check(unit >= 5 and 2*r*x+2*h+W-unit >= 5)
        check(1+B[1]-B[0] >= (f[1]-f[0])*(f[1]-f[0])/F**2)
        check(-8 <= C <= 8 and profit == k*(K+C) and corrected*profit == k*bill)
        check(a < corrected < U)
        if F == D+Q(D, k):
            check(-4*V <= F*F*P-F*V <= 4*V)
            check(-16*V <= D*D*((U-corrected)*K-V/F) <= 16*V)
        return corrected, K+C

    first = old()
    left, slope = upper(D+Q(D, k))
    right, _ = upper(Q(D+a))
    check(left < first < U)
    z0 = Q(a, k)+Q(b+1, k*(k+1))
    theta = k*z-a
    check(0 < theta < 1 and z0-z == theta*(h+theta)/(a*k*(k+1)))
    rare = [s for s, width in enumerate([h, b]) if (z0*width).denominator == 1]
    check(len(rare) <= 1)
    if design:
        counts = [int(y.x) if not isinstance(y, Q) else int(y) for y in floors]
        check(counts == floors)
        share = below(left-a, n, 6*k)
        check(0 < p-share < 2*V/(D*K))
        allocation(k, D, a, h, share, counts, f, v, levels, V, rare,
                   K, p, slope, left)
    return first, left, right, a, rare


def allocation(k, D, a, h, p, floors, f, v, levels, V, rare,
               K, ideal, slope, target):
    """Check a rational design by its exact type proportions, without expanding the lift."""
    b, d = k-1-h, a+1
    c = [b, h]
    m = (a+p)/k
    q = d*p-h*m
    mu = [b*q/(1-p), (h+1)*q/p]
    point = [mu[s]-floors[s] for s in (0, 1)]
    check(all(0 < u < 1 for u in point))
    C = [[c[s]+int(s == j) for j in (0, 1)] for s in (0, 1)]
    pi = [1-p, p]
    sizes = [m-q, q]
    L = h*d-sum(c[s]*floors[s] for s in (0, 1))
    check(0 < L < k-1 and b*f[0]+h*f[1] == L)

    # Choose the class with larger weighted variance. Ties go to the lower class.
    main = int(c[1]*v[1] > c[0]*v[0])
    check(main not in rare)
    conditional = []
    energy = (D+Q(D, k))**2*K*(p-ideal)
    F = D+Q(D, k)
    for j in (0, 1):
        y = [mu[s] if j else a+s-mu[s] for s in (0, 1)]
        x = [point[s]*((floors[s]+1) if j else (a+s-floors[s]-1))/y[s] for s in (0, 1)]
        for s in (0, 1):
            check(sizes[j]*C[s][j] == pi[s]*y[s])
            check(0 < x[s] < 1)
        w = sum(C[s][j]*x[s] for s in (0, 1))-L
        check(0 < w < 1)
        if j in rare:
            check((j == 0 and Q(1, 2) < w < x[j]) or (j == 1 and x[j] < w < Q(1, 2)))
        split = [Q(0), Q(0)]
        if j == main:
            split[j] = Q(1)
        else:
            split[j] = x[j]*(1-x[j])/(w*(1-w))
            split[main] = 1-split[j]
        check(sum(split) == 1)
        check(all(-2 <= y <= 2 for y in split))
        cond = [[C[s][j]*x[s]+(o-w)*split[s] for s in (0, 1)] for o in (0, 1)]
        for o in (0, 1):
            check(sum(cond[o]) == L+o)
            for s in (0, 1):
                y0 = cond[o][s]
                check(0 <= y0 <= C[s][j])
                for z in {int(y0), -(-y0//1)}:
                    check(0 <= z <= C[s][j] and 0 <= L+o-z <= C[1-s][j])
        for s in (0, 1):
            check((1-w)*cond[0][s]+w*cond[1][s] == C[s][j]*x[s])
        conditional.append((w, x, split, cond))
        energy += sizes[j]*((1-w)*f[j]*f[j]+w*(1-f[j])*(1-f[j]))

    mean_square = 0
    for s in (0, 1):
        for z in (0, 1):
            point_mass = pi[s]*(point[s] if z else 1-point[s])
            actual = floors[s]+z
            e = z-f[s]
            check(actual-levels[s] == e)
            energy += point_mass*(2*F-D-a-s)*e*e
            residual = -(Q(a, k))*e
            for j in (0, 1):
                w, x, split, cond = conditional[j]
                J = actual if j else a+s-actual
                hit = (w*cond[1][s]/(C[s][j]*x[s]) if z else
                       w*(C[s][j]-cond[1][s])/(C[s][j]*(1-x[s])))
                check(0 <= hit <= 1)
                check(hit == w+w*(1-w)*split[s]*(z-x[s])/(C[s][j]*x[s]*(1-x[s])))
                residual += J*(hit-f[j])
            mean_square += point_mass*residual*residual
    check(energy == F**2*slope*(a+p-target))
    check(energy < 0 and mean_square <= k)


if __name__ == "__main__":
    rare_cases = []
    places = 15
    for k in range(5, 257):
        previous, left, right, a, rare = verify(k, design=k >= 16)
        if rare:
            rare_cases.append((k, rare[0]))
        if k <= 15:
            def rounded(y):
                return show(ceil_units(y, a, a+1, 10**places), places)
            print(k, rounded(previous), rounded(left), rounded(right),
                  "tie" if left == right else ("left" if left < right else "right"))
    print("bounds", 5, 256)
    print("rational allocations and exact energy", 16, 256)
    print("integral approximations", rare_cases)
