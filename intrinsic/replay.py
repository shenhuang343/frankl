"""Read four binary proof trees with a small arbitrary-integer verifier.

The producer chooses only splits and values of R. All estimates are recomputed,
including the range of c and u at every leaf. No transcendental library calls.
"""
from functools import lru_cache
from math import comb, isqrt
import sys

unit = 10**12                       # encoding of the tree
N = 10**24                          # internal scale
convert = N // unit


def require(test, detail):
    if not test:
        raise ValueError(detail)


def up(n, d=N):
    return -(-n // d)


def small(n, d):
    """Log(n/d), 1 <= n/d <= 2. Expand -log(1-y) through degree 90."""
    require(d <= n <= 2*d, "log range")
    l, h = (n-d)*N//n, up((n-d)*N, n)
    a = b = 0
    for k in range(90, 0, -1):
        a = l*(a+N//k)//N
        b = up(h*(b+up(N, k)))
    # Remaining sum <= (1/2)^90 / 91 < 1/N.
    return a, b+1


two = small(2, 1)


@lru_cache(None)
def log(n, d):
    require(n >= d > 0, "negative logarithm")
    shift = (n//d).bit_length()-1
    a, b = small(n, d << shift)
    return a+shift*two[0], b+shift*two[1]


@lru_cache(None)
def H(v):
    u = N-v
    l, h = log(N, v)
    a, b = log(N, u)
    return (v*l+u*a)//N, up(v*h+u*b)


tilts = [25, 18, 31, 22, 27, 15, 35, 20, 40, 24, 28, 26, 29, 21, 23, 16, 17,
         19, 14, 13, 12, 11, 33, 38, 45]


@lru_cache(None)
def coefficients(a, b, s):
    q, Q = N-b, N-a
    den = N**(s-1)
    lo, hi = q**s//den, up(Q**s, den)
    require(2*hi < N, "entropy monotonicity")
    bmax = min(N, max(up(s*N*log(N, N-hi)[1], log(N, b)[0]),
                      up(N*H(hi)[1], H(a)[0])))
    # Direct binomial sum for T_s, with no recurrence for the exponents.
    T = up(sum(comb(s, j)*Q**(2*s-2*j)*(q*b)**(j-2)*N
               for j in range(2, s+1)), N**(2*s-4))
    arr = []
    for j in tilts:
        tl, tr = log(j, 10)
        mean = (N-hi)*tl//N-log(10*N+(j-10)*b, 10*N)[1]
        arr.append((mean, tr, up(tr*(min(s*b, N)-N+hi))))
    sharp = 0
    if s == 2 or (s == 3 and 3*q*q >= N*N):
        sharp = max(0, min((log(N, b)[0]-s*log(N, N-hi)[1])*N*N//(Q*Q),
                           (H(a)[0]-H(hi)[1])*N*N//(b*q)))
    return (H(lo)[0]-H(b)[1], N-bmax, sharp, T, q**(2*s), arr)


def B(a, r, w):
    # w is an exact upper bound on the extra variance in units N^2
    return (a+r+(-isqrt((a-r)**2+w)-1))//2 if w else min(a, r)


def verify(a, b, l, h, R, mode):
    q, Q = N-b, N-a
    x = N-2*a
    F = a*Q*log(Q, a)[0]//(x*N)
    # h(b) - h((1-b)^2) + b(1-b) log((1-b)/b).
    D = H(b)[1]-H(q*q//N)[0]+up(b*q*log(q, b)[1], N*N)
    t = log(2*N-b, q)[1]
    Z = (N-2*b)**2
    saving = sum(((Z+4*l*N)**j-Z**j)//(2*j*(2*j-1)*N**(2*j-1))
                 for j in (1, 2, 3))
    _, gain, sharp, T, _, tangents = coefficients(a, b, 2)
    require(T == N, "pair variance")
    e = B(0, R-D, up((h*t)**2, N*N))
    v2 = (a*Q)**2+(l*N)**2
    e = max(e, min(2*v2//N**3, R*v2//(N*b)**2)-D)
    for A, t0, end in tangents:
        e = max(e, min(A, R-end)-D, B(A, R, up((h*t0)**2, N*N))-D)
    e += max(gain*saving, l*sharp)//N
    if R>D and 8*(R-D)*gain*N >= t*t*h:
        e = max(e, 0)
    full = up(7000*b*b-5330*N*b+1530*N*N, 1000*N)
    w = b-38196*N//100000
    ham = min(full, b+up(w*N+48*w*w, 3*N))
    lam = [full, ham, up(N, 6), N//50][mode]
    extra = [0, 0, R, up(3*R, 2)][mode]
    y = a if e >= 0 else b
    require(2*y < N, "singular division")
    v = (a*F+(y*e*N)//(N-2*y)-R*lam)//N
    require(v > 0, "nonpositive slope")
    pi = 0
    for s in range(3, 23):
        if (s-2)*v >= up(x, 2)+e+two[1]+extra:
            return s
        floor, gain, sharp, T, qpow, tangents = coefficients(a, b, s)
        if mode:
            A = T*h*h*N**(2*s-3)
            pi = min(up(N*A, A+qpow), b+up(q*pi))
            if s == 3:
                numerator = b*q*(2*Q*Q+3*N*(3*b-N))-2*l*l*N*N
                pi = min(pi, max(0, up(b*numerator, N*N*q*(4*a-N))))
        required = e+up((x-(s-2)*a)*F)-floor-max(saving*gain, sharp*l)//N
        required += up(extra*pi)
        required += (s-2)*up(R*lam-y*e*N//(N-2*y))
        if required <= 0:
            continue
        target = required+up(R*pi)
        success = any(A >= target and (R-end >= target or
                      B(A, R, up(T*(t0*h)**2, N**3)) >= target)
                      for A, t0, end in tangents)
        require(success, (a, b, l, h, R, mode, s, target))
    raise ValueError("unproved tail")


def walk(lines, a, b, l, h, flag, depth=0):
    require(depth <= 50, "bad depth")
    tag = next(lines).strip()
    if tag == "u":
        m = (l+h)//2
        require(l < m < h, "bad u split")
        one = walk(lines, a, b, l, m, flag, depth+1)
        other = walk(lines, a, b, m, h, flag, depth+1)
    elif tag == "c":
        m = (a+b)//2
        require(a < m < b, "bad c split")
        one = walk(lines, a, m, l, h, flag, depth+1)
        other = walk(lines, m, b, l, h, flag, depth+1)
    else:
        r = int(tag)
        require(0 < r < unit, "bad R")
        tail = verify(*(v*convert for v in (a, b, l, h, r)), flag)
        return 1, tail
    return one[0]+other[0], max(one[1], other[1])


if __name__ == "__main__":
    with open(sys.argv[1], "r", encoding="ascii") as stream:
        for mode, title in enumerate(("Full", "Hamming", "Log", "3/2")):
            count, last = walk(stream, 38196*unit//100000, unit//2, 0, unit//4, mode)
            print(f"{title}: {count} leaves, largest tail start {last}")
        require(next(stream, None) is None, "trailing data")
    print("PASS")
