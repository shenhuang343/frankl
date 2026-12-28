"""Exact arithmetic for the corrected sufficient average and finite lower examples."""
from fractions import Fraction as Q
from functools import total_ordering
from math import gcd, isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("integral degree check failed")


def square_root(n):
    """The positive square root of an integer, with exact field operations."""
    s = isqrt(n)
    if s*s == n:
        return Q(s)

    @total_ordering
    class Element:
        # x + y sqrt(n)
        def __init__(self, x, y=0):
            self.x, self.y = Q(x), Q(y)

        def __neg__(self):
            return Element(-self.x, -self.y)

        def __add__(self, other):
            z = convert(other)
            return Element(self.x+z.x, self.y+z.y)

        __radd__ = __add__

        def __sub__(self, other):
            return self + (-other)

        def __rsub__(self, other):
            return -self + other

        def __mul__(self, other):
            z = convert(other)
            return Element(self.x*z.x+n*self.y*z.y, self.x*z.y+self.y*z.x)

        __rmul__ = __mul__

        def __truediv__(self, other):
            z = convert(other)
            norm = z.x*z.x-n*z.y*z.y
            return self * Element(z.x/norm, -z.y/norm)

        def __rtruediv__(self, other):
            return convert(other) / self

        def __eq__(self, other):
            z = self-other
            return z.x == z.y == 0

        def __lt__(self, other):
            z = self-other
            if z.y == 0:
                return z.x < 0
            if z.y > 0:
                return z.x < 0 and z.x*z.x > n*z.y*z.y
            return z.x <= 0 or z.x*z.x < n*z.y*z.y

    def convert(v):
        return v if isinstance(v, Element) else Element(v)

    return Element(0, 1)


def ceil_units(x, lower, upper, units):
    """Smallest integer n with x <= n/units."""
    y = x*units
    lo, hi = lower*units-1, upper*units
    require(lo < y <= hi)
    while lo+1 < hi:
        m = (lo+hi)//2
        if y > m:
            lo = m
        else:
            hi = m
    require(hi-1 < y <= hi)
    return hi


def fractional(x, guess):
    floor = guess if x < guess+1 else guess+1
    require(floor <= x < floor+1)
    return x-floor


def threshold(k):
    """Check identities in the positive embedding of the quadratic field."""
    require(k >= 5)
    r, D = k-1, 2**(k-1)-1
    a, h = divmod(D, r)
    b, d = r-h, a+1
    z = (square_root(D*D+4*k*a*d)-D)/(2*k)
    require(a < k*z < d and k*z*z+D*z == a*d)
    x = a+z
    share = h*x/(r*x+b)
    K = r*x*x-Q(h*(h+1), k)+D+2*b*z
    levels = [h*z, d-b*z]
    q = d*share-h*(a+share)/k
    require(b*q == (1-share)*levels[0] and (h+1)*q == share*levels[1])
    f = [fractional(levels[0], h*a//k), fractional(levels[1], d-b*d//k-1)]
    var = [w*(1-w) for w in f]
    v = (1-share)*var[0]+share*var[1]
    vd = (1-share)*var[0]/(D+a)+share*var[1]/(D+d)
    B = [(1-2*w)/(D+a+i) for i, w in enumerate(f)]
    A = [w/(D+a+i)-B[i]*levels[i] for i, w in enumerate(var)]
    W = b*B[0]+(h+1)*B[1]
    C = A[1]-A[0]+(d-Q(h, k))*W
    original = a+share
    new = original-vd/(K+C)
    require(0 < v <= Q(1, 4) and v/(D+d) <= vd <= v/(D+a))
    require(-4 <= C <= 4 and K > 4 and a < new < original < Q(D, r))

    # Cross-check the sufficient ratio as defined in Lean.
    mid = k*x+h
    for i in [0, 1]:
        require(levels[i] == (D+a+i)*(x+i)-(a+i)*mid)
    unit = d*(2*r*x+2*h+W)-D*(2*x+1)+A[1]-A[0]
    bill = D*x*x+a*unit-A[0]
    profit = k*(2*x*mid-x*x+unit)-mid*mid-h*(1+W)
    require(profit == k*(K+C) and k*bill == new*profit)
    require(unit >= 4 and 2*r*x+2*h+W-unit >= 4 and 1+B[1] >= B[0])
    require(x >= Q(18, 5) and D+a >= 18)
    return original, new


def show(n, places):
    v, r = divmod(n, 10**places)
    return f"{v}.{r:0{places}d}"


def deal(k, n, m):
    """Balance first by degree and then by number of incident type-one edges."""
    a, h = divmod(2**(k-1)-1, k-1)
    high = k*m-a*n
    ones = (a+1)*high-h*m
    require(0 < high < n and 0 < ones < m)
    system = []
    for theta, total in enumerate([m-ones, ones]):
        block = [[] for _ in range(total)]
        start = 0
        for s, (base, size) in enumerate([(0, n-high), (n-high, high)]):
            width = h+theta if s else k-h-theta
            quota, rem = divmod(ones*(h+1 if s else k-h-1), size)
            for tag, first, count in [(1, base+size-rem, rem), (0, base, size-rem)]:
                if count == 0:
                    continue
                t = quota+tag
                times = t if theta else a+s-t
                require(0 <= times <= a+s)
                for j in range(times):
                    step = 2*j+6
                    while gcd(step, count) > 1:
                        step += 1
                    for i in range(count):
                        block[(start+i) % total].append(first+(step*i+j*j+2*theta) % count)
                    start = (start+count) % total
            require(start == 0)
            require(all(len(e) == (k if s else width) for e in block))
            if not s:
                # Put the remaining high-count positions at the other end.
                block.reverse()
        system.extend(block)
    return system


def step(edges, y):
    """Adjacency times the vector, with multiplicities and possible repeated labels."""
    v = [0]*len(y)
    for edge in edges:
        total = sum(y[i] for i in edge)
        for i in edge:
            v[i] += total-y[i]
    return v


def test(k, n, m, cap=300):
    edges = deal(k, n, m)
    require(len(edges) == m and all(len(e) == k for e in edges))
    degrees = [0]*n
    for e in edges:
        for i in e:
            require(0 <= i < n)
            degrees[i] += 1
    D = 2**(k-1)-1
    a = D//(k-1)
    require(set(degrees) == {a, a+1})
    y = degrees
    for r in range(cap):
        v = step(edges, y)
        gap = min(D*v0-v1 for v0, v1 in zip(y, v))
        if gap > 0:
            require(min(y) > 0)
            return r, gap, max(y)
        y = [v1+(a+1)*v0 for v0, v1 in zip(y, v)]
    raise ArithmeticError("no strict margin by the iteration limit")


if __name__ == "__main__":
    examples = [(4, 574, 325), (5, 1298, 961), (6, 6308, 6497),
                (7, 11251, 16843), (8, 30449, 69032)]
    bounds = {4: (Q(34, 15), Q(34, 15))}
    for k in range(5, 257):
        bounds[k] = threshold(k)
    print("quadratic arithmetic", 5, 256)
    digits = 12
    units = 10**digits
    for k, n, m in examples:
        r, gap, maximum = test(k, n, m, cap=60)
        lower = Q(k*m, n)
        first, second = bounds[k]
        require(lower < second <= first)
        a = (2**(k-1)-1)//(k-1)
        print("system", k, n, m, lower, show(int(units*lower), digits),
              show(ceil_units(second, a, a+1, units), digits),
              show(ceil_units(first, a, a+1, units), digits))
        require(gap > 0)
        print("strict", k, r, gap, maximum)
