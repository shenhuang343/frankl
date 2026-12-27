"""Rational verification of the paired entropy and column certificate.

Needs only the standard library. All acceptance decisions use integers
or fractions, including the directed bounds on log and exp.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from pathlib import Path
from collections import Counter
import sys

PHI = Q(809, 500)
SCALE = 10**8
ONE = 1 << 104
BANDS = [
    (310, 430, 2, 12), (430, 490, 2, 12),
    (490, 530, 1, 12), (530, 568, 1, 12), (568, 623, 1, 12),
    (623, 734, 3, 12), (734, 832, 4, 12),
    (832, 922, 4, 11), (922, 1040, 4, 10)
]
POWERS = {1: [(1, Q(1, 8)), (2, Q(1, 8)), (3, Q(3, 4))],
          2: [(2, Q(1))], 3: [(3, Q(1))], 4: [(4, Q(1))]}


def require(ok, name):
    if not ok:
        raise ValueError(name)


def hyper(n, d):
    """2 atanh((n-d)/(n+d)) through degree 65, in units of 2^-104."""
    require(d <= n <= 2*d, "log range")
    a = (n-d)*ONE//(n+d)
    b = -((d-n)*ONE//(n+d))
    x, y = a, b
    ll = hh = 0
    for j in range(1, 66, 2):
        ll += (2*x)//j
        hh -= (-2*y)//j
        x = x*a*a//(ONE*ONE)
        y = -((-y*b*b)//(ONE*ONE))
    # 2*3^(-67)/(67*(1-1/9)) < 2^-104.
    return ll, hh+1


LOG2 = hyper(2, 1)


@lru_cache(50000)
def ln(x):
    x = Q(x)
    require(x > 0, "log domain")
    if x < 1:
        a, b = ln(1/x)
        return -b, -a
    n, d = x.numerator, x.denominator
    k = (n//d).bit_length()-1
    a, b = hyper(n, d << k)
    return Q(a+k*LOG2[0], ONE), Q(b+k*LOG2[1], ONE)


@lru_cache(50000)
def exponential(x):
    require(abs(x) <= 128, "exponential argument")
    if x < 0:
        a, b = exponential(-x)
        return Q((ONE*b.denominator)//b.numerator, ONE), Q(
            -((-ONE*a.denominator)//a.numerator), ONE)
    n, d = x.numerator, x.denominator
    t = max(0, (4*n//d).bit_length())
    d <<= t
    require(4*n <= d, "series range")
    u = v = ONE
    for i in range(25, 0, -1):
        u = ONE+n*u//(d*i)
        v = ONE-((-n*v)//(d*i))
    v += 1  # 2*(1/4)^26/26! < 2^-104
    for _ in range(t):
        u = u*u//ONE
        v = -((-v*v)//ONE)
    return Q(u, ONE), Q(v, ONE)


def entropy(parts, upper):
    require(min(parts) > 0 and sum(parts) == 1, "interior probabilities")
    return -sum(x*ln(x)[not upper] for x in parts)


def pair(p, q, k, u, d):
    """Use the single tangent at d for the upper frequency q."""
    v = 1-q
    if not d:
        require(u >= k*q, "crude diameter price")
        return
    require(Q(3, 10) <= p < q <= Q(46, 100), "pair range")
    require(q*v < d < q and u >= k*q*v, "tangent domain")
    z = v-d
    b = 1-2*v*v+z*z
    t = v*v-z*z
    l = PHI*v
    price = entropy([z*z, t, t, b], False)-l*entropy([z, d, d, q-d], True)
    price -= 2*(entropy([v*v, 1-v*v], True)-l*entropy([v, q], False))
    ab = ln(z*z*b/(t*t))
    cd = ln(d*d/(z*(q-d)))
    for x, j in [(q*v, 1), (q, 0)]:
        slope = 2*z*ab[j]+l*cd[j]
        require(price+slope*(x-d) >= q*v*(k*x-u), "pair tangent")


@lru_cache(None)
def weight(code, y):
    return sum(t*y**n for n, t in POWERS[code])


class Witness:
    def __init__(self, fields):
        require(len(fields) >= 20 and (len(fields)-20) % 3 == 0, "arity")
        band, left, right, dot = fields[:4]
        require(0 <= band < len(BANDS), "band")
        self.band = band
        l, r, self.code, self.ratio = BANDS[band]
        self.low, self.high = Q(l, 100), Q(r, 100)
        self.p, self.q = Q(left, 10**6), Q(right, 10**6)
        require(0 <= self.p < self.q <= Q(1, 2), "interval")
        self.d = Q(dot, 10**12)
        vals = [Q(y, SCALE) for y in fields[4:20]]
        self.score = vals[:4]
        self.clients = [vals[4:10], vals[10:]]
        require(min(self.score[1:]) >= 0, "score signs")
        for client in self.clients:
            require(min(client[2:5]) >= 0, "row multipliers")
        self.powers = []
        for i in range(20, len(fields), 3):
            j, t, b = fields[i:i+3]
            require(2 <= j <= 200 and b > 0 and t >= 0, "test power")
            self.powers.append((j, Q(t, 1000), Q(b, SCALE)))

    def outer(self):
        c, a, k, u = self.score
        p, q = self.p, self.q
        pair(p, q, k, u, self.d)
        width = q-p
        db = self.clients[1][1]-self.clients[0][1]
        charge = max(0, -width*((a+k)*width+db)/4)
        m, n = self.low, self.high
        mid = (m+n)/2
        low, high = 1/weight(self.code, 1-p), 1/weight(self.code, Q(1, 2))
        worst = 10**9
        for x, data in zip([p, q], self.clients):
            A, B, C, T, E, Z = data
            slope = PHI*(1-x)-1
            left = 1+c+a*x*(2-x)-k*x*x-u*x-A-B*x-charge
            left -= sum(b*t*t for _, t, b in self.powers)
            # With a positive slope, use four tangents for ln Q.
            count = 4 if slope > 0 else 1
            for j in range(count):
                x0 = low+(high-low)*j/count
                x1 = low+(high-low)*(j+1)/count
                center = (x0+x1)/2
                for scale in (x0, x1):
                    log_q = ln(scale)[0] if slope <= 0 else (
                        ln(center)[1]+(scale-center)/center)
                    for L in (m, n):
                        # A tangent and a chord for exp(-L).
                        coef = E-C/2-T*(1-Q(1, self.ratio))
                        tangent = min(z*(1+mid-L) for z in exponential(-mid))
                        right = Z-T/self.ratio+coef*(
                            exponential(-L)[1] if coef >= 0 else tangent)
                        worst = min(worst, left+slope*(L-log_q)-scale*right)
        require(worst > 0, "outer gap")
        return worst

    def rows(self, x, data):
        """Chord error via a one-sided bound on the second derivative."""
        c, a, k, u = self.score
        A, B, C, T, E, Z = data
        v = 1-x
        l = PHI*v
        # Polynomial part in y = 1-s, omitting the affine terms.
        t = 2*v*k-u
        raw = [(0, t-A-B), (1, B-2*t), (2, t)]
        raw.extend((j, -2*b*h) for j, h, b in self.powers)
        poly = Counter()
        for j, w in POWERS[self.code]:
            for power, b in raw:
                poly[j+power] += b*w
        bend = [(j-2, j*(j-1)*b) for j, b in poly.items() if j >= 2 and b]
        f2 = [(j-2, j*(j-1)*b) for j, b in POWERS[self.code] if j >= 2]

        def point(y):
            F = weight(self.code, y)
            g = c+a*(1-y)-k*(1-y)**2+sum(
                b*y**j for j, _, b in self.powers)
            ef = exponential(g)[1]
            base = ef+sum(b*y**j for j, b in poly.items())
            base += C*(y-Q(1, 2))-Z+max(0, T-E*y)
            total = base + l*F*ln(F)[1] if F else base
            require(total < 0, "row test at point")
            return total, base, ef

        leaves = 0
        worst = 1
        def visit(a, b, pa, pb, dep):
            nonlocal leaves, worst
            require(dep < 35, "row subdivision")
            d = (b-a)**2
            # g(y)+k*y^2 is convex.
            high = max(pa[2], pb[2])*exponential(k*d/4)[1]
            low = -2*k*high+sum(
                z*(a if z > 0 else b)**j for j, z in bend)
            endpoint = pb[0]
            if a:
                low += l*min(0, 1+ln(weight(self.code, a))[0])*sum(
                    z*b**j for j, z in f2)
            else:
                # Drop the entire nonpositive F ln F on this interval.
                endpoint = pb[1]
            upper = max(pa[0], endpoint)-min(0, low)*d/8
            if upper < 0:
                leaves += 1
                worst = min(worst, -upper)
            else:
                mid = (a+b)/2
                pm = point(mid)
                visit(a, mid, pa, pm, dep+1)
                visit(mid, b, pm, pb, dep+1)
        visit(Q(0), Q(1), point(Q(0)), point(Q(1)), 0)
        return leaves, worst


def parse(lines):
    for line in lines:
        yield Witness(list(map(int, line.split())))


def verify(lines, show=False):
    last = [0]*len(BANDS)
    counts = Counter()
    row_count = comparisons = 0
    gap = row_gap = Q(10**6)
    for obj in parse(lines):
        require(obj.p == last[obj.band], "frequency gap or overlap")
        last[obj.band] = obj.q
        counts[obj.band] += 1
        comparisons += int(obj.d != 0)
        gap = min(gap, obj.outer())
        for p, data in zip([obj.p, obj.q], obj.clients):
            n, slack = obj.rows(p, data)
            row_count += n
            row_gap = min(row_gap, slack)
    require(set(last) == {Q(1, 2)}, "missing right endpoints")
    if show:
        print("PASS", sum(counts.values()), "frequency intervals in bands",
              [counts[i] for i in range(len(BANDS))])
        print("PASS", comparisons, "tangent prices,",
              sum(counts.values())-comparisons, "direct prices")
        print("PASS", row_count, "closed row intervals")
        print("Outer gap >", int(gap*10**9)-1, "e-9")
        print("Row slack >", int(row_gap*10**15)-1, "e-15")


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).with_name("witnesses.txt")
    with path.open(encoding="ascii") as data:
        verify(data, True)
