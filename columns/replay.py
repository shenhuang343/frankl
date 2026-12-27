"""Verify every band and every trial in the all-size column estimate.

Integer fractions throughout. The only shared code is elementary-function
enclosure from the finite column project. See calculation.md.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
import runpy
import sys

HERE = Path(__file__).resolve().parent
arithmetic = runpy.run_path(str(HERE.parent / "dozen" / "replay.py"))
log_bounds = arithmetic["ln"]
exp_bounds = arithmetic["exponential"]
B = Q(".888628")
K = B+Q(1, 2)
a = Q(".4042")
z0 = Q(".123628")*Q("1.1316")
alpha = Q(701604297, 1735355000)
split = Q(".4043")
half = Q(1, 2)


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def gamma(x):
    return K*max((x-alpha)/alpha, (x-alpha)/(1-alpha))


def w(x):
    return max(0, a-x)/(2*(1-a))


def z(x):
    return z0*max(x/a, (1-x)/(1-a))


def cap_numerator(x):
    return Q(".262")*log_bounds(1+x*x/(2*x+40))[1]


class Band:
    def __init__(self, data):
        k, l, h, b, e = data
        self.k = k
        self.l, self.h = Q(l, 1000), Q(h, 1000)
        self.b, self.e = Q(b, 10**12), Q(e, 10**16)
        require(k in (3, 4), "power")
        require(Q("10.39") <= self.l < self.h <= 100000, "size bounds")
        require(exp_bounds(-min(self.l, 38))[1] <= self.e <= Q(".000031"), "epsilon")
        upper = Q(".4301") if self.l < 12 else alpha+cap_numerator(self.l)/self.l
        require(upper <= self.b <= Q(".4301"), "frequency cap")
        self.t = 1-half/(1-self.b)
        self.q1 = 2/((1-self.e)*(1-self.b)**(k-1))
        require(1 < self.q1 and log_bounds(self.q1)[1] < self.l, "scale ceiling")


def check_bands(data):
    bands = [Band(x) for x in data]
    require(len(bands) >= 4, "bands")
    for group in (bands[:2], bands[2:]):
        edge = Q("10.39")
        for r in group:
            require(r.l == edge, "gap in sizes")
            edge = r.h
        require(edge == 100000, "size endpoint")
    for r in bands[2:]:
        require(any(m.l <= r.l < r.h <= m.h and m.k == r.k for m in bands[:2]),
                "incompatible powers")
    return bands


class Trial:
    def __init__(self, data, bands):
        require(len(data) >= 15 and (len(data)-15) % 4 == 0, "arity")
        self.band = data[0]
        require(0 <= self.band < len(bands), "band number")
        self.r = bands[self.band]
        self.p, self.q = p, q = tuple(Q(x, 10**12) for x in data[1:3])
        require(0 <= p < q <= Q(".431"), "interval")
        self.q0 = 1/((1-p)**self.r.k*(1-self.r.t+4*self.r.e))
        require(1 < self.q0 <= self.r.q1, "scale floor")
        c, u, k, d, v, t, A, D, C, T, E, Z = (Q(x, 10**10) for x in data[3:15])
        require(min(u, k, v-2*t, t) >= 0, "scores")
        require(min(C, T, E) >= 0, "prices")
        self.scores = ((c, u, k), (d, v, t))
        self.A, self.D, self.C, self.T, self.E, self.Z = A, D, C, T, E, Z
        self.eta = 1+B+w(q)-gamma(q)-z(q)
        require(self.eta > 0, "log sign")
        if p >= Q(".4"):
            self.co = Q(1)
            self.free = lambda x: x*(1+x)/2
        elif p >= Q(".34"):
            require(q <= Q(".4"), "distance range")
            self.co = Q(".95")+q/10
            self.free = lambda x: Q(".45")*x*x+Q(".525")*x
        else:
            self.co = 2-3*p
            self.free = lambda x: 2*x*x
        self.terms = []
        for i in range(15, len(data), 4):
            h, j, left, right = data[i:i+4]
            require(0 < h < 100 and j in (1, 2) and min(left, right) >= 0, "penalty")
            self.terms.append((Q(h, 100), j, Q(left, 10**10), Q(right, 10**10)))
        self.sq = B*k*self.co+t*(self.co+1)/2
        self.sq += sum(2*(B*l+r) for _, j, l, r in self.terms if j == 2)

    def gap(self):
        (c, u, k), (d, v, t) = self.scores
        r = self.r
        smallest = Q(10**6)
        for x in (self.p, self.q):
            f = self.free(x)
            g = 1+B+B*(c+u*x*(2-x)-k*f)+d+(v*x*(3-x)-t*f)/2
            g -= sum((B*l+r1)*(2*x*x-4*h*x+h*h)
                     for h, j, l, r1 in self.terms if j == 2)
            g -= self.A+self.D*x
            m = gamma(x)
            g -= m*(r.h if m > 0 else r.l)
            a1 = m-w(x)
            g += a1*(log_bounds(self.q0)[0] if a1 >= 0 else log_bounds(r.q1)[1])
            charge = self.Z+r.e*self.E-self.T*r.t
            g -= max(self.q0*charge, r.q1*charge)
            smallest = min(smallest, g)
        require(smallest > 0, "outer gap")
        return smallest

    def rows(self):
        u = self.r.k
        # Work in s. Break at all penalty knots and their halves.
        points = {Q(0), Q(1)}
        for h, j, _, _ in self.terms:
            points.add(h)
            if j == 1:
                points.add(h/2)
        points = sorted(points)
        least = Q(1)
        count = 0
        eta = self.eta
        # At y = 1-s, d²(y^u log(y^u)) >= -u²(u-1).
        ln_floor = -eta*u*u*(u-1)

        @lru_cache(None)
        def at(s):
            y = 1-s
            F = y**u
            g = [c+a*s-k*s*s for c, a, k in self.scores]
            poly = self.sq*s*s-self.A-self.D*s
            for h, j, l, r in self.terms:
                x = max(0, s-h)**j
                g[0] -= l*x
                g[1] -= r*x
                if j == 1:
                    poly += (B*l+r)*max(0, 2*s-h)
            e0, e1 = exp_bounds(g[0])[1], exp_bounds(g[1])[1]
            res = B*e0+e1+F*poly-self.C*(s-half)-self.Z+max(0, self.T-self.E*y)
            if y:
                res += F*eta*u*log_bounds(y)[1]
            require(res < 0, "row value")
            return res, e0, e1

        def piece(lo, hi):
            nonlocal count, least
            # Polynomial excluding affine prices, in y.
            slope = -self.D
            constant = -self.A
            k0, k1 = self.scores[0][2], self.scores[1][2]
            for h, j, l, r in self.terms:
                if j == 1 and lo >= h/2:
                    slope += 2*(B*l+r)
                    constant -= h*(B*l+r)
                if j == 2 and lo >= h:
                    k0 += l
                    k1 += r
            poly = (constant+slope+self.sq, -slope-2*self.sq, self.sq)
            bend = [(u+i-2, (u+i)*(u+i-1)*b) for i, b in enumerate(poly)]
            stack = [(lo, hi, 0)]
            while stack:
                a0, a1, depth = stack.pop()
                require(depth < 43, "subdivision")
                w2 = (a1-a0)**2
                l, r = at(a0), at(a1)
                low = ln_floor+sum(val*(1-(a1 if val >= 0 else a0))**i for i, val in bend)
                low -= 2*B*k0*max(l[1], r[1])*exp_bounds(k0*w2/4)[1]
                low -= 2*k1*max(l[2], r[2])*exp_bounds(k1*w2/4)[1]
                upper = max(l[0], r[0])-min(0, low)*w2/8
                if upper < 0:
                    count += 1
                    least = min(least, -upper)
                else:
                    mid = (a0+a1)/2
                    stack.extend(((a0, mid, depth+1), (mid, a1, depth+1)))

        for l, r in zip(points[:-1], points[1:]):
            piece(l, r)
        at.cache_clear()
        return count, least


def read(path):
    return [list(map(int, x.split())) for x in Path(path).read_text("ascii").splitlines()]


def verify(sizes, trials):
    bands = check_bands(sizes)
    final = [0, 0]+[split]*(len(bands)-2)
    gap = row_gap = Q(1)
    count = 0
    for data in trials:
        t = Trial(data, bands)
        i = t.band
        require(t.p == final[i], "frequency coverage")
        final[i] = t.q
        gap = min(gap, t.gap())
        n, d = t.rows()
        count += n
        row_gap = min(row_gap, d)
    require(final[:2] == [split, split], "lower frequencies")
    for x, r in zip(final[2:], bands[2:]):
        require(x >= r.b+5*r.e, "upper frequencies")
    print("PASS", len(bands)-2, "size intervals and two shared lower ranges")
    print("PASS", len(trials), "frequency intervals and", count, "closed row intervals")
    print("After normalization the outer gap exceeds", int(gap*10**8)-1, "e-8")
    print("Row slack exceeds", int(row_gap*10**14)-1, "e-14")


if __name__ == "__main__":
    verify(read(sys.argv[1] if len(sys.argv) > 1 else HERE/"bands.txt"),
           read(sys.argv[2] if len(sys.argv) > 2 else HERE/"cert.txt"))
