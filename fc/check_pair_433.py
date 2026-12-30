"""Independent rational bounds used in the 433/512 proof."""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")


def quadratic(a, b, f):
    c, y, z = map(f, [F(0), F(1), F(2)])
    u = (z-2*y+c)/2
    v = y-c-u
    pts = [a, b]
    if u > 0 and a <= -v/(2*u) <= b:
        pts.append(-v/(2*u))
    value = min(f(x) for x in pts)
    assert value >= 0, (a, b, f(a), f(b), value)
    return value


def lower(x, steps=9):
    # Fold the residual argument into [0, 1/2] at each iteration.
    s = F(0)
    for i in range(steps):
        x = min(x, 1-x)
        s += x/(1 << i)
        x *= 2
    x = min(x, 1-x)
    return s + min(2*x, 1-x)/(1 << steps)


def profile(a, b, slope, offset):
    # Include all folds and both changes in the final lower bound.
    n = 6 << 9
    pts = {a, b}
    pts.update(F(i, n) for i in range(int(a*n)+1, int(b*n)+1))
    assert all(lower(x) >= slope*x+offset for x in pts), (a, b, slope, offset)
    return len(pts)


z0 = F(0)
delta = F(79, 512)
flat = F(95, 512)
small = F(41, 256)
limit = F(39, 250)
cheap = F(45, 256)
# Each tuple ends with the slope and intercept of a boundary lower bound.
start = [(z0, F(1, 32), 5, 0),
         (F(1, 32), F(3, 64), 4, F(1, 32)),
         (F(3, 64), F(7, 128), 3, F(5, 64)),
         (F(7, 128), F(15, 256), 2, F(17, 128)),
         (F(15, 256), F(1, 16), 0, F(1, 4)),
         (F(1, 16), F(1, 8), 2, F(1, 8)),
         (F(1, 8), F(1, 6), 3, 0),
         (F(1, 6), flat, 0, F(1, 2))]
late = [(F(17, 128), F(9, 64), 3, F(1, 64)),
        (F(9, 64), F(39, 256), F(8, 3), F(1, 16)),
        (F(39, 256), delta, 1, F(81, 256))]
extra = [(z0, 2*delta, 2, 0), (z0, F(1, 6), 3, 0),
         (F(1, 6), F(23, 100), 0, F(1, 2)),
         (z0, F(1, 12), 4, 0), (F(1, 12), F(1, 8), 1, F(1, 4)),
         (F(15, 128), F(1, 8), -1, F(1, 2)),
         (F(1, 8), F(17, 128), 5, -F(1, 4)),
         (F(7, 48), limit, 1, F(5, 16)),
         (F(59, 320), flat, -2, F(7, 8)),
         (F(1, 128), F(3, 64), 4, F(1, 48)),
         (z0, F(1, 96), 7, 0),
         (F(1, 4), F(13, 48), 4, -F(1, 2))]


def side():
    def margin(floor, a, b, p, q, r, s):
        return quadratic(a, b, lambda x: 540*(1-x)+floor*(r*x+s)-(3+x)*(p+q*x))

    jobs = [(135, z0, 2*delta, 135, 0, 2, 0),
            (164, F(59, 320), flat, 164, 0, -2, F(7, 8)),
            (164, z0, F(7, 48), F(675, 4), 0, 3, 0),
            (164, F(7, 48), limit, F(675, 4), 0, 1, F(5, 16)),
            (169, z0, small, 169, 0, 3, 0),
            (169, z0, F(1, 12), 180, -69, 4, 0),
            (169, F(1, 12), F(1, 8), 180, -69, 2, F(1, 8)),
            (169, F(1, 8), small, 180, -69, 3, 0)]
    for floor, end, p, q in [(150, F(23, 100), 150, 0), (164, F(59, 320), 164, 0),
                              (164, cheap, 180, -81), (F(1080, 7), F(2, 9), F(1080, 7), 0)]:
        jobs += [(floor, z0, F(1, 6), p, q, 3, 0), (floor, F(1, 6), end, p, q, 0, F(1, 2))]
    for floor, beta, rate, end in [(164, 4*delta-2*limit-F(1, 4), 240, flat),
                                   (F(675, 4), 2*delta-F(1, 4), 240, flat),
                                   (F(1080, 7), F(3, 64), 160, F(2, 9))]:
        for a, b, r, s in start:
            if b == flat:
                b = end
            if a < beta:
                jobs.append((floor, a, min(b, beta), 180, 0, r, s))
            if beta < b:
                jobs.append((floor, max(a, beta), b, 180+rate*beta, -rate, r, s))
    values = [margin(*args) for args in jobs]
    print("Auxiliary intervals", len(values), "smallest positive minimum", min(x for x in values if x))


def moment(u, s):
    return F(3, 2)*u*(1-u)-F(3, 10)*s-s*s/30


def main_test():
    jobs = [(F(1, 12), F(15, 128), 1, F(1, 4), F(1105, 8), 160),
            (F(15, 128), F(63, 512), -1, F(1, 2), F(1105, 8), 160),
            (F(1, 12), F(1, 8), 1, F(1, 4), 120, 240),
            (*late[0], 180-81*2*delta, 81),
            (F(9, 64), F(19, 128), F(8, 3), F(1, 16), 180-81*2*delta, 81),
            (F(19, 128), F(39, 256), F(8, 3), F(1, 16), 180-69*2*delta, 69),
            (F(39, 256), delta, 3, F(1, 96), 180-69*2*delta, 69)]
    for a, b, r, s, w, p in jobs:
        assert w+p*a >= F(p, 2)
        quadratic(a, b, lambda u: (w+p*u)*(r*u+s)+p*moment(u, r*u+s)-540*u)
    # Equality of two cubics, and a bivariate quadratic identity below.
    for u in map(F, range(4)):
        s = 5*u-F(1, 4)
        assert u*(120+240*u)*s+240*(F(1, 4)-u)*moment(u, s)-540*u*u == (
            F(5, 8)*(8*u-1)**2*(44*u+7))
    g = F(39, 400)
    margin = quadratic(F(39, 256), delta,
                       lambda u: moment(u, 3*u+F(1, 96))-g*(3*u+F(1, 96)))
    assert margin > 0
    print("Principal quadratic intervals", len(jobs), "large direction margin", margin)
    for u, z in product(map(F, range(3)), repeat=2):
        y = F(81, 128)-5*z
        t = (u-z)**2+moment(2*u-z, y)/4
        a = delta-u
        actual = (180-69*(2*delta-u))*(u+F(81, 256))+69*t-540*u
        assert actual == (F(69, 2)*a*a+F(69, 2)*a*z+F(152097, 512)*a
                          + F(115, 4)*z*z-F(1725, 1024)*z+F(139869, 2621440))
    minimum = F(139869, 2621440)-F(1725, 1024*128)
    assert minimum > 0
    print("Final interval after dropping nonnegative terms", minimum)


if __name__ == "__main__":
    lines = start + late + extra
    print("Boundary lines", len(lines), "checks", sum(profile(*row) for row in lines))
    side()
    main_test()
