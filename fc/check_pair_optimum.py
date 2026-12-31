"""Rational checks for the sharp fixed-pair threshold.

No Lean code is executed. Each univariate minimum is checked on an
entire interval. Examples at the end use a separate, finite procedure.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

steps = 9
grid = 6 << steps
D = F(159, 512)
S = Counter()
positive = {}


def record(key, margin, strict=False):
    S[key] += 1
    assert margin >= 0 and (not strict or margin > 0), (key, margin)
    if margin > 0:
        positive[key] = min(positive.get(key, margin), margin)


def quadratic(key, lo, hi, f, strict=False):
    """The callers supply expressions of degree at most two."""
    assert lo < hi
    c, u, v = [f(F(k)) for k in range(3)]
    a = (v-2*u+c)/2
    b = u-c-a
    points = [lo, hi]
    if a > 0 and lo < -b/(2*a) < hi:
        points.append(-b/(2*a))
    for t in points:
        assert f(t) == a*t*t+b*t+c
    record(key, min(f(t) for t in points), strict)


@lru_cache(None)
def profile(t):
    """An affine minorant on each grid segment."""
    assert 0 <= t <= 1
    s = F(0)
    for i in range(steps):
        t = min(t, 1-t)
        s += t/(1 << i)
        t *= 2
    t = min(t, 1-t)
    return s + min(2*t, 1-t)/(1 << steps)


def arc(key, lo, hi, b, f):
    """Check f(t) + b*phi(t) >= 0, using a nonnegative b."""
    assert b >= 0
    lo, hi = F(lo), F(hi)
    pts = [lo] + [F(i, grid) for i in range(int(lo*grid)+1, int(hi*grid)+1) if i < hi*grid] + [hi]
    for a, z in zip(pts, pts[1:]):
        slope = (profile(z)-profile(a))/(z-a)
        quadratic(key, a, z, lambda t: f(t)+b*(profile(a)+(t-a)*slope))


def auxiliary():
    for cap, b, rate, small in [
            (D, F(75, 4), None, None),
            (F('.23'), 20, 18, None),
            (F('.201'), 22, 15, F('.05')),
            (F('.181'), F(91, 4), None, F('.051')),
            (F('.171'), 23, F(21, 2), F('.054')),
            (F(9, 56), F(47, 2), F(48, 5), F(15, 256))]:
        arc("constant", 0, cap, b, lambda t: 75*(1-t)-(3+t)*b)
        if rate:
            arc("affine", 0, cap, b, lambda t: 75*(1-t)-(3+t)*(25-rate*t))
        if small:
            arc("small", 0, small, b, lambda t: -100*t)
    for cap, b, price in [(F('.091'), 22, F('24.4')), (F('.07'), F('23.5'), F('24.85'))]:
        arc("individual", 0, cap, b, lambda t: 75*(1-t)-(3+t)*price)


def moment(x, s):
    return F(3, 2)*x*(1-x)-F(3, 10)*s-s*s/30


def test(lo, hi, c, rate, fixed, line, small=None, force=None):
    """x=2^c*u. The proposed boundary line is in units of x."""
    n = 2**c
    assert 0 <= rate/(2*F(n)) <= 25-rate*(D-lo)
    s = lambda u: line(n*u)
    assert max(s(lo), s(hi)) < 1
    quadratic("principal", lo, hi, lambda u: (25-rate*(D-u))*s(u)
              + F(rate, n)*moment(n*u, s(u))-(75-c*fixed)*n*u, True)
    if small is not None:
        force = lambda u: n*(u-small)
    if force is not None:
        quadratic("direction", lo, hi, lambda u: moment(n*u, s(u))-force(u)*s(u), True)
    else:
        arc("profile", lo*n, hi*n, F(1), lambda x: -line(x))


def principal():
    test(F(1, 12), F('.11'), 0, 18, 0, lambda u: u+F(1, 4))
    for c, r in enumerate([F('3.18'), F('2.132'), F('1.115')]):
        test(F('.11'), F('.13') if c == 2 else F('.14'), c, 15, F('24.4'),
             lambda x: r*x, F('.05'))
    arc("profile", F('.52'), F('.56'), F(91, 4), lambda x: -25*x)
    test(F('.14'), F(9, 64), 0, F(21, 2), 0, lambda u: 3*u+F(1, 64))
    test(F(9, 64), F('.15'), 0, F(21, 2), 0, lambda u: 8*u/3+F(1, 16))
    test(F('.15'), F(39, 256), 0, F(48, 5), 0, lambda u: 8*u/3+F(1, 16))
    test(F(39, 256), D/2, 0, F(48, 5), 0, lambda u: 3*u+F('.01075'), F(15, 256))
    test(F(39, 256), D/2, 1, F(48, 5), 25, lambda x: 2*x+F('.016'), force=lambda u: F('.182'))
    # One fixed coordinate. Bound the moment of the lower section.
    arc("profile", F(15, 128), F(1, 6), 1, lambda x: -F(3, 8))
    for lo, hi, cap in [(F('.182'), F('.19'), F('.536')), (F('.19'), F('.1935'), F('.52'))]:
        assert F(39, 128)+lo >= F('.486') and D+hi <= F('.514')
        assert F(15, 128) <= D-lo <= F(1, 6)
        assert 2*(2*D+F('.016')-lo)-F(3, 8) <= cap
        quadratic("direction", F('.486'), F('.514'), lambda x: moment(x, cap)-2*hi*cap, True)
    # Two fixed coordinates. A direction larger than 9/25 gets a larger weight.
    lo, hi = F(39, 64), 2*D
    s = F('.661')
    assert 50*hi/47 < s
    quadratic("direction", lo, hi, lambda x: moment(x, s)-s/5, True)
    arc("profile", lo, hi, 1, lambda x: -F(41, 64))
    arc("profile", lo-F('.36'), hi-F('.20'), 1, lambda z: -F(1, 2))
    arc("profile", 1-hi-F('.36'), 1-lo-F('.20'), 1, lambda z: -2*z-F('.07'))
    assert 1-hi+F('.25')+F('.035') > s
    assert D-lo/4-F('.36')/4 < F('.07')
    assert F('23.5')*F(41, 64)+F('1.35')*F('.36') > 25*hi


def triple():
    b = F('23.5')
    alpha = D-F(1, 4)
    # First bound h by iteration from x=1-h >= 0.88.
    cap = F('.12')
    for m in [3, 5]:
        arc("triple", 0, cap, 1, lambda x: -m*x)
        cap = F('1.8')/(22*m)
    assert alpha+cap/4 < F('.065')
    arc("triple", 0, F('.065'), 1, lambda x: -4*x)
    assert 12*F('.065') == F('.78')
    arc("triple", 0, cap, 1, lambda x: -6*x)
    assert F('.78')/(22*6) < F('.006')
    cap = F('.006')
    assert D-((1-cap)/4+F('.05'))/2 < F('.171')
    assert D-((1-cap)/4+F('.054'))/2 < F(9, 56)
    assert alpha+cap/4 < F(1, 16)
    arc("triple", F(15, 256), F(1, 16), 1, lambda x: -F(1, 4))
    arc("triple", 0, cap, 1, lambda x: -7*x)
    cap = (100*alpha-b/4)/(7*b-25)
    assert cap < F('.0015') and 100*(alpha+cap/4)-b/4 < F('.23')
    # Residual mass outside the two mandatory sections.
    t = alpha+F('.0015')/4
    e = t-F(15, 256)
    assert 100*t/b < F('.26') and 8*e < F(1, 48)
    assert t+8*e < F(1, 12) and 4*t+8*e < F('.265')
    assert 3*(6*b-124) >= 174-6*b > 0
    arc("triple", 0, F(1, 12), b, lambda y: -74*y)
    arc("triple", F(1, 12), F('.265'), b, lambda y: 44*(y-F(1, 12))-74*y)
    assert 1-F('.23') > F(11, 4)*F('.26')
    assert F('.26')/12 < F(1, 40)
    assert (37+6*7) < F(39, 40)*7*b


here = Path(__file__).resolve().parent
old = run_path(str(here / "check_pair_limit.py"))
faces = run_path(str(here / "check_pair_face.py"))


def downsets(r, cap, cube, i=None):
    """Omitted downsets with their raw size and zero-minus-one imbalances."""
    mask = (1 << (1 << r))-1
    for up in cube:
        low = mask ^ up
        if not low or low.bit_count() > cap:
            continue
        size = low.bit_count()
        dirs = [size-2*(low & col).bit_count() for col in faces["columns"](r)]
        assert min(dirs, default=0) >= 0
        if i is not None:
            # Insert a one in column i to put the support in the original cube.
            def embed(x):
                return (x & ((1 << i)-1)) | (1 << i) | ((x >> i) << (i+1))
            low = sum(1 << embed(x) for x in range(1 << r) if low >> x & 1)
            dirs.insert(i, 0)
        yield low, (size, tuple(dirs))


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


@lru_cache(None)
def greatest(policy):
    """Policy iteration on the auxiliary tests only, for up to five free marks."""
    r = len(policy)
    m = (1 << r)//2
    w = [F(25)]*r
    while True:
        eqs = []
        for i, tests in enumerate(policy):
            value, size, dirs = min(
                ((75*(m-t)+dot(d, w))/(3*m+t), t, d) for t, d in tests)
            assert value <= w[i]
            # The chosen affine maps are contractions on these small instances.
            assert sum(dirs) < 3*m+size and not dirs[i]
            row = [-F(v) for v in dirs]+[F(75*(m-size))]
            row[i] = F(3*m+size)
            eqs.append(row)
        for j in range(r):
            piv = eqs[j][j]
            assert piv > 0
            eqs[j] = [x/piv for x in eqs[j]]
            for i in range(r):
                if i != j:
                    t = eqs[i][j]
                    eqs[i] = [x-t*y for x, y in zip(eqs[i], eqs[j], strict=True)]
        new = [row[-1] for row in eqs]
        assert all(0 <= y <= x for x, y in zip(w, new, strict=True))
        if w == new:
            return tuple(w)
        w = new


@lru_cache(None)
def principal_ok(policy, tests):
    w = greatest(policy)
    return all(75*t <= dot(w, d) for t, d in tests)


def small():
    """Every input of at least the predicted extremal size through seven marks."""
    cubes = [[0, 1]]
    for r in range(1, 6):
        cubes.append(list(faces["extend"](cubes[-1], 1 << (r-1))))
    for r in range(6):
        n, m = r+2, 1 << r
        limit = old["bracket"](40)
        peak = int((F(7, 8)-F(limit, 2 << 40))*m)
        cap = m-peak
        principal = list(downsets(r, cap, cubes[r]))
        side = [list(downsets(r-1, cap, cubes[r-1], i)) for i in range(r)]
        empty = ((0, (0,)*r),)
        totals = Counter()
        observed = set()
        for count in range(cap+1):
            for missing in combinations(range(m), count):
                omit = sum(1 << x for x in missing)
                tests = tuple(v for t, v in principal if not t & ~omit)
                if tests or r < 5:
                    policy = tuple(empty+tuple(v for t, v in lst if not t & ~omit) for lst in side)
                    ok = principal_ok(policy, tests)
                else:
                    # Only the zero principal test, all t <= 5/16.
                    assert 6*cap <= m
                    ok = True
                if r < 5 or not ok:
                    rows = [3*m+x for x in range(m) if x not in missing]
                    data = old["encode"](n, rows)
                    cert = old["solver"]["solve"](data)
                    actual = old["verify"](data, cert)[0] == "FC"
                    assert ok == actual, (r, missing, ok, actual)
                    totals["flows" if actual else "witnesses"] += 1
                if not ok:
                    assert count == cap
                    a = set(range(m))-set(missing)
                    assert all(x | y in a for x in a for y in a)
                    observed.add(omit)
                    totals["failures"] += 1
                totals["all"] += 1
        expected = set()
        if r <= 4:
            for j in combinations(range(r), min(r, 2)):
                expected.add(1+sum(1 << (1 << i) for i in range(r) if i not in j))
        else:
            for i in range(r):
                for a, b in combinations(set(range(r))-{i}, 2):
                    mask = (1 << i) | (1 << a) | (1 << b)
                    expected.add((1 << (1 << i)) + sum(1 << x for x in range(m) if not x & mask))
        assert observed == expected
        assert 0 < len(observed) == totals["failures"] == totals["witnesses"]
        print("Marks", n, "tested", totals["all"], "from", peak, "rows, failures",
              totals["failures"], "verified FC flows", totals["flows"])
    print("Distinct auxiliary systems solved", greatest.cache_info().currsize)

def counts():
    # High-precision brackets for L strictly enclose its first 160 binary digits.
    b = old["bracket"](256)
    lo = F(7, 8) - F(b, 2 << 256)
    hi = lo + F(1, 2 << 256)
    print("Marks and maximum failure counts")
    for n in range(2, 163):
        d = n-3
        m = 1 << (n-2)
        k = int(lo*m)
        assert k <= lo*m < hi*m < k+1
        assert k == (m-1 if d < 2 else 7*m//8-old["bracket"](d))
        if n <= 24 or n in (32, 64, 128, 162):
            print(n, k)
        if 5 <= n <= 13:
            assert old["lower"](n) == k
    print("Failure witnesses verified for the binary construction on 5 through 13 marks")


def main():
    auxiliary()
    principal()
    triple()
    print("Rational interval checks and least positive minima")
    for key, count in S.items():
        print(key, count, positive[key])
    print("Total intervals", sum(S.values()))
    small()
    counts()


if __name__ == "__main__":
    main()
