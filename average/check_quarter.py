"""Independent rational arithmetic and equality cases for quarter.md."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations

if not __debug__:
    raise RuntimeError("Enable assertions")


def lower(x, y):
    assert x > 1 and y > 0 and F(x)**y.denominator >= 2**y.numerator
    return y


def upper(x, y):
    assert x > 1 and y > 0 and F(x)**y.denominator <= 2**y.numerator
    return y


def dense():
    # Bounds at dimension five and the propagation through the sixth and seventh.
    assert 21+F(9, 4) < F(".73")*32
    assert 23 <= 21+F(".073")*32 < 24
    assert 24 <= 23+F(".018")*64 < 25
    T = F(307, 600)
    U = F(".365")
    assert (F(5, 6)+F(".19"))/2 == T
    assert (F(3, 4)+F(".115"))/2 == F(".4325")

    def inside(p):
        return 2*p-F(7, 15)

    assert inside(2*U-F(".073")-U) >= F(".115")
    assert F(2, 3)+F(".063") <= 2*U
    assert 2*F(".263")-F(".03") > (F(5, 6)+F(".158"))/2
    assert T+F(".013") <= 2*F(".263")
    assert (F(3, 4)+F(".115"))/2+F(".009") <= 2*F(".221")
    for cost, cap, shadow, x, scale, base in [
        (".024", ".086", ".27", ".031", F(5, 4), U),
        (".017", ".099", ".30", ".045", F(3, 4), T)
    ]:
        r = 2*F(".221")-F(cost)
        assert 2*r-F(3, 4) >= F(cap)
        g = 2*r-F(".106")
        assert g >= F(".73")
        assert inside((g-base)/scale)*F(shadow) >= F(x)
    assert (F(3, 4)+F(".106"))/2+F(".014") == 2*F(".221")
    for cost, cap, shadow, x in [
        (".018", ".047", ".21", ".017"),
        (".0134", ".056", ".23", ".023"),
        (".011", ".059", ".24", ".027"),
    ]:
        r = F(3, 8)-F(cost)
        assert 2*r-F(2, 3) >= F(cap)
        assert inside(2*r-F(".073")-U)*F(shadow) >= F(x)
    assert U+F(".010") == F(3, 8)
    x = list(map(F, "3 7/2 49/10 6 149/20 8".split()))
    y = list(map(F, "19/12 9/5 229/100 31/12 197/68 3".split()))
    L = list(map(F, "7/2 3 5/2 9/4 2".split()))
    D = [T, U, F(".263"), F(".221"), F(3, 16)]
    for j, (a, d) in enumerate(zip(L, D)):
        gaps = [lower(x[i], y[i])+a-d*x[i]-F(7, 2) for i in (j, j+1)]
        print("L", a, "D", d, "endpoint margins", *gaps)
        for i, g in zip((j, j+1), gaps):
            assert g >= (8-x[i])/100000
    # Exact integer treatment of dimension six
    row = []
    for m in range(10, 20):
        bound = max(9*m-23, F(17, 2)*m-17, 10*m-40)
        w = -(-bound//2)
        if m == 10:
            assert w == 34
            for a in range(10):
                b = 10-a
                for v in range(35-b):
                    u = 34-v-b
                    if 8*a <= 2*u+12 and 13*b <= 4*v+1:
                        assert (a, b, u, v) == (9, 1, 30, 3)
            w = 35
        assert m**(2*m)*2**(7*m) < 2**(4*w)
        row.append(w)
    print("dimension 6, m=10 to 19", *row)


def truncation():
    # Substitute the supporting lines for o(j) in the four intervals.
    # The resulting polynomial decreases in o. Its coefficient of k
    # in the margin is a nonnegative sum of tau terms. At k=2 the
    # margin is concave in t, so only endpoints can minimize it.
    def g(t, k, o):
        gain = k-1+t-o
        for w, r in [(22, 2*t), (26, t), (9, t/2)]:
            gain += F(w, 100)*(3*(min(1, r)-1)+o*min(1, max(0, 2-r))/3)
        return gain
    cuts = [F(0), F(1, 2), F(1), F(2), F(4)]
    for j, (a, b) in enumerate(zip(cuts, cuts[1:])):
        def slack(t, k=2):
            return g(t, k, k+j-3+t*F(4, 2**j))
        p, q = slack(a), slack(b)
        assert min(p, q) >= F(".09")
        assert p+q <= 2*slack((a+b)/2)
        assert slack(a, 3) >= p and slack(b, 3) >= q
        print("t", a, b, "gains", p, q)
    assert g(F(4), 2, F(4)) == 1
    # Stress test on actual class counts. The tail proof is analytic.
    f = 0
    for i in range(1, 4097):
        f += (i-1).bit_count()
        o = F(2*f, i)
        for k in range(2, 15):
            assert g(F(i, 2**k), k, o) >= F(".09")


def sparse():
    r, e = F("3.531"), F("3.65")
    assert 5-5*upper(F(6, 5), F(5, 19)) > e
    assert F("5.09")-7*upper(F(7, 6), F(51, 229)) > r
    assert 2+F(3, 5)*(lower(80, F("6.3"))-1)-F(3, 2) > e
    for c, x, u in ((F(6), F(51, 229), F(".021")),
                    (F(5), F(5, 19), F(".0255")),
                    (F(9, 2), F(20, 69), F(".0285")),
                    (F(17, 4), F(18, 59), F(".03")),
                    (F(3), F(5, 12), F(".03"))):
        charge = c*upper(1+1/c, x)
        prices = [1+y+F(3, 2)-charge-u*(1+c)*R/2 for R, y in ((8, 3), (32, 5))]
        if c in (3, 5, 6):
            d = F(1, 125 if c == 6 else 100)
            prices += [1+y-charge-d*(1+c)*R/2 for R, y in ((32, 5), (80, F("6.3")))]
        gap = min(prices)-(e if c == 3 else r)
        print("c", c, "minimum slack", gap)
        assert gap > 0
    l3 = lower(3, F(19, 12))
    u3 = upper(3, F(317, 200))
    assert 4*3+(4+l3)*6 > F(9, 2)*10
    for a, w, u in [(5, 15, upper(5, F(7, 3))), (6, 18, 1+u3),
                    (7, 22, upper(7, F(17, 6))), (8, 26, F(3)), (9, 30, 2*u3)]:
        b = 10-a
        deficit = a*(F(7, 2)+u)-2*w
        assert (e if a <= 3*b else r)*b > F(7, 2)*b+deficit
        if a in (6, 7):
            assert a <= 3*b
        else:
            assert (r-F(7, 2))*b > deficit
        print("a", a, "deficit at most", deficit)


def examples():
    # The support has five points. Represent it by bits 0 through 4.
    full = 31
    points = [1, 2, 4, 8, 16]
    edge = [z for z in range(32) if z.bit_count() == 2]
    relabel = [[sum(p[i] for i in range(5) if t >> i & 1) for t in range(32)]
               for p in permutations(points)]
    def label(z):
        return "".join(str(i+1) for i in range(5) if z >> i & 1)
    def direct(P):
        if not all(x | y in P for x in P for y in P):
            return False
        for s in range(1, 32):
            count = []
            for i in points:
                if i & s:
                    rows = [x for x in P if x & i and x | s == s]
                    count.append(sum(any(x | y == y for x in rows)
                                     for y in range(32) if y | s == s))
            if 6*min(count) >= 1 << s.bit_count():
                return False
        return True
    good = Counter()
    sizes = Counter()
    for edges in combinations(edge, 3):
        deg = {i: sum(bool(e & i) for e in edges) for i in points}
        for d in range(32):
            P = {0, full} | {full ^ e for e in edges} | {full ^ i for i in points if i & d}
            assert sum(x.bit_count() for x in P) == 4*len(P)-6
            ok = max(deg.values()) <= 2 and all(i & d or deg[i] < 2 for i in points)
            ok &= any(deg[i] == 2 and
                      ((d ^ i) | next(e for e in edges if not e & i)).bit_count() <= 3
                      for i in points if i & d)
            assert direct(P) == ok
            if ok:
                key = min((len(P), tuple(sorted(label(p[e]) for e in edges)), label(p[d]))
                          for p in relabel)
                good[key] += 1
                sizes[len(P)] += 1
    assert sizes == {6: 30, 7: 180, 8: 340, 9: 260}
    assert Counter(k[0] for k in good) == {6: 1, 7: 3, 8: 5, 9: 4}
    for (m, E, D), count in sorted(good.items()):
        print(m, *E, D, count)
    print("labelled equality cases", sum(sizes.values()), "types", len(good))


def counts():
    for m in (64, 128, 731, 1024):
        out = []
        for a in (m, m+1):
            r = a**(2*a)*2**(7*a)
            w = (r.bit_length()+3)//4
            assert 2**(4*(w-1)) <= r < 2**(4*w)
            out.append(w)
        print(m, *out)


if __name__ == "__main__":
    dense()
    truncation()
    sparse()
    examples()
    counts()
    print("PASS")
