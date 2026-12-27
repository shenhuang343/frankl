"""Small exactly weighted examples and tests of tempting stronger claims."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit" / "entropy"))
from rigor import entropy


def project(law, f):
    result = Counter()
    for row, mass in law.items():
        result[f(*row)] += mass
    return result


def conditional(law, key):
    total = project(law, key)
    cells = defaultdict(dict)
    for row, mass in law.items():
        v = key(*row)
        cells[v][row] = mass/total[v]
    return total, cells


def same_entropy(terms):
    # Each term is a coefficient times the entropy of a finite law.
    # Accumulate coefficients of log(prime) by trial division.
    coeff = Counter()
    for c, law in terms:
        assert sum(law.values()) == 1
        for m, times in Counter(law.values()).items():
            assert m > 0
            for u, sign in ((m.numerator, -1), (m.denominator, 1)):
                i = 2
                while i*i <= u:
                    while u % i == 0:
                        coeff[i] += c*m*times*sign
                        u //= i
                    i += 1
                if u > 1:
                    coeff[u] += c*m*times*sign
    assert not any(coeff.values())


def closed(rows):
    return all(x | y in rows for x, y in product(rows, repeat=2))


def returned(law, marked):
    # law is the input law on (label,label',x,y).
    ext = {}
    for (i, j, x, y), m in law.items():
        if marked:
            for k in (0, 1):
                ext[i, j, x|y, k, x, y] = m*F(3 if k == (x&1) else 1, 4)
        else:
            ext[i, j, x|y, 0, x, y] = m
    mass, cells = conditional(ext, lambda i,j,w,k,x,y:(i,j,w,k))
    out = Counter()
    for (i, j, w, k), cell in cells.items():
        for (a, l), (b, r) in product(cell.items(), repeat=2):
            x, y = a[-2:]
            s, t = b[-2:]
            assert x|y == w == s|t
            out[i, j, w, x, y, s, t] += l*r*mass[i, j, w, k]
    assert project(out, lambda i,j,w,x,y,s,t:(i,j,x,y)) == law
    assert project(out, lambda i,j,w,x,y,s,t:(i,j,s,t)) == law
    # When the mark is forgotten the two returns need not be independent.
    _, groups = conditional(out, lambda i,j,w,*z:(i,j,w))
    defect = 0
    for cell in groups.values():
        m = project(cell,lambda i,j,w,x,y,s,t:(x,y))
        for (_, _, _, x, y, s, t), p in cell.items():
            defect += p != m[x,y]*m[s,t]
    assert bool(defect) == marked
    return out, defect


def cross(out, u, v):
    return project(out, lambda i,j,w,x,y,s,t:(i,j,(x,y)[u]|(s,t)[v]))


def iid(single):
    return {(i,j,x,y):l*r for ((i,x),l),((j,y),r)
            in product(single.items(), repeat=2)}


def check_model(d, family):
    groups = [{x for x in family if not (x>>i)&1} for i in range(d)]
    groups.extend([family, {max(family)}])
    assert closed(family) and all(rows and closed(rows) for rows in groups)
    total = sum(range(1, len(groups)+1))
    xin = {(i,x):F(i+1, total*len(rows))
           for i, rows in enumerate(groups) for x in rows}
    assert sum(xin.values()) == 1
    t = F(1, 3)
    off = {k:m*t for k, m in xin.items()}
    off[-1,0] = 1-t
    marg = project(xin, lambda i,x:i)
    original = iid(xin)
    mixed = iid(off)
    ports = lambda i,j,*z:(i,j)
    union = lambda i,j,x,y:(i,j,x|y)
    ordinary = project(original, union)
    signals = project(original, ports)
    mixed_signals = project(mixed, ports)
    same_entropy([(1,project(mixed, union)),(-1,mixed_signals),
                  (-t*t,ordinary),(t*t,signals),(-2*t*(1-t),xin),
                  (2*t*(1-t),marg)])
    for mark in (False, True):
        both, defect = returned(original, mark)
        off_out, _ = returned(mixed, mark)
        assert all(a|b in family for i,j,w,x,y,s,r in both for a in (x,y) for b in (s,r))
        terms = [(-4,mixed_signals),(4*t*t,signals),
                 (-6*t*(1-t),xin),(6*t*(1-t),marg)]
        for u, v in product((0,1), repeat=2):
            terms.extend([(1,cross(off_out,u,v)),(-t*t,cross(both,u,v))])
        same_entropy(terms)
        print(d, "columns,", len(family), "rows, marked =", mark,
              "joint cells =", len(both), "factorization failures after forgetting mark =", defect)
    for T in range(2**d):
        trace = project(xin, lambda i,x:(i,x&T))
        for rows in groups:
            for z in {x&T for x in rows}:
                ft = {x for x in rows if x&T == z}
                assert closed(ft) and len({x&~T for x in ft}) == len(ft)
        fine = project(original, lambda i,j,x,y:(i,j,x&T,y&T))
        joint = project(original, lambda i,j,x,y:(i,j,x&T,y&T,x|y))
        # H(trace pair | W, labels) = 2 H(trace | label)
        #                         + H(W | fine labels) - H(W | labels).
        same_entropy([(1,joint),(-1,ordinary),(-2,trace),(2,marg),
                      (-1,joint),(1,fine),(1,ordinary),(-1,signals)])


def controls():
    # Nonminimal target can merge columns.
    family = {0, 1, 7, 11, 15}
    image = {x|2 if x&1 and x|2 not in family else x for x in family}
    def count(rows):
        return len({frozenset(x for x in rows if (x>>j)&1) for j in range(4)})
    assert closed(family) and closed(image) and len(image) == len(family)
    assert (count(family),count(image)) == (4,3)
    # A two-point distribution precludes beta=.621 in the second
    # clipped inequality at d=.206. Use upper and lower log bounds.
    q,x,d = F(595699,10**6),F(98,125),F(206,1000)
    m = d*q/x
    assert entropy(x)[0] > d and m >= d*F(621,1000)
    lo = ((q/x)**2*entropy(x*x)[0]-q/x*entropy(x)[1]+(1-q)*m)/((1-q)*d)
    hi = ((q/x)**2*entropy(x*x)[1]-q/x*entropy(x)[0]+(1-q)*m)/((1-q)*d)
    assert F(62035,100000) < lo <= hi < F(62036,100000)
    print("Nonminimal move merges two columns. Clipped test at .621 fails as expected.")


if __name__ == "__main__":
    controls()
    check_model(3, set(range(8)))
    check_model(4, {0,3,5,6,7,9,11,13,14,15})
    print("PASS")
