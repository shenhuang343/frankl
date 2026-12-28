"""A second enumeration on at most five points, plus exact scalar checks."""
from fractions import Fraction as Q
from itertools import combinations

def verify(test):
    if not test:
        raise ArithmeticError("check failed")

def enum(n):
    pts = range(n)
    cube = [frozenset(xs) for i in range(n+1) for xs in combinations(pts, i)]
    sub = {x: [y for y in cube if y <= x] for x in cube}
    candidates = [x for x in cube if len(x) >= 3]
    shadows = {x: {y for y in cube if x <= y} for x in candidates}
    families = ties = minima = nz = transfers = dense = max_m = above_two = 0
    for j in range(1, len(candidates)+1):
        for rows in combinations(candidates, j):
            r = set(rows)
            if any(x | y not in r for x, y in combinations(rows, 2)):
                continue
            u = [set().union(*(shadows[x] for x in rows if i in x)) for i in pts]
            if any(all(6*sum(y in u[i] for y in sub[x]) >= len(sub[x]) for i in x)
                   for x in cube[1:]):
                continue
            families += 1
            w = sum(map(len, rows))
            verify((1 << (10*w)) > (j**(5*j) << (14*j)))
            above_two += (1 << (2*w)) > (j**j << (4*j))
            dense += 25*j >= 1 << n
            max_m = max(max_m, j)
            h = min(map(len, u))
            chosen = [i for i in pts if len(u[i]) == h]
            ties += len(chosen)>1
            minima += len(chosen)
            for i in chosen:
                if not h:
                    continue
                nz += 1
                M = 1 << (n-1)
                b = [x-{i} for x in r if i in x]
                surplus = 2*sum(map(len, b))-(n-1)*len(b)
                for k, d in zip(range(-1, 4), [156, 32, 12, 6, 3]):
                    verify(d*(k*len(b)-surplus) <= M)
                if 6*h >= M:
                    transfers += 1
                    # Count classes by taking the least closed superset.
                    v = frozenset(pts)-{i}
                    a = {v-x for x in b}
                    classes = dict.fromkeys(a, 0)
                    for y in sub[v]:
                        containing = [x for x in a if y <= x]
                        if containing:
                            classes[frozenset.intersection(*containing)] += 1
                    verify(sum(classes.values()) == h)
                    cost = sum(Q(2*sum(t.bit_count() for t in range(l)), l)
                               for l in classes.values())
                    verify((2*h-M)*cost <= 2*(M-h)*surplus)
                    verify((3*h-M)*cost <= (M-h)*surplus)
    print(n, families, ties, minima, nz, transfers, dense, max_m, above_two)

def floor(m):
    z = m**(5*m) << (14*m)
    t = (z.bit_length()+9)//10
    verify((1 << (10*t-10)) <= z < (1 << (10*t)))
    return t

def endpoints():
    print("z L lower_log slack")
    data = [(Q(3), Q(19,12)), (Q(10), Q(33,10)), (Q(149,10), Q(113,29)),
            (Q(25), Q(65,14))]
    for i, rate in enumerate([Q(1,4), Q(9,64), Q(367,4992)]):
        for z, log in data[i:i+2]:
            verify(z**log.denominator > (1 << log.numerator))
            slack = log+2-i-rate*z-Q(14,5)
            verify(slack >= 0)
            print(z, 2-i, log, slack)
    verify(2+Q(5,8)*(Q(65,14)-1)-Q(13,9) >= Q(283,100))
    verify(2+Q(5,2)-4*(2-Q(19,12)) >= Q(283,100))
    print("rows old_formula with_empty without_empty")
    for m in [64,128,731,1024,2048]:
        old = (26+(m**m*3**(4*m-15)).bit_length()-4*m+1)//2
        print(m, old, floor(m-1), floor(m))

def example():
    base = [3, 7, 11, 15, 13]
    rows = {x | (y << 4) for x in base for y in range(1, 32)}
    m = len(rows)
    w = sum(x.bit_count() for x in rows)
    verify((m, w) == (155, 865))
    verify(all(x | y in rows for x in rows for y in rows))
    verify((1 << (2*w)) < m**m << (4*m))
    cube = range(512)
    images = [{y for y in cube if any(x & (1 << i) and x | y == y for x in rows)}
              for i in range(9)]
    for s in range(1, 512):
        best = min(sum(y | s == s for y in images[i]) for i in range(9) if s & (1 << i))
        verify(6*best < 1 << s.bit_count())
    print("nine-point example", m, w, "strictly below two")

if __name__ == "__main__":
    print("n families ties minima nonzero transfer dense max_m gap_strictly_above_two")
    for n in range(6):
        enum(n)
    endpoints()
    example()
