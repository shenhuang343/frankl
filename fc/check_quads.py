"""Reconstruct the four inequalities and check three strictly subcritical lists.

All comparisons are integer or rational. Search and spectral software are unnecessary.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parent
DATA = {
    4: ("four", 219, 124),
    5: ("five", 1999, 1480),
    6: ("six", 25499, 26263)
}
PLANS = {
    4: (45169, 63028, 2500, (0, 1), (1, 3), Q(41582595066, 18359860091)),
    5: (298352, 384673, 5000, (1, 3), (1, 2), Q(8563856063095, 2313397814353)),
    6: (2571980, 2929621, 10000, (1, 2), (0, 2), Q(355523420572767, 57530186186254)),
    8: (28928435, 30344771, 10000, (2, 4), (3, 4),
        Q(111957308295166743, 6172840277277527))
}


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def bound(k):
    x_num, y_num, den, t, ell, upper = PLANS[k]
    x, y = Q(x_num, den), Q(y_num, den)
    D = 2**(k-1)-1
    a, h = divmod(D, k-1)
    T = [k*x+(h+j)*(y-x) for j in range(2)]
    G = [2*(s+l)+1 for s, l in zip(T, ell)]
    g = G[1]-G[0]
    A = [s*s-l*(l+1) for s, l in zip(T, ell)]
    U = [(a+s)*G[0]-(D+a+s)*(2*v+1)+g*(t[s]+1) for s, v in enumerate((x, y))]
    C = [-(D+a+s)*v*v-U[s]*t[s] for s, v in enumerate((x, y))]
    W = A[1]-A[0]+(k-h-1)*U[0]+(h+1)*U[1]
    p = C[1]-C[0]+(a+1)*W
    R, B = A[0]-h*W+k*p, a*p-C[0]
    check(0 < x <= y and all(0 <= v <= g for v in U), "point coefficients")
    check(G[0] >= 2*y+1 and p+x*x >= G[0]-2*x-1 and p+y*y <= W, "degree errors")
    check((y-x)**2-(ell[1]-ell[0])**2+U[1]-U[0] >= 0, "edge errors")
    check(R > 0 and k*B/R == upper, "upper bound")
    if k != 4:
        check(3*(y+1) <= 4*x, "ratio")
    else:
        lam = Q(1527, 1000)
        check(lam**2 <= Q(7, 3) and upper <= Q(419, 185), "simple bound")
        margins = []
        for bits in product(range(2), repeat=6):
            s, z = sum(bits[:3]), sum(bits[3:])
            u = s-1
            need = (G[0]+g*u)*z + W*s - ((3-s)*U[0]+s*U[1])*u + R-3*p
            i, j, l = [x+(y-x)*r+f for r, f in zip(bits[:3], bits[3:])]
            first = (lam*(i+j)+l)**2 + Q(3, 14)*x*x
            second = i*i+j*j+l*l+Q(14, 3)*(i*j+j*l+l*i)
            check(min(first, second) >= need, bits)
            margins.append((first-need, second-need))
        print("Ordered choices", len(margins), "minimum margins", *map(min, zip(*margins)))
    print("k", k, "sufficient mean", upper)
    return upper


def inspect(k):
    name, n, m = DATA[k]
    edges = [tuple(map(int, line.split())) for line in
             (ROOT/(name+"sets.txt")).read_text().splitlines()]
    weights = list(map(int, (ROOT/(name+"weights.txt")).read_text().splitlines()))
    check(len(edges) == m and len(weights) == n and min(weights) > 0, "sizes or signs")
    seen = set()
    deg = Counter()
    excess = [(2**(k-1)-1)*x for x in weights]
    for edge in edges:
        check(len(edge) == len(set(edge)) == k and min(edge) >= 0 and max(edge) < n, edge)
        deg.update(edge)
        for i, j in combinations(sorted(edge), 2):
            check((i, j) not in seen, ("repeated pair", i, j))
            seen.add((i, j))
            excess[i] -= weights[j]
            excess[j] -= weights[i]
    check(len(deg) == n and min(excess) > 0, "support or strict inequality")
    if k == 4:
        text = (ROOT.parent/"formal"/"Frankl"/"QuadData.lean").read_text()
        rows = text.split("def fourList :", 1)[1].split(":=", 1)[1].split("def integers", 1)[0]
        nums = text.split("def integers :", 1)[1].split(":=", 1)[1].split("def potential", 1)[0]
        check([int(x) for x in re.findall(r"\d+", rows)] == [v for e in edges for v in e],
              "Lean edges")
        check([int(x) for x in re.findall(r"\d+", nums)] == weights, "Lean weights")
    print("support", n, "edges", m, "pairs", len(seen), "degrees", sorted(Counter(deg.values()).items()))
    print("integer surplus", min(excess), max(excess))
    return Q(k*m, n)


if __name__ == "__main__":
    for k in PLANS:
        upper = bound(k)
        lower = inspect(k) if k in DATA else Q(552256, 30449)
        width = upper-lower
        check(0 < width, "unordered interval")
        numerator = -(-10**14*width.numerator//width.denominator)
        print("lower", lower, "width", width, "width rounded up", f"0.{numerator:014d}")
