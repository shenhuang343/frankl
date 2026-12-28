"""Integer and rational checks for the average degree of linear systems."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import comb, lcm
from pathlib import Path
from runpy import run_path

critical = run_path(str(Path(__file__).resolve().with_name("critical.py")))


def require(p):
    if not p:
        raise ArithmeticError("average-degree check failed")


def parameters(k):
    r = k-1
    D = (1 << r)-1
    a, h = divmod(D, r)
    b, d = r-h, a+1
    z = a//k
    x = a+z
    require(k >= 4 and a >= 2 and min(h, b) >= 1 and r*z <= a)

    def room(t):
        return a*d-D*t-k*t*t

    def mu(t):
        return a+Q(h*(a+t), r*(a+t)+b)

    def threshold(t):
        y = a+t
        N = D+2*b*t
        return Q(k*(D*y*y+a*N), k*(r*y*y+N)-h*(h+1))

    # Enclose the positive root. Both endpoints are rational throughout.
    left, right = Q(a, k), Q(d, k)
    require(room(left) > 0 > room(right) and z <= left < right <= z+1)
    for _ in range(48):
        mid = (left+right)/2
        if room(mid) > 0:
            left = mid
        else:
            right = mid
    require(room(left) > 0 >= room(right))
    lower = mu(z)
    if k == 4:
        upper = threshold(1)
        require(upper == Q(34, 15) and lower == Q(9, 4))
    else:
        upper = mu(right)
        require(mu(left) <= upper < Q(D, r))
        require(0 < upper-lower < Q(h*b, (r*x+b)**2))
        require(a*(upper-lower) < Q(D, r)-upper)
    require(mu(0) <= lower < upper < Q(D, r))

    # Allocate the pure edges to low points first. The proof in Lean
    # also allows proportional allocation on the two sides.
    A, B = (x+1)*(h+1), x*(b+1)
    C, E = (a-h*z)//(h+1), (d-b*z)//(b+1)
    require(0 < room(z) <= A*C+B*E)
    c = min(Q(room(z), A), Q(C))
    e = (room(z)-A*c)/B
    require(0 <= c <= C and 0 <= e <= E)
    L, H = b*(x+1), h*x
    require(h*L*(a-h*z-(h+1)*c) == (b+1)*H*b*(z+e))
    require((h+1)*L*h*(z+c) == b*H*(d-b*z-(b+1)*e))
    factor = lcm(*(v.denominator for v in
                   (L*c/k, H*e/k, L*(a-h*z-(h+1)*c)/(b+1), L*h*(z+c)/b)))
    return lower, upper, Q(D, r), factor*L, factor*H, c, e


def template(k):
    r = k-1
    a, h = divmod((1 << r)-1, r)
    z, b = a//k, r-h
    _, _, _, L, H, c, e = parameters(k)
    slots = {j: ([], []) for j in (0, h, h+1, k)}
    for group, count, mean in ((0, L, c), (1, H, e)):
        require((count*mean).denominator == 1)
        floor, rem = divmod(int(count*mean), count)
        for i in range(count):
            u = floor+(i < rem)
            if group == 0:
                sizes = [u, a-h*z-(h+1)*u, h*(z+u), 0]
            else:
                sizes = [0, b*(z+u), a+1-b*z-(b+1)*u, u]
            require(min(sizes) >= 0 and sum(sizes) == a+group)
            for j, n in zip(slots, sizes, strict=True):
                slots[j][group].extend([i+L*group]*n)
    edges = []
    for j, (lo, hi) in slots.items():
        count = (len(lo)+len(hi))//k
        require(len(lo) == count*(k-j) and len(hi) == count*j)
        for i in range(count):
            edges.append(lo[i*(k-j):(i+1)*(k-j)]+hi[i*j:(i+1)*j])
    require(len(edges)*k == a*L+(a+1)*H)
    return L, edges


def example(k):
    """Expand every point and edge. Verify adjacency using the row lists."""
    r = k-1
    a = ((1 << r)-1)//r
    z, n = a//k, r*a+1
    _, rows = critical["partite"](k, system=template(k))
    labels = critical["offsets"](k, rows, n)
    edges = critical["expand"](n, labels)
    points = critical["actual"](k, edges, shift=z)
    require(Q(k*len(edges), points) == parameters(k)[0])
    counts = Counter(v for row in edges for v in row)
    types = Counter(sum(counts[i] > a for i in row) for row in edges)
    print("lift", k, z, points, len(edges), sorted(types.items()))
    return edges


def local(k):
    """Use every nonempty subset of each petal to evaluate its price."""
    D = (1 << (k-1))-1
    passed = 0
    for y in combinations_with_replacement((1, 2, 3, 5, 8, 13), k):
        rates = []
        for i in range(k):
            xs = y[:i]+y[i+1:]
            beta = min(Q(sum(xs[t] for t in range(len(xs)) if mask >> t & 1),
                         (1 << mask.bit_count())-1) for mask in range(1, 1 << len(xs)))
            rates.append(D*beta/y[i])
        if max(rates) >= D:
            continue
        den = lcm(*(r.denominator for r in rates))
        # Start with weights 3 and allow each weight to increase to 4.
        prices = [int((r+1)*den) for r in rates]
        total = sum(prices)
        for size in range(k+1):
            for high in combinations(range(k), size):
                lhs = 9*total+7*sum(prices[i] for i in high)
                require(lhs >= den*(3*k+size)**2)
        passed += 1
    print("local", k, comb(k+5, k), passed, passed*(1 << k))


def table(k, lower, upper, old):
    unit = 10**9
    m = (upper*unit).__ceil__()
    print(k, lower, f"{m//unit}.{m%unit:09d}", old)


if __name__ == "__main__":
    for k in range(4, 257):
        bounds = parameters(k)
        if k <= 12:
            table(k, *bounds[:3])
    print("parameters", 4, 256)
    for k in range(3, 9):
        local(k)
    for k in range(4, 8):
        example(k)
