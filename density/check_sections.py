"""Exact upper bounds for scores of sections of intersection-closed families.

Each table partitions a shadow interval and certifies a bound on a given
affine score. The proof explains why the finite inequalities are sufficient.
Only integer arithmetic and fractions are used. Python 3.10 or newer.
"""
from fractions import Fraction as Q
from functools import cache
from math import lcm
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
LIMIT = 512
SCALE = 10**12


def check(condition, message="invalid certificate"):
    if not condition:
        raise ValueError(message)


def ceildiv(a, b):
    return -((-a) // b)


def boundary(z, unit, depth):
    """Scaled piecewise-linear lower bound, exact on this integer grid."""
    x = min(z, unit-z)
    if depth == 0:
        return min(2*x, unit-x)
    v = boundary(2*x, unit, depth-1)
    check(v % 2 == 0)
    return x + v//2


@cache
def mesh(depth, hi, b):
    check(0 < hi <= Q(1, 3) and 0 <= b <= Q(1, 3))
    check(type(depth) is int and 0 <= depth <= 12)
    n = 1 << depth
    # Extra factor n makes each halving exact at the two inserted endpoints.
    unit = lcm(6*n, hi.denominator, b.denominator)*n
    top = int(unit*hi)
    end = int(unit*(1-b))
    grid = {unit*(6*i+j)//(6*n) for i in range(n) for j in (0, 2, 3, 4, 6)}
    z = sorted({x for x in grid if x < top} | {top})
    defect = [boundary(x, unit, depth) - 2*x for x in z]
    check(min(defect) >= 0)
    ratio = min([Q(1)] + [Q(boundary(x, unit, depth), x)
                          for x in grid | {end} if 0 < x <= end])
    return unit, z, defect, ratio


def edges():
    count = [0]
    for x in range(LIMIT):
        count.append(count[-1] + x.bit_count())
    return count


EDGES = edges()


@cache
def uncut(a):
    # For j > 512 the last estimate follows from r_j <= log_2(j)
    # and monotonicity of (a + log_2(j) - 2) / j on [512, infinity).
    col = [0] + [ceildiv(SCALE*((a.numerator-2*a.denominator)*j +
                    2*EDGES[j]*a.denominator), a.denominator*j*j)
                 for j in range(1, LIMIT+1)]
    col.append(max(0, ceildiv(SCALE*(a.numerator+7*a.denominator),
                              LIMIT*a.denominator)))
    for j in range(LIMIT, 0, -1):
        col[j] = max(col[j], col[j+1])
    return col


def averaged(a, c, H, leaf):
    """Round rewards up and boundary charges down in units of 10^-12."""
    check(len(leaf) >= 3 and len(leaf) % 2 == 1 and leaf[0] == 0)
    check(all(type(v) is int and v > 0 for v in leaf[1:]))
    cuts = list(zip(leaf[1::2], leaf[2::2]))
    check(all(i <= LIMIT for i, _ in cuts))
    total = sum(w for _, w in cuts)
    check(total > 0)
    largest = max(i for i, _ in cuts)
    # Normalize using a common denominator for all 1/ell in this leaf.
    mult = lcm(*(i for i, _ in cuts))
    denom = total*mult
    weights = [(i, w*(mult//i)) for i, w in cuts]
    # A single common denominator for a, c and each mixture term.
    an, ad = a.numerator, a.denominator
    cn, cd = c.numerator, c.denominator
    first_uncut = 2*largest
    upper = [0]
    tail = uncut(a)[min(max(H+1, first_uncut), LIMIT+1)]
    end = min(LIMIT, max(H, first_uncut-1))
    for j in range(1, end+1):
        # saved/denom = average tau; cost/(j*denom) = average 1/max(j,ell)
        saved = sum(w*min(i, max(0, 2*i-j)) for i, w in weights)
        cost = sum(w*min(i, j) for i, w in weights)
        value = (an*cd*denom*j + 2*EDGES[j]*ad*(cd*denom-cn*saved)
                 - 2*cost*ad*cd*j)
        v = ceildiv(SCALE*value, ad*cd*denom*j*j)
        if j <= H:
            upper.append(v)
        else:
            tail = max(tail, v)
    upper.append(tail)
    charges = [0] + [SCALE*sum(w for i, w in cuts if i <= j)//(total*j*(j+1))
                     for j in range(1, H+1)]
    return upper, charges


def maximize(grid, defect, H, low, high, amps, charges):
    # A dynamic program for the maximum over the ordered knots. For each
    # endpoint s, best[s] is the maximum for a last value <= grid[s].
    best = [0]*len(grid)
    for j in range(1, H+1):
        gain = amps[j]-amps[j+1]
        slope = charges[j]
        left, right = low[j-1], high[j-1]
        check(0 <= left <= right < len(grid))
        # The lower endpoints are nondecreasing, so every allowed knot
        # has a feasible prefix.
        if j > 1:
            check(left >= low[j-2] and right >= high[j-2])
        result = [None]*left
        running = None
        for i in range(left, right+1):
            v = best[i] + gain*grid[i] - slope*defect[i]
            if running is None or running < v:
                running = v
            result.append(running)
        result.extend([running]*(len(grid)-right-1))
        best = result
    return grid[-1]*amps[-1] + best[-1]


def walk(unit, grid, defect, H, tree, coefficients):
    check(type(H) is int and 1 <= H < LIMIT)
    stack = [(tree, [0]*H, [len(grid)-1]*H)]
    worst = None
    leaves = 0
    while stack:
        t, lo, up = stack.pop()
        if t[0] == 0:
            bound = maximize(grid, defect, H, lo, up, *coefficients(t))
            leaves += 1
            worst = bound if worst is None else max(worst, bound)
        else:
            i, s, left, right = t
            check(type(i) is type(s) is int and 1 <= i <= H and lo[i-1] < s < up[i-1])
            # Both children include the cut point. Monotonicity propagates
            # a cap to earlier entries and a floor to later entries.
            stack.append((left, lo, [min(x, s) for x in up[:i]] + up[i:]))
            stack.append((right, lo[:i-1] + [max(x, s) for x in lo[i-1:]], up))
    return Q(worst, SCALE*unit), leaves


def one_range(a, b, hi, depth, H, tree):
    unit, grid, defect, c = mesh(depth, hi, b)
    return walk(unit, grid, defect, H, tree, lambda t: averaged(a, c, H, t))


def table(rows, params, verbose=False):
    a, low, end, inherited, cap = map(Q, params)
    check(0 <= low < end <= Q(1, 3) and 0 <= inherited <= Q(1, 3))
    check(0 <= a <= 3)
    maximum = None
    leaves = 0
    for endpoint, depth, H, tree in rows:
        hi = Q(endpoint)
        check(low < hi <= end)
        value, n = one_range(a, max(low, inherited), hi, depth, H, tree)
        if verbose:
            print("interval", low, hi, "leaves", n, "upper", value)
        check(value < cap, f"failed at {low} to {hi} with value {value} > {cap}")
        maximum = value if maximum is None else max(value, maximum)
        leaves += n
        low = hi
    check(low == end)
    return maximum, leaves


def load_and_check(path, params, verbose=False):
    entry, rows = json.loads(Path(path).read_text(encoding="utf8"))
    check(tuple(map(Q, entry)) == tuple(map(Q, params)), "incorrect table parameters")
    maximum, leaves = table(rows, params, verbose)
    print(f"{path.stem:>5s}  ranges={len(rows):3d} leaves={leaves:5d}  "
          f"upper={ceildiv(maximum.numerator*10**9, maximum.denominator)}/1000000000")
    return leaves
