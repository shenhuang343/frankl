"""Exact interval certificate checker for the strengthened section inequality."""
import json
import sys
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "density"))
from check_sections import EDGES, LIMIT, SCALE, ceildiv, check, mesh, uncut, walk


def coefficients(a, c, H, order, leaf):
    """Average cuts (ell,q), rounding rewards up and penalties down."""
    check(len(leaf) >= 4 and len(leaf) % 3 == 1 and leaf[0] == 0)
    check(all(type(v) is int and v > 0 for v in leaf[1:]))
    cuts = list(zip(leaf[1::3], leaf[2::3], leaf[3::3]))
    check(all(ell <= LIMIT and ell <= q < 2*ell for ell, q, _ in cuts))
    total = sum(w for _, _, w in cuts)
    largest = max(q for _, q, _ in cuts)
    mult = lcm(*(ell*q for ell, q, _ in cuts))
    denom = total*mult
    terms = [(ell, q, w*(mult//ell), w*(mult//q)) for ell, q, w in cuts]
    an, ad = a.numerator, a.denominator
    cn, cd = c.numerator, c.denominator
    # Beyond the last q the reward is (a + r_j - 2)/j.
    tail = uncut(a)[min(max(H, largest)+1, LIMIT+1)]
    upper = [0]
    for j in range(1, min(LIMIT, max(H, largest))+1):
        # The three sums divided by denom give the averages of tau,
        # j/max(j,ell) and j*min(1/q,(1/j-1/ell)_+), respectively.
        paid = cost = exit_term = 0
        for ell, q, u, v in terms:
            if j <= q:
                paid += u*min(ell, 2*ell-j)
            cost += u*min(ell, j)
            if j < ell:
                exit_term += min(v*j, u*(ell-j))
        num = (an*cd*denom*j + 2*EDGES[j]*ad*(cd*denom-cn*paid)
               - (2*cost + order*exit_term)*ad*cd*j)
        val = ceildiv(SCALE*num, ad*cd*denom*j*j)
        if j <= H:
            upper.append(val)
        else:
            tail = max(tail, val)
    upper.append(tail)
    charges = [0] + [SCALE*sum(w for ell, _, w in cuts if ell <= j)//(total*j*(j+1))
                     for j in range(1, H+1)]
    return upper, charges


def one_range(a, b, hi, depth, H, order, tree):
    check(type(order) is int and order in (1, 2))
    check(type(depth) is int and 2 <= depth <= 12)
    unit, grid, base, c = mesh(depth, hi, b)
    check(unit % 4 == 0)
    # The grid includes 1/4 whenever it is in the domain.
    gap = [d - (order-1)*2*max(0, x-unit//4) for x, d in zip(grid, base)]
    check(min(gap) >= 0)
    return walk(unit, grid, gap, H, tree, lambda t: coefficients(a, c, H, order, t))


def verify_table(path, spec, verbose=False):
    params, ranges = json.loads(Path(path).read_text(encoding="utf8"))
    check(tuple(map(Q, params)) == tuple(map(Q, spec)))
    a, lo, top, inherited, goal = map(Q, spec)
    check(0 <= lo < top <= Q(1, 3) and 0 <= inherited <= Q(1, 3))
    check(0 <= a <= 3)
    worst = Q(0)
    leaves = 0
    for endpoint, depth, H, order, tree in ranges:
        hi = Q(endpoint)
        check(lo < hi <= top)
        val, n = one_range(a, max(lo, inherited), hi, depth, H, order, tree)
        check(val < goal, f"failed on [{lo},{hi}], upper bound {val}")
        if verbose:
            print(lo, hi, val, n)
        worst = max(worst, val)
        leaves += n
        lo = hi
    check(lo == top)
    print(f"{path.stem:>4s}  ranges={len(ranges):3d}  leaves={leaves:5d}  "
          f"upper={ceildiv(worst.numerator*10**9, worst.denominator)}/1000000000")
    return leaves
