"""Check upper grids for triples, both LP values on two quadruple grids,
and both forms of the three- and four-position feasibility test.
Use python3 -IBS fc/check_intervals.py. No solver is needed.
"""

import json
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path
from runpy import run_path


folder = Path(__file__).resolve().parent
source = run_path(str(folder / "share_program.py"))
check = source["check"]
triples, edges, generic = (source[name] for name in ("triples", "edges", "generic"))
triple_last, quad_last = source["triple_last"], source["quad_last"]


def accepts(m, e, upper):
    """The exact row test on three labels."""
    s = sum(F(m, m+3*(i+upper)) for i in e)
    return s < 1 if upper else s <= 1


def test_pricing(m, s, cap, row):
    """The price of a multiset is at most the best score under its capacity."""
    best = [0]
    for k in range(1, m):
        best.append(max(best[k-i]+s[i] for i in range(1, k+1)))
    check(best[-1] <= cap, (m, best))
    check(s == sorted(s), (m, s))
    for e in triples(m, True):
        check(sum(s[i] for i in e) >= row, (m, e, row))


def triple_upper(m):
    b = m-1
    if m <= 8:
        s = {
            3: [1, 2], 4: [0, 2, 2], 5: [0, 1, 2, 2], 6: [0, 1, 1, 2, 2],
            7: [0, 0, 3, 4, 6, 6], 8: [0, 0, 1, 2, 2, 3, 3]
        }[m]
        test_pricing(m, [0]+s, s[-1], 2*s[-1])
        # One row. Two of its labels share the second point.
        check(any(accepts(m, (b, i, b-i), True) for i in range(1, b)), m)
        return F(3, 2)

    path = []
    a = b
    for _ in range(7):
        q = triple_last(m, a, b, True)
        if q >= m:
            break
        check(accepts(m, (a, b, q), True), (m, a, q))
        check(q >= m//3 and (not path or q > path[-1]), (m, q, path))
        path.append(q)
        a = b-q
    d = len(path)
    check(4 <= d <= 6, (m, path))
    ranks = [sum(q <= i for q in path) for i in range(m)]
    s = [0 if i < path[0] else 2*d if i > b-path[0]
         else ranks[i]+d-ranks[b-i] for i in range(m)]
    test_pricing(m, s, 2*d, 4*d+2)
    return F(3*d, 2*d+1)


def check_triples():
    found = {}
    for m in range(3, 60):
        found.setdefault(triple_upper(m), []).append(m)
    for v in sorted(found, reverse=True):
        print("U3 =", v, "at", *found[v])
    # For all larger m use four price levels with cutoffs given in the proof.
    a = F(4, 9)+F(8, 9*60)
    b = F(5, 9)
    c = F(2, 3)+F(2, 3*60)
    for x in ((a, c, 1), (b, b, 1), (b, c, c)):
        slack = sum(F(1)/(1+3*t) for t in x)-1
        check(slack >= 0, x)
        print("Tail margin", slack)
    print("U3 = 4/3 at every M >= 60 by the four-score argument.")


def exact_quadruple(m, cert, upper):
    """Check a scaled primal price vector and a dual linear combination."""
    d, p, w = (cert[key] for key in ("scale", "prices", "balances"))
    check(type(d) is int and d > 0, d)
    check(len(p) == m and all(type(t) is int and t >= 0 for t in p), p)
    v = p[-1]
    price = [0]+p[:-1]
    check(price[-1] <= v and price == sorted(price), price)
    for k in range(2, m):
        for i in range(1, k):
            check(price[i]+price[k-i] <= price[k], (i, k))
    rows = set(edges(4, m, upper))
    for e in rows:
        check(sum(price[i] for i in e) >= 4*d, e)
    # Start with d copies of v - p_{m-1} >= 0. Add multiples of
    # p_{i+j} - p_i - p_j >= 0 and of row inequalities sum p >= 4.
    balance = [0]*m
    balance[-1] = -d
    total = 0
    for mass, *e in w:
        check(type(mass) is int and mass > 0 and
              all(type(i) is int and 0 < i < m for i in e), (mass, e))
        if len(e) == 2:
            i, j = e
            check(i+j < m, e)
            balance[i+j] += mass
            balance[i] -= mass
            balance[j] -= mass
        else:
            check(tuple(e) in rows, e)
            total += 4*mass
            for i in e:
                balance[i] += mass
    check(max(balance) <= 0 and total == v, (m, balance, total, v))
    print("U4" if upper else "G4", m, F(v, d), "row tests", len(rows),
          "positive multipliers including cap", len(w)+1)


def check_formulae():
    n = 0
    for m in range(2, 20):
        for upper in (False, True):
            for h, last in ((3, triple_last), (4, quad_last)):
                for e in combinations_with_replacement(range(1, m), h):
                    x = generic(tuple(i+upper for i in e), m, upper)
                    y = last(m, *e[:-1], upper) <= e[-1]
                    check(x == y, (m, e, upper, x, y))
                    n += 1
    print(n, "comparisons with Fourier-Motzkin elimination passed.")


if __name__ == "__main__":
    check_triples()
    tables = json.loads((folder / "price_certificates.json").read_text())
    check(set(tables) == {"49", "126"}, "missing certificate")
    for key, (left, right) in tables.items():
        exact_quadruple(int(key), left, False)
        exact_quadruple(int(key), right, True)
    check_formulae()
