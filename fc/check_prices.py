"""Exact second check of the 18 polynomial identities in prices.md.

AI research draft without independent human peer review.
The Lean proof does not read this file or its output.
"""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O or -OO.")

# Each node tests one upper bound, taking the left branch on ≤ and the right on ≥.
SPLITS = (
    ('v1/12', ('w7/12', ('v1/32', None, ('h7/24', ('d11/48', None, ('d1/4', None, None)), None)), None), None),
    ('v1/12', None, ('d7/32', ('d3/16', None, None), None)),
    ('d1/4', ('h7/16', ('d5/24', ('v1/4', None, None), None), None), ('v1/12', ('w5/6', None, None), None)),
)

# The labels agree with the supporting lines in ProfileLines.lean.
LINES = {
    1: (1, '0'),
    3: (0, '1/2'),
    4: (-1, '1'),
    7: (1, '1/4'),
    9: (1, '1/4'),
    10: (-3, '3'),
    13: (1, '1/4'),
    15: (-2, '2'),
    19: (0, '5/8'),
    21: (-1, '5/4'),
    22: (2, '1/8'),
    25: (4, '0'),
    31: (-3, '2'),
    35: (-1, '5/4'),
    38: (2, '1/8'),
    40: (0, '5/8'),
    48: (1, '5/16'),
    52: (-2, '3/2'),
    56: (3, '1/16'),
    64: (5, '0'),
    71: (3, '-1'),
    79: (4, '-1/2'),
    102: (2, '-1/2'),
    111: (1, '1/16'),
    117: (-1, '3/4'),
    197: (1, '1/16'),
    266: (4, '-3/2'),
    267: (2, '-15/32'),
}

# Left side minus the products in the middle column equals the last entry.
IDENTITIES = """
A1 3*B:64,111,1 | 1976*hlvl 2136*hlvu 36*hlwu 44*vlvl 64*vuwl | 5/288
A2 18*B:22,3,19 13*B:22,4,19 | 556*hlhu 32*hlvu 868*dudu 248*duvl | 3503/1728
A3 5*B:56,71,31 | 1216*hlvl 2800*hlvu 180*hlwu 1224*dlvl 1404*vlvl | 365/2304
A4 1*B:64,267,266 | 468*hlvu 48*dldu 4524*dlvl 2496*vlvl 2112*vuwl | 3/32
A5 5*B:56,102,4 | 1368*hlvl 1416*hlvu 120*hlwu 24*vlvl 156*vuwl | 95/384
A6 4*B:25,21,3 | 6*hlwl 72*dudu 42*vlvu 111*vlwu 3*wlwl | 1/3
A7 36*A:7,1,4 17*A:7,3,4 | 1440*hlhu 576*dldl 324*duvl 372*vlvl | 37/6
B1 17*B:25,3,35 7*C:25,3 | 768*hlhl 576*hlwl 1128*duvl 240*vlwu | 5/4
B2 1*A:3,197,4 | 284*huvl 224*huvu 48*vuvu 24*vuwu | 1/96
B3 7*A:48,40,19 | 1740*huvl 1348*huvu 84*huwu 280*vuvu 112*vuwu | 7/32
B4 1*C:38,21 | 144*hudu 48*huvl 192*huvu 36*duwu 72*vuvu | 29/384
C1 11*A:117,21,4 1*A:117,21,9 | 3168*hldl 2304*hldu 576*hlwu 288*vlvl | 1/4
C2 1*A:79,21,4 | 228*hlwl 480*dldu 336*dlvl 1152*duvl 312*vlvu | 1/12
C3 113*A:48,40,52 21*C:48,40 | 10404*hldu 65872*hlvl 72652*hlvu 4980*dldl | 227/12
C4 115*A:3,35,4 5*C:3,35 | 4612*hlvu 1380*hlwu 1448*duvl 1852*vlvl | 885/64
C5 1*C:25,3 | 2052*hlvl 2154*hlvu 6*dlvu 102*vlvl | 41/24
C6 7*B:25,10,15 3*C:25,10 | 2200*dlvl 168*dudu 3028*duvl 420*vlvu | 0
C7 8*C:13,15 | 792*hldu 123*hlvl 195*hlvu 792*dldl 72*vlvl | 83/6
""".strip().splitlines()

# The last term uses phi(x) >= min(2*x, 1-x) for x <= 1/2.
# Its breakpoints and those of all preceding terms lie on the grid below.
DEPTH = 6
GRID = 6 * 2**DEPTH


def lower(x):
    result = F(0)
    for k in range(DEPTH):
        x = min(x, 1-x)
        result += x / 2**k
        x *= 2
    x = min(x, 1-x)
    return result + min(2*x, 1-x) / 2**DEPTH


def check_line(j, interval):
    m, b = LINES[j]
    low, high = interval
    assert 0 <= low <= high <= 1
    test = {low, high}
    test.update(F(t, GRID) for t in range(GRID+1) if low*GRID <= t <= high*GRID)
    for x in test:
        assert lower(x) >= m*x + F(b), (j, interval, x)


# A constraint is a triple (a,b,c) meaning a*h + b*d <= c.
VECTORS = {'h': (1, 0), 'd': (0, 1), 'v': (1, -1), 'w': (1, 1)}


def cells(node, rows):
    if node is None:
        points = set()
        for (a, b, c), (r, s, t) in combinations(rows, 2):
            det = a*s - r*b
            if det:
                h, d = F(c*s-t*b, det), F(a*t-r*c, det)
                if all(i*h+j*d <= k for i, j, k in rows):
                    points.add((h, d))
        assert points
        ranges = {}
        for name, (i, j) in VECTORS.items():
            values = [i*h+j*d for h, d in points]
            ranges[name] = (min(values), max(values))
        yield ranges
        return
    cut, left, right = node
    a, b = VECTORS[cut[0]]
    c = F(cut[1:])
    yield from cells(left, rows + [(a, b, c)])
    yield from cells(right, rows + [(-a, -b, -c)])


def line(j, x):
    m, b = LINES[j]
    return m*x + F(b)


def margin(block, which, ids, h, d):
    q = {'A': 9+48*h, 'B': 72*h, 'C': F(30)}[block]
    v = h-d
    s = d+(line(ids[0], v)+line(ids[1], h+d))/2
    if which == 'C':
        return 67*s+(23-108*v)*d - 3*q*(1-h)
    y = line(ids[2], 2*d)
    a = (17-24*h)*s+3*y-12*d+24*d*d-(q-48*h)*(1-h)
    return a if which == 'A' else a+(1-12*v)*d


def check_cell(name, box, row, used):
    lhs, rhs, constant = row.split('|')
    tag, *terms = lhs.split()
    assert name == tag and terms and F(constant) >= 0
    margins, products = [], []
    intervals = [box['v'], box['w'], tuple(2*x for x in box['d'])]
    for word in terms:
        coeff, what = word.split('*')
        which, args = what.split(':')
        ids = list(map(int, args.split(',')))
        assert which in ('A', 'B', 'C') and len(ids) == (2 if which == 'C' else 3)
        for j, interval in zip(ids, intervals):
            check_line(j, interval)
            used.add(j)
        assert int(coeff) > 0
        margins.append((int(coeff), which, ids))
    for word in rhs.split():
        coeff, code = word.split('*')
        assert int(coeff) > 0 and len(code) == 4
        products.append((int(coeff), code[:2], code[2:]))

    # Values on these six points determine a polynomial of total degree <= 2.
    for x, y in [(0, 0), (1, 0), (2, 0), (0, 1), (0, 2), (1, 1)]:
        h, d = F(x), F(y)
        slack = {}
        for key, (a, b) in VECTORS.items():
            slack[key+'l'] = a*h+b*d-box[key][0]
            slack[key+'u'] = box[key][1]-a*h-b*d
        left = sum(k*margin(name[0], w, ids, h, d) for k, w, ids in margins)
        right = sum(k*slack[a]*slack[b] for k, a, b in products)
        assert left-right == F(constant), (name, h, d, left-right, constant)
    return len(margins), len(products), F(constant) == 0


def main():
    cuts = [F('5/18'), F('3/8'), F('5/12'), F('2/3')]
    assert len(SPLITS) == 3
    n = m = p = zeros = 0
    used = set()
    for i, block in enumerate('ABC'):
        rows = [(-1, 0, -cuts[i]), (1, 0, cuts[i+1]), (0, -1, F('-1/6')),
                (-1, 1, 0), (1, 1, 1)]
        count = 0
        for box in cells(SPLITS[i], rows):
            count += 1
            name = block + str(count)
            a, b, z = check_cell(name, box, IDENTITIES[n], used)
            m += a
            p += b
            zeros += z
            n += 1
        print(block, cuts[i], cuts[i+1], count, "cells")
    assert n == len(IDENTITIES) == 18 and used == LINES.keys()
    print(len(used), "supporting lines checked with grid denominator", GRID)
    print(n, "identities,", m, "positive margin coefficients,", p, "nonnegative products")
    print(zeros, "zero residuals and", n-zeros, "positive residuals")


if __name__ == '__main__':
    main()
