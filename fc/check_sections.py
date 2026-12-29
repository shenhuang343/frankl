"""Exact second check of the 44 polynomial identities in sections.md.

AI research draft without independent human peer review.
The Lean proof does not read this file or its output.
"""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O or -OO.")

# Each node tests one upper bound, taking the left branch on ≤ and the right on ≥.
SPLITS = (
    ('w7/12', ('v1/12', ('w13/24', ('v1/32', None, ('d5/24', None, ('d15/64', None, ('w17/32', ('h7/24', ('w33/64', ('v1/24', None, None), None), None), None)))), None), ('h5/16', None, None)), None),
    ('d7/24', ('v3/16', ('d11/48', None, None), ('v11/48', ('w19/32', None, ('d5/24', ('v7/32', ('v5/24', None, ('w29/48', None, None)), ('d3/16', None, ('w29/48', None, None))), ('w5/8', None, None))), ('w19/32', None, None))), ('d1/3', None, None)),
    ('w5/6', ('v1/4', ('v1/12', None, ('w2/3', ('d11/48', ('w19/32', None, ('v11/48', ('v5/24', ('d7/32', None, None), ('w5/8', ('v7/32', None, ('d3/16', None, ('h5/12', None, None))), None)), ('d3/16', ('h5/12', None, None), None))), None), None)), None), ('v1/3', None, None)),
)

# The labels agree with the supporting lines in ProfileLines.lean and SectionLines.lean.
LINES = {
    1: (1, '0'),
    2: (3, '0'),
    3: (0, '1/2'),
    4: (-1, '1'),
    6: (2, '0'),
    7: (1, '1/4'),
    9: (1, '1/4'),
    10: (-3, '3'),
    15: (-2, '2'),
    19: (0, '5/8'),
    21: (-1, '5/4'),
    22: (2, '1/8'),
    25: (4, '0'),
    26: (2, '1/8'),
    35: (-1, '5/4'),
    38: (2, '1/8'),
    40: (0, '5/8'),
    48: (1, '5/16'),
    52: (-2, '3/2'),
    56: (3, '1/16'),
    60: (-1, '17/16'),
    64: (5, '0'),
    69: (-1, '17/16'),
    71: (3, '-1'),
    78: (-2, '1'),
    86: (-3, '7/4'),
    96: (-1, '17/16'),
    111: (1, '1/16'),
    117: (-1, '3/4'),
    120: (0, '21/32'),
    125: (0, '21/32'),
    127: (1, '1/16'),
    155: (-2, '11/8'),
    186: (3, '-1/2'),
    197: (1, '1/16'),
    234: (2, '-15/32'),
    244: (1, '21/64'),
    254: (2, '-1/8'),
    265: (2, '-5/8'),
    366: (-1, '49/64'),
    389: (-2, '15/8'),
    417: (3, '-63/64'),
    427: (-2, '177/128'),
    497: (-1, '81/64'),
    514: (2, '-15/128'),
}

# Left side minus the products in the middle column equals the last entry.
IDENTITIES = """
A1 11*D:64,234 | 218920*hlvl 210740*hlvu 10600*dlvl 3080*duwl 15880*vuwl | 1067/128
A2 1*B:25,-2,9 | 2760*hlhu 2760*hldl 560*hlvu 2280*dlvl 2760*vlvl | 125/12
A3 41*B:56,-3,60 | 22960*hudu 262560*duvl 225660*duvu 68160*vlvl 85380*vlvu | 2911/640
A4 161*D:64,417 35*D:64,-3 | 154840*hlhu 13616840*hlvl 13611940*hlvu 39200*dldl | 27713/640
A5 7344*D:22,234 11671*D:22,-3 | 1211560*hlwl 152980400*vlvl 152712840*vlvu 3535440*vlwu | 7894795/256
A6 5*D:56,234 | 8004*hlvl 7704*hlvu 41332*vlwl 43032*vuwl 700*wlwu | 133/512
A7 1*D:22,111 | 5654*hlvu 15086*dlvl 20940*dlvu 5584*vlwl 70*wlwu | 18449/4608
A8 2*D:56,71 | 2056*hlvl 840*huwl 1936*dlvl 13465*vlwl 15801*vuwl | 487/64
A9 3*D:25,40 | 4634*hlvl 3834*hlvu 2240*duvl 1640*vlvu | 147/40
A10 2143*A:7,3,4 28601*A:7,3,19 4746*A:7,4,19 | 4304160*huvl 1328880*dldl 8608320*dlvu | 348985/24
A11 139*A:7,1,4 2*A:7,3,4 | 3812*hlhu 74588*hldu 35388*hlvu 39480*dldl | 2773/48
A12 1*B:2,21,3 6*D:2,21 | 1092*huvl 1512*huvu 1190*vlwu 490*wuwu | 35/4
B1 1336*A:48,1,19 653*C:48,1 | 787200*huhu 8413600*dlvu 7726080*duvu | 3323/4
B2 2*C:38,40 | 1000*dlvl 960*dlwl 920*duvu 345*vlvu 2265*vuvu | 14/15
B3 1*A:48,197,4 | 120*hudu 5164*duvu 3017*vlwu 2782*vuvu 355*vuwu | 2287/4608
B4 3*A:26,21,9 | 53776*hudl 55216*hudu 60*huvl 690*vuvu 150*wuwu | 6887/1920
B5 1*A:117,127,254 | 120*hudu 3876*huvl 25602*dlvu 29598*duvu 4276*vuvu | 733/512
B6 11*A:117,389,120 | 420840*hudl 431400*hudu 9020*huvu 15520*dlvu 12440*duvu | 935/64
B7 1*A:48,127,86 | 22716*huvl 8028*huvu 15028*duvl 14778*vuwu 30*wuwu | 13/80
B8 11*A:48,127,186 | 1320*hldl 249720*hlvu 47080*dlvl 200880*duvu 251040*vuvu | 143/80
B9 1*A:48,389,514 | 960*hudu 147760*huvl 117980*huvu 30040*duvu 30320*vuvu | 7207/5760
B10 13*A:26,389,52 | 140950*hlwu 117260*hudu 61230*huvu 88560*duwu 84920*vuwu | 351/80
B11 732*A:26,265,52 143*C:26,265 | 20160*hudu 5986240*huvl 5732800*huvu 273600*vuvu | 1223/20
B12 3*A:78,-1,4 | 65892*hudl 67092*hudu 10768*dlvu 11968*duvu 2040*vuvu | 12899/3840
B13 1*A:78,127,427 | 133640*hudl 133760*hudu 21460*huvl 21720*duvu 22000*vuvu | 449/640
B14 19*C:22,15 | 18240*hudu 60000*huvl 87360*huvu 17760*vlwu 8640*vuwu | 437/12
B15 607*C:25,3 268*D:25,3 | 136640*hldl 276640*hlwl 6720*duvl 338240*vlvl | 63/2
C1 1*C:25,3 | 8160*hlvl 8508*hlvu 132*dlvu 348*vlvl | 37/12
C2 7*A:78,-1,4 | 36710*hldl 72510*hldu 1960*hlvu 31880*dldl 29920*dlvl | 90293/11520
C3 1197*A:244,1,69 56*A:244,40,69 | 1395520*hlhu 26343890*hldl 25985210*hldu 350840*vlvl | 46361/1280
C4 1*C:26,1 | 26280*hlvl 16560*hlvu 9240*dlvl 9720*vuwl | 27/160
C5 1*A:117,389,120 | 3916*hldl 7020*hldu 140*hlvu 1272*dlvl 1552*dlwl | 85/64
C6 2*A:366,127,86 | 41895*hlhu 40215*hldl 23145*dlvl 32240*vlvl 8535*vlwl | 387/640
C7 1*A:48,497,254 | 21974*hldu 560*hlwu 11346*dldl 16800*dlvl 5734*dlwl | 387/1280
C8 1*A:48,389,9 | 11880*hldl 11040*hldu 420*hlwu 120*dlvl 400*duvl | 185/128
C9 3*A:117,1,96 | 12280*hldu 1680*hlwu 5720*dlvl 14280*dlwl 7720*duwl | 235/48
C10 1*A:78,127,155 | 1400*hldu 13236*hlvl 13656*hlvu 4512*dlwl 4232*duwl | 137/320
C11 1*A:78,21,4 | 4056*hldl 2308*hlvl 1268*hlwu 730*vuwl 450*wlwu | 385/1152
C12 8*A:78,21,19 | 1240*dlvu 1000*duvl 18570*duwl 9845*vuwl 8725*wlwl | 85/18
C13 1*C:48,125 | 7680*hlvl 7680*hlvu 4720*dlvl 5200*dlvu | 417/80
C14 481*C:7,15 | 123360*hlvl 136320*hlwu 136320*dlwl 53760*vlvl 40800*vuwl | 5923/3
C15 3*A:3,35,4 | 420*dlvl 1840*duvl 420*duwl 710*vlvu 550*vuwl | 5/12
C16 5*C:6,10 12*D:6,10 | 4800*duvl 1680*duwu 1680*vlvu | 0
C17 1*C:4,10 | 1740*hudl 1536*hudu 276*dlvu 204*dudu | 85/3
""".strip().splitlines()

# The last term uses phi(x) >= min(2*x, 1-x) for x <= 1/2.
# Its breakpoints and those of all preceding terms lie on the grid below.
DEPTH = 8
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
    q = {'A': 114+560*h, 'B': -36+960*h, 'C': F(360)}[block]
    v = h-d
    j = ids[1]
    b = line(j, h+d) if j >= 0 else {-1: F(45, 64), -2: F(2, 3), -3: F(3, 2)-4*d}[j]
    s = d+(line(ids[0], v)+b)/2
    if which == 'C':
        return 268*s+(92-480*v)*d-q*(1-h)
    if which == 'D':
        return (275-280*h)*s+70*d+(15-200*v)*d-(q-280*h)*(1-h)
    y = line(ids[2], 2*d)
    a = (205-280*h)*s+35*y-140*d+280*d*d-(q-560*h)*(1-h)
    return a if which == 'A' else a+(15-200*v)*d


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
        assert which in 'ABCD' and len(which) == 1 and len(ids) == (2 if which in 'CD' else 3)
        for i, (j, interval) in enumerate(zip(ids, intervals)):
            if j < 0:
                # The three implications themselves are proved in SectionGap.lean.
                assert i == 1 and j in (-1, -2, -3)
                wl, wu = interval
                dl, du = box['d']
                if j == -1:
                    assert F(13, 32) <= wl and wu <= F(19, 32) and du <= F(3, 16)
                else:
                    assert F(11, 24) <= wl and wu <= F(13, 24)
                    assert du <= F(5, 24) if j == -2 else dl >= F(5, 24)
            else:
                check_line(j, interval)
            used.add(j)
        assert int(coeff) > 0
        margins.append((int(coeff), which, ids))
    for word in rhs.split():
        coeff, code = word.split('*')
        assert int(coeff) > 0 and len(code) == 4
        products.append((int(coeff), code[:2], code[2:]))

    if not F(constant):
        # vl + wu = 2*du. The first two products dominate 3360*du^2.
        assert box['d'][1] == F(1, 2) and box['v'][0] == 0 and box['w'][1] == 1
        assert (4800, 'du', 'vl') in products and (1680, 'du', 'wu') in products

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
    cuts = [F('11/40'), F('3/8'), F('33/80'), F('2/3')]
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
    assert n == len(IDENTITIES) == 44 and used == LINES.keys() | {-1, -2, -3}
    print(len(LINES), "profile lines checked with grid denominator", GRID)
    print("All three section bounds used within their proved domains")
    print(n, "identities,", m, "positive margin coefficients,", p, "nonnegative products")
    print(zeros, "zero residuals and", n-zeros, "positive residuals")


if __name__ == '__main__':
    main()
