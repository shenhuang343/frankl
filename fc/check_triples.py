"""Exact second check of the 55 polynomial identities in census.md.

AI research draft without independent human peer review.
The Lean proof does not read this file or its output.
"""
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise SystemExit("Run without -O or -OO.")

# Each node tests one upper bound, taking the left branch on ≤ and the right on ≥.
SPLITS = (
    ('d7/24', ('d1/6', None, ('d11/48', None, ('h3/8', ('w13/24', ('w17/32', ('d15/64', None, ('v1/32', ('d1/4', ('h13/48', ('w1/2', None, ('h17/64', ('v1/48', None, None), ('v1/48', None, None))), None), None), None)), None), None), None))), None),
    ('w2/3', ('h1/2', None, ('w5/8', None, ('d1/8', ('h25/48', None, ('w61/96', ('v5/12', None, ('v41/96', ('d5/48', ('v27/64', None, ('w241/384', ('h101/192', None, ('h809/1536', None, ('h1619/3072', None, None))), None)), ('v27/64', ('h67/128', None, None), None)), None)), None)), ('w31/48', None, None)))), ('v1/3', ('v1/12', ('w11/12', None, None), None), None)),
    ('v1/12', ('w5/6', ('v1/32', ('d7/24', ('w13/24', ('w1/2', None, None), None), None), None), ('w7/8', None, None)), None),
    ('w2/3', None, ('d9/32', None, ('v1/12', ('w11/12', None, None), None))),
    ('d5/16', None, ('w3/4', None, None)),
    ('v1/6', ('w11/12', None, None), None),
)

# ProfileLines.lean, SectionLines.lean and TripleLines.lean use these labels.
LINES = {
    1: (1, '0'),
    2: (3, '0'),
    3: (0, '1/2'),
    4: (-1, '1'),
    6: (2, '0'),
    7: (1, '1/4'),
    9: (1, '1/4'),
    10: (-3, '3'),
    11: (3, '-1/4'),
    13: (1, '1/4'),
    15: (-2, '2'),
    17: (-1, '5/4'),
    19: (0, '5/8'),
    21: (-1, '5/4'),
    25: (4, '0'),
    26: (2, '1/8'),
    31: (-3, '2'),
    35: (-1, '5/4'),
    40: (0, '5/8'),
    48: (1, '5/16'),
    52: (-2, '3/2'),
    53: (-4, '4'),
    56: (3, '1/16'),
    60: (-1, '17/16'),
    64: (5, '0'),
    70: (-1, '21/16'),
    71: (3, '-1'),
    87: (-3, '31/16'),
    96: (-1, '17/16'),
    102: (2, '-1/2'),
    117: (-1, '3/4'),
    120: (0, '21/32'),
    125: (0, '21/32'),
    132: (0, '17/32'),
    137: (-2, '49/32'),
    145: (6, '0'),
    150: (0, '17/32'),
    188: (3, '-5/4'),
    234: (2, '-15/32'),
    244: (1, '21/64'),
    265: (2, '-5/8'),
    266: (4, '-3/2'),
    300: (1, '1/64'),
    313: (-5, '3'),
    417: (3, '-63/64'),
    434: (-2, '193/128'),
    447: (5, '-2'),
    481: (2, '-79/128'),
}

# The left side minus the products in the middle column equals the last entry.
IDENTITIES = """
A1 8880*AV:13,1,7 476*AV:13,3,3 703264*AV:13,3,7 | 60125*hlhu 296185*dldl 60125*dlvu | 3625957/1480
A2 4032*AV:6,4,19 | 841*hudu 467*huvl 1175*dudu 710*duvl 131*vlvl | 8827/10952
A3 294828*AV:56,4,31 | 1894794*duvl 2748489*duvu 73707*duwu 439132*vlvl 488270*vlwu | 1368665283/2803712
A4 120*AV:56,313,60 | 7830*duvl 3910*vlvu 3043*vlwu 6938*vuwu 35*wuwu | 6255/43808
A5 624*AW:145,417 | 54653*hlvl 54757*hlvu 52*duwl 1820*vlwl 1872*vuwl | 80483/87616
A6 423576*AV:56,447,137 75036*AW:56,447 | 249306*hldu 15546945*hlvl 16053623*hlvu 211788*vlvl | 520611/2368
A7 222*AW:145,234 | 13499*hlvl 20418*hlvu 3441*vlvl 3441*vlwl | 1379/2048
A8 73926*AV:56,266,31 44178*AW:56,266 | 39368*hldu 3635208*hlvl 3718976*hlvu 36963*vlvl | 8361/256
A9 444*AW:56,234 | 20418*hlvl 10687*hlvu 9694*dlvu 9694*vlvu | 1219/768
A10 444*AW:64,234 | 6494*hlvl 6531*hlvu 312*dlvl 312*dlvu | 963/4736
A11 19458*AV:56,71,31 2742*AW:56,71 | 19458*duvl 146331*vlvl 155135*vlvu 925*wlwu | 29307/1024
A12 49728*AW:25,71 | 157968*hlvl 157968*dlvl 4144*duwl 42715*vlwl 204827*vuwl | 11277/128
A13 444*AW:2,40 | 175*hlvl 138*dlvl 74*dlwl 23*vlwl 87*vuwl | 2735/1152
A14 1992*AV:7,21,4 2324*AW:7,21 | 2071*huvl 1158*huvu 1079*huwu 996*vuvu | 776797/262848
A15 20592*AW:2,35 | 2628*hlhl 1534*duvl 566*vlvu 2885*vlwl 1917*wuwu | 681395/21904
B1 10740*AV:13,1,3 12888*AV:13,40,3 | 19150*hlvu 17363*hlwu 10385*duvl 1429*vlvl | 226435/4107
B2 666*AV:19,21,3 | 2398*dldu 2849*dudu 326*duvl 248*vlvu 196*wlwu | 477/64
B3 74*AV:9,265,117 | 624*dldu 439*dudu 114*duvl 20*vlvu 128*vlwu | 53/64
B4 1685*AV:9,188,48 91*AV:9,188,132 | 1796*dlvu 2812*dlwu 2240*duvu 4144*vlwu | 123433/4608
B5 444*AV:52,188,26 | 3350*hudl 13894*dldl 11950*dldu 1157*vlvu 565*vuwu | 59125/8192
B6 28919*AV:120,188,150 557161*AV:120,188,244 | 97680*hudl 5055120*dlwu 4176000*duwu 1172160*vlwu | 9719655/1024
B7 666*AV:434,188,150 | 888*huvl 33842*dldu 13050*dlwu 57833*dudu 10608*duvu | 530191/49152
B8 1554*AV:120,188,150 | 202530*dldu 47602*dlwu 202789*dudu 51228*duwu 3108*wlwu | 59661539/2359296
B9 111*floor:120,188 | 192640*hldl 35840*hldu 156800*dldl 156800*duwl | 119/8192
B10 185*floor:120,481 | 6720*dlvl 21504*dlwl 3360*vlvl 7392*vlwl 10752*wlwu | 595/3072
B11 222*AV:52,188,244 | 1918*hudl 2240*hudu 248*dlwu 655*dudu 296*wlwu | 58889/16384
B12 37*floor:52,481 | 8904*dldl 1512*dldu 3696*dlvl 3696*duwl | 63/1024
B13 37*floor:120,300 | 7728*dlwl 672*duvl 8400*duwl 336*vlvu 336*wlwl | 49/384
B14 37*floor:87,188 | 4620*hldl 11760*dldl 7140*dldu 4620*duwl | 7/960
B15 703*floor:96,125 | 5040*dldl 2520*dlvl 7455*dlwl 9975*duwl | 1729/640
B16 666*AV:4,265,11 | 5479*dldu 3017*dlvu 1955*dlwl 48*duwl 888*vuwl | 477/64
B17 148*floor:4,70 111*floor:19,70 | 1617*dlwl 1617*duwl | 49/48
B18 8769*top:25,17 | 74655*hlvl 74655*hlvu 185*dlvl 6031*duvl | 81291/1184
B19 111*top:25,53 | 249*hlvl 249*huvl 452*duvl 378*duvu | 0
B20 72072*top:6,15 18168*AW:6,15 402972*AW:7,15 | 63293*hlvu 35095*dlwl 12953*vuwl | 698405/1776
B21 1036*floor:4,15 | 780*dldl 570*dldu 105*dlvl 105*duwl | 98/15
C1 60*EV:56,313,60 | 310*hudu 11215*duvl 11095*duvu 4016*vlwu 4056*vuwu | 2105/2738
C2 15318*EW:64,71 | 22977*hldu 338747*hlvl 452226*hlvu 75184*dlvl 80290*vlvl | 17595/296
C3 2970*EV:64,40,102 5910*EW:64,40 | 70017*hlvl 4440*hlwl 79637*huvl 6665*vlwu | 16645/192
C4 5076*BV:64,3,3 6912*BV:64,3,35 | 16381*duvl 2696*vlvu 7691*vlwl | 0
C5 3926684*BW:56,3 2993652*EW:56,3 | 2993652*hlhl 1545465*huvl 1892659*dlvl 3140014*duvl | 32969674713/1401856
C6 51072*EV:25,10,17 5760*EW:25,10 | 84224*duvl 30667*vlvl 96459*vlvu 49728*wuwu | 21
C7 2718*EV:64,17,10 5274*EV:64,17,17 | 7326*dlwl 44585*vlvl 48914*vlvu 6327*vuwl | 189/64
C8 2145496*BV:13,3,3 738712*BW:13,3 587048*EW:13,3 | 37543*hlhl 549505*dldl 670005*vlvl | 236609073/13690
D1 267168*BV:3,1,3 36432*BV:3,40,3 | 97775*hlvu 263120*hlwu 97775*duvl 54025*vlwu | 65305625/8214
D2 88751*floor:3,15 22344*BW:3,15 84336*EW:3,15 | 10752*huhu 17360*dudu 10752*wlwl | 425873/7104
D3 8769*top:25,17 | 74655*hlvl 74655*hlvu 185*dlvl 6031*duvl | 81291/1184
D4 111*top:25,53 | 452*duvl 378*duvu 249*vlvl 249*vlvu | 0
D5 2276688*top:13,15 4311480*BW:13,15 | 557316*hldl 776340*dlwl 550371*vlwu 191081*wuwu | 248925383/9472
E1 783*cond | 740*huvu 1480*duvl 2220*duvu 740*vlwu | 1305/592
E2 592*cap:2,21 3*cond | 592*hlvl 252*vlvl 400*vlvu 148*wuwu | 24/37
E3 3071*cap:2,17 | 2739*hlhl 332*hldl 332*hlvl 3108*dlvl 3108*duvl | 249/64
F1 74*cap:2,17 | 189*hlvl 315*hlvu 63*vlvl 63*vlwl | 343/592
F2 148*cap:2,53 | 252*huvl 252*duvu 441*vlvl 189*vlvu | 0
F3 2109*cond | 3515*hlvu 8110*dlvl 4595*duvl 3515*vlvl | 247/4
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


P = F(39, 148)
CAP = F(67, 148)
OFFSET = F(10, 148)


def price(block, h):
    return h if block in 'ACE' else CAP


def scale(block, which, h, d):
    q = price(block, h)
    gap = q-(h+2*P)/3
    bonus = q-3*P/2-(h-d)/6
    return OFFSET+3*P/2-h/2+{'A': gap/2, 'B': gap, 'E': gap-bonus}[which[0]]


def margin(block, which, ids, h, d):
    q = price(block, h)
    if which == 'cond':
        return 2*(CAP-q)+5*(h-P)/3-d
    s = d+(line(ids[0], h-d)+line(ids[1], h+d))/2
    base = (P+OFFSET)*s-(q+OFFSET)*(1-h)
    if which == 'floor':
        return base
    if which == 'top':
        return base+(q-P-2*(h-d)/3)*d
    if which == 'cap':
        return base+(CAP-P)*d
    if which[1] == 'V':
        t = 2*h*(1-h)+line(ids[2], 2*d)/8-d/2+d*d-s/2
    else:
        t = h*(1-h)+d/4-s/4
    val = (OFFSET+3*P/2-h/2)*s+t/2-(q+OFFSET)*(1-h)
    gap = q-(h+2*P)/3
    if which[0] == 'A':
        return val+gap*s/2
    val += gap*(s-d)
    if which[0] == 'E':
        val += (q-3*P/2-(h-d)/6)*(2*d-s)
    return val


def check_cell(name, box, row, used):
    lhs, rhs, constant = row.split('|')
    tag, *terms = lhs.split()
    assert name == tag and terms and F(constant) >= 0
    block = name[0]
    margins, products = [], []
    intervals = [box['v'], box['w'], tuple(2*x for x in box['d'])]
    for word in terms:
        coeff, what = word.split('*')
        which, _, args = what.partition(':')
        ids = list(map(int, args.split(','))) if args else []
        if block in 'AB':
            assert which in ('AV', 'AW', 'floor', 'top')
        elif block in 'CD':
            assert which in ('BV', 'BW', 'EV', 'EW', 'floor', 'top')
        else:
            assert which in ('cap', 'cond')
        assert len(ids) == (0 if which == 'cond' else 3 if which.endswith('V') else 2)
        for j, interval in zip(ids, intervals):
            check_line(j, interval)
            used.add(j)
        if which.endswith(('V', 'W')):
            correction = F(1, 4) if which[1] == 'V' else F(1, 8)
            for h in box['h']:
                for d in box['d']:
                    assert scale(block, which, h, d) >= correction
        assert int(coeff) > 0
        margins.append((int(coeff), which, ids))
    for word in rhs.split():
        coeff, code = word.split('*')
        assert int(coeff) > 0 and len(code) == 4
        products.append((int(coeff), code[:2], code[2:]))

    # The cap condition is weak. At a zero constant we also need a strict loss.
    assert F(constant) > 0 or any(w != 'cond' for k, w, ids in margins)
    # Six values determine a polynomial of total degree at most two.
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
    cuts = [P, CAP, F(2, 3)]
    assert len(SPLITS) == 6
    n = m = p = zeros = 0
    used = set()
    for i, block in enumerate('ABCDEF'):
        l, u = cuts[i % 2:i % 2+2]
        rows = [(-1, 0, -l), (1, 0, u), (0, -1, F('-1/10')),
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
        print(block, l, u, count, "cells")
    assert n == len(IDENTITIES) == 55 and used == LINES.keys()
    print(len(LINES), "profile lines checked with grid denominator", GRID)
    print(n, "identities,", m, "positive coefficients,", p, "nonnegative products")
    print(zeros, "zero residuals and", n-zeros, "positive residuals")


if __name__ == '__main__':
    main()
