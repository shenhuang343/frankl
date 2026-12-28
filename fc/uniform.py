"""Verify the seven-point data and the perturbation bounds with exact arithmetic."""
from fractions import Fraction as F
from math import comb
from itertools import combinations

BLOCKS = (27, 53, 54, 60, 71, 75)
TRIPLE = 52
W = [62, 62, 56, 55, 58, 39, 37]
U = [36, 36, 32, 32, 33, 22, 22]
Z = [29, 29, 44, 16, 44, 34, 15]
NUM = [72376046, 72376046, 65818647, 64264016, 68078427, 45597843, 43172736]
D = 162809


def need(test):
    if not test:
        raise ArithmeticError("uniform check failed")


def dot(x, y):
    need(len(x) == len(y))
    return sum(a*b for a, b in zip(x, y))


def mv(mat, vec):
    return [dot(row, vec) for row in mat]


def direct(n, rows, extra=True):
    """Make each lower face and all its translates by one generator."""
    matrix, sizes = [], []
    for i in range(n):
        if not extra and i >= 8:
            break
        face = [x for x in range(1 << n) if not x & (1 << i)]
        test = {x | g for x in face for g in (0,)+rows}
        matrix.append([2*sum((x >> j) & 1 for x in test)-len(test) for j in range(n)])
        sizes.append(len(test))
    return matrix, sizes


def inverse(mat):
    n = len(mat)
    eye = [[int(j == i) for j in range(n)] for i in range(n)]
    a = [[F(v) for v in r+e] for r, e in zip(mat, eye)]
    for j in range(n):
        i = next(i for i in range(j, n) if a[i][j])
        a[j], a[i] = a[i], a[j]
        a[j] = [v/a[j][j] for v in a[j]]
        for i in range(n):
            if i != j:
                a[i] = [x-a[i][j]*y for x, y in zip(a[i], a[j])]
    b = [row[n:] for row in a]
    need([mv(mat, col) for col in zip(*b)] == eye)
    need([mv(b, col) for col in zip(*mat)] == eye)
    return b


def norm(mat):
    return max(sum(map(abs, row)) for row in mat)


def concrete(r, size):
    # Use any 343 weight-five traces on an eleven-bit exterior cube.
    traces = list(combinations(range(11), 5))
    copies = [47, 47, 72, 26, 72, 56, 23]
    need(len(traces) == 462 and sum(copies) == 343)
    ground = {0}
    for g in BLOCKS:
        ground.update([x | g for x in ground])
    bal = [2*sum((x >> j) & 1 for x in ground)-len(ground) for j in range(7)]
    need(len(ground) == 16 and bal == [8, 8, 8, 4, 8, 2, -2])
    final = [b+c for b, c in zip(bal, mv(zip(*r), copies))]
    need(final == [-2, -2, -18, -10, -6, -44, -4])
    length = len(ground)+dot(copies, size)+128*sum(comb(11, k) for k in range(6, 12))
    print("18 points, rows", length, "balances", *final)


def alternatives():
    data = [
        (BLOCKS, TRIPLE, Z),
        ((29, 39, 60, 71, 75, 83), 67, [225, 181, 114, 69, 69, 55, 122]),
        ((45, 51, 60, 71, 75, 83), 67, [78, 63, 25, 25, 23, 37, 42]),
    ]
    for sets, extra, z in data:
        q, b = direct(7, sets)
        v = mv(inverse(q), b)
        need(min(v) > 0 and mv(q, v) == b)
        r, _ = direct(7, sets+(extra,))
        need(min(z) > 0 and max(mv(zip(*r), z)) < 0)
        print("simultaneous", *sets, "positive x and strict deficit", *mv(zip(*r), z))


def base():
    need(all(g.bit_count() == 4 for g in BLOCKS))
    q, sizes = direct(7, BLOCKS)
    r, size = direct(7, BLOCKS+(TRIPLE,))
    need(mv(q, W) == [5, 5, 24, 8, 20, 4, 8])
    need(mv(r, U) == [-7, -7, -10, -10, -6, -16, -24])
    need(mv(zip(*r), Z) == [-2, -2, -10, -6, -6, -14, -46])
    need(mv(q, NUM) == [D*h for h in sizes])
    den = D+sum(NUM)
    need(den == 431846570)
    for h, row in zip(sizes, q):
        need(dot([h+t for t in row], NUM) == h*den)
    print("Q, h")
    for row, h in zip(q, sizes):
        print(*row, h)
    print("R, changes")
    for i, (a, b) in enumerate(zip(q, r)):
        if a != b:
            print(i+1, *b)
    print("Qw", *mv(q, W))
    print("Ru", *mv(r, U))
    print("zR", *mv(zip(*r), Z))
    print("denominator", den)
    concrete(r, size)
    alternatives()
    t, b = direct(8, tuple(x+128 for x in BLOCKS))
    mat = [row+[0] for row in q]+[t[-1]]
    rhs = sizes+[b[-1]]
    need(mat[-1] == [15, 15, 15, 9, 15, 11, 7, -101] and rhs[-1] == 155)
    inv = inverse(mat)
    sol = mv(inv, rhs)
    need(sol[:-1] == [F(a, D) for a in NUM])
    need(norm(q) <= 100 and norm(inv) <= 6)
    need(265 < min(sol) and max(sol) < 445)
    print("limit inverse norm", norm(inv))
    print("limit solution", *sol)
    return mat, rhs


def number(n, k):
    return 0 if k < 0 else comb(n, k)


def folded(s, m, mat, rhs):
    p = F(sum(comb(m, j) for j in range(s)), 2**m)
    r = F(sum(comb(m-1, j) for j in range(s-1)), 2**(m-1))
    g = F(m*comb(m-1, s-1), 2**m)
    f = F((m-1)*number(m-2, s-2), 2**(m-1))
    a, b = [], []
    for i, row in enumerate(mat[:7]):
        old = [(1-p)*u - (64*p if j == i else 0) for j, u in enumerate(row[:7])]
        a.append(old+[(rhs[i]-64)*g])
        b.append((1-p)*rhs[i]+64*p)
    a.append([(1-r)*t for t in mat[7][:7]]+[-101-27*r+27*f])
    b.append(155-27*r)
    need(0 <= r <= p and 0 <= max(g, f) <= m*p)
    need(norm([[t-v for t, v in zip(x, y)] for x, y in zip(mat, a)]) <= 228*m*p)
    need(max(abs(x-y) for x, y in zip(rhs, b)) <= 27*m*p)
    return a, b


def lift_checks(mat, rhs):
    # Check the eight rows against uncompressed calculations on small cubes.
    count = 0
    for m in range(2, 8):
        for s in range(1, m+1):
            a, b = folded(s, m, mat, rhs)
            blocks = tuple(g+(x << 7) for g in BLOCKS for x in range(1 << m)
                           if x.bit_count() == s)
            full, h = direct(7+m, blocks, extra=False)
            for i, row in enumerate(full):
                scale = 2**(m-int(i == 7))
                need([scale*v for v in a[i]] == row[:7]+[sum(row[7:])])
                need(scale*b[i] == h[i])
            count += 1
    print("direct comparisons", count)
    for s in [1, 2, 3, 8, 20, 34, 35, 100, 250]:
        a, b = folded(s, 3*s+25, mat, rhs)
        need(min(mv(inverse(a), b)) > 0)
    # The ratio of successive bounds crosses one at s = 34.
    need(125*(3*33+28) > 128*(3*33+25))
    need(125*(3*34+28) <= 128*(3*34+25))
    peak = 127*4**33*F(5, 8)**127
    need(peak < F(1, 8192))
    err = F(6*(27+228*445), 8192-6*228)
    need(err < 90)
    print("peak below 1/8192, displacement at most", err)


if __name__ == "__main__":
    lift_checks(*base())
