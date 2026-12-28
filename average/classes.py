"""Independent family and recurrence checks, with no floating point arithmetic."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def subsets(a):
    return (frozenset(t) for k in range(len(a)+1) for t in combinations(a, k))


@cache
def increasing(n):
    if not n:
        return (frozenset(), frozenset([frozenset()]))
    low = increasing(n-1)
    return tuple(a | frozenset(x | {n-1} for x in b) for a in low for b in low if a <= b)


def check(n):
    N = 2**n
    f = [0]
    for j in range(N):
        f.append(f[-1]+j.bit_count())
    assert all((2*f[j]+(r+1)*j)*N <= n*j*N+2**r*j*j
               for j in range(1, N+1) for r in range(2*n+3))
    samples = classes = uniform = tight = sharp = 0
    for H in increasing(n):
        h = len(H)
        if not h or 3*h > N:
            continue
        bottom = frozenset(x for x in H if not any(y < x for y in H))
        beta = min(n-Fraction(2*f[i], i) for i in range(1, h+1))
        assert beta >= 2
        for more in subsets(H-bottom):
            P = more | bottom
            if not all(x | y in P for x, y in combinations(P, 2)):
                continue
            # In the original coordinates each point of the up-closure is
            # assigned to the union of all rows below it.
            sizes = Counter(frozenset.union(*(x for x in P if x <= z)) for z in H)
            assert P == sizes.keys()
            m, w = len(P), sum(map(len, P))
            rhs = sum(Fraction(2*f[i], i) for i in sizes.values())
            slack = 2*w-(n+beta)*m+rhs
            assert slack >= 0
            best = max((r+1+beta)*m-Fraction(h*2**r, N) for r in range(n+2))
            assert best <= 2*w
            assert 2**(2*w) > (12*m)**m
            samples += 1
            classes += m
            uniform += len(set(sizes.values())) == 1
            tight += not slack
            sharp += best == 2*w
    return n, samples, classes, uniform, tight, sharp


def recurrence():
    old = (Path(__file__).parent/"rounded.txt").read_text().splitlines()[1:]
    values = list(map(int, (line.split()[1] for line in old)))
    assert len(values) == 1020
    above = [0, 0, 3, 7, 10]
    joint = above.copy()
    f = [sum(k.bit_count() for k in range(m)) for m in range(1025)]
    # Twice the optimal numerator per upper row before division by 2q.
    # Enumerate ranks directly, even when the maximizing rank is not unique.
    upper = [max((r+5)*q-2**r for r in range(14)) for q in range(3073)]
    for m in range(5, 1025):
        direct = []
        combo = []
        for b in range(m, 0, -1):
            a = m-b
            q = max(a, 3*b)
            u = upper[q]
            x = -(-b*u//(2*q))
            y = -(-b*(u-3*q)//q)-f[b]
            direct.append(above[a]+x)
            combo.append(joint[a]+max(x, y))
        above.append(min(direct))
        joint.append(min(combo))
        yield (m, values[m-5], above[m], joint[m], direct.index(above[m]), combo.index(joint[m]))


def weights():
    print("m logarithmic classes combined")
    for m, _, w, v, _, _ in recurrence():
        product = 2**26*m**m*3**(4*m-15)
        assert product % 3 == 0
        # Smallest W satisfying 2^(2W+4m) > product.
        goal = (product.bit_length()+1)//2 - 2*m
        assert 2**(2*goal+4*m-2) < product < 2**(2*goal+4*m)
        assert goal <= w <= v
        if m in (5, 8, 16, 32, 64, 128, 256, 512, 731, 1024):
            print(m, goal, w, v)


def models():
    P, cube = set(), {0}
    for t in range(1, 10):
        N = 1 << (2*t-2)
        P = {x+N for x in P} | {x+3*N for x in cube}
        cube = set(range(4*N))
        assert 3*len(P)+1 == 4*N
        assert sum(x.bit_count() for x in P) == (t+1)*len(P)
        assert all(x | (1 << i) in P for x in P for i in range(2*t))
    print("sharp construction through dimension", 2*t, "with", len(P), "rows")


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--table"]:
        for row in recurrence():
            print(*row)
    elif not sys.argv[1:]:
        print("n families classes uniform tight_aggregate tight_linear")
        for d in range(6):
            print(*check(d))
        weights()
        models()
    else:
        raise SystemExit("Use --table or no option.")
