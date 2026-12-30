"""Independent integer checks for the pair criteria and the energy bounds."""
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O")

LEFT = (0, 358, 636, 894, 1072, 1315, 1484, 1646, 1728, 1954, 2100,
        2245, 2320, 2465, 2532, 2586, 2560, 2764, 2888, 3002, 3040, 3150,
        3192, 3236, 3200, 3312, 3344, 3372, 3328, 3352, 3296, 3224, 3072)
VALUES = LEFT + LEFT[-2::-1]


def grid():
    p = [z+40*i*i for i, z in enumerate(VALUES)]
    assert len(p) == 65
    assert all(x+z >= 2*y for x, y, z in zip(p, p[1:], p[2:]))
    assert all(VALUES[i] >= 248*i-4*i*i for i in range(9))
    assert VALUES[8] == 1728 and VALUES[9] == 1954
    tight = total = 0
    for i in range(65):
        for j in range(i, 65):
            d, m = j-i, i+j
            left = 2*(p[i]+p[j]-p[m//2]-p[(m+1)//2])
            right = min(39*d*d-96*d, 38*d*d-64*d)
            assert left >= right
            total += 1
            tight += left == right
    print("Convex grid", total, "pairs,", tight, "tight")


def extend(prev, half):
    for low in prev:
        for high in prev:
            if low & ~high == 0:
                yield low | high << half


def columns(n):
    return [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]


def energy(n, sections):
    cols = columns(n)
    m = 1 << n
    seen = first = second = 0
    for d in sections:
        h = d.bit_count()
        s = t = 0
        for col in cols:
            v = 2*(d & col).bit_count()-h
            assert v >= 0
            s += v
            t += v*v
        h = min(h, m-h)
        a = 20*s*m+16*t
        b = min(74*h*m-64*h*h, 5*m*m+24*m*h+16*h*h, 10*m*m+8*m*h)
        c = 4096*(s*m+t)
        e = VALUES[64*h//m]*m*m
        assert a >= b and c >= e
        seen += 1
        first += a == b
        second += c == e
    print("Increasing", n, seen, "tight for arc", first, "tight for grid", second)
    return seen


def cuts(n, sections):
    m, cols = 1 << n, columns(n)
    for d in sections:
        h = d.bit_count()
        yield d, m-h, [2*(d & col).bit_count()-h for col in cols]


def remove(x, i):
    return (x & ((1 << i)-1)) | ((x >> (i+1)) << i)


def verify(r, sections):
    # For r <= 4 the two thresholds round to the same integer.
    n, m, cols = r+2, 1 << r, columns(r)
    assert (9*m)//64 == m//8
    table = list(cuts(n-1, sections))
    examples = tested = 0
    for k in range(m//8+1):
        for omitted in combinations(range(m), k):
            miss = sum(1 << x for x in omitted)
            rows = [3*m+x for x in range(m) if not miss >> x & 1]
            # Both weight vectors are scaled by m.
            losses = [2*(miss & c).bit_count() for c in cols]
            arc = [22*m-16*b for b in losses]+[33*m]*2
            grid = [max(144*m, min(180*m, 185*m-160*b)) for b in losses]+[270*m]*2
            for i in range(n):
                need = sum(1 << remove(x, i) for x in rows if x >> i & 1)
                for d, short, dirs in table:
                    if need & ~d:
                        continue
                    for w in (arc, grid):
                        bill = sum(t*p for t, p in zip(dirs, w[:i]+w[i+1:], strict=True))
                        assert bill >= w[i]*short
                    tested += 1
            examples += 1
    print("Free coordinates", r, "families", examples, "admissible cuts", tested)


def example():
    # High bits 6, 7 are the pair. Four tagged copies of each test.
    core = {0, *range(201, 256)}
    rows = set(core)
    for i in (6, 7):
        section = core | {x for x in range(256) if not x >> i & 1}
        for missing in range(1, 5):
            tag = 63 ^ (missing << (3*(i-6)))
            rows.update((tag << 8) | x for x in section)
    rows.update((63 << 8) | x for x in range(256))
    assert all(x | y in rows for x in rows for y in rows)
    assert {x for x in rows if x < 256} == core
    counts = [sum(x >> i & 1 for x in rows) for i in range(8)]
    assert len(rows) == 1776 and counts[6:] == [879, 879]
    assert 2*max(counts[:6]) > len(rows)
    print("Eight marks", len(rows), "rows, counts", *counts)


def main():
    grid()
    example()
    cubes = [[0, 1]]
    for n in range(1, 6):
        cubes.append(list(extend(cubes[-1], 1 << (n-1))))
    for r in range(5):
        verify(r, cubes[r+1])
    for n, cube in enumerate(cubes):
        energy(n, cube)
    assert energy(6, extend(cubes[5], 32)) == 7828354


if __name__ == "__main__":
    main()
