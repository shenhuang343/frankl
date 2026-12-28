"""Small independent tests for edge stability, the profile and the witnesses."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise SystemExit("Enable assertions.")


def oriented_cubes(n):
    vertices = list(product((0, 1), repeat=n))
    for spec in product((0, 1, None), repeat=n):
        yield frozenset(i for i, x in enumerate(vertices)
                        if all(v is None or x[j] == v for j, v in enumerate(spec)))


def cpp_counts():
    lines = Path(__file__).with_name("cubes.txt").read_text().splitlines()
    dct = {}
    for line in lines[1:]:
        n, d, *counts = map(int, line.split())
        dct[n, d] = counts
    return dct


def run(n, counts):
    N = 1 << n
    vertices = list(range(N))
    cubes = list(oriented_cubes(n))
    assert len(set(cubes)) == 3**n
    edges = [(x, y) for x, y in combinations(vertices, 2) if (x ^ y).bit_count() == 1]
    assert len(edges)*2 == n*N
    total = strict = sharp = 0
    tally = Counter()
    for m in range(1, N+1):
        d = m.bit_length()-1
        for a in combinations(vertices, m):
            total += 1
            h = frozenset(a)
            dist = min(len(c ^ h) for c in cubes)
            boundary = sum((x in h) != (y in h) for x, y in edges)
            # m log2 m - n*m + boundary >= (3 log2 3 - 4) dist
            left = m**m * 2**(boundary+4*dist)
            right = 2**(n*m) * 3**(3*dist)
            assert left >= right
            sharp += left == right and dist > 0
            strict += left > right
            if 2**d != m:
                continue
            gap = boundary-(n-d)*m
            size_dist = min(len(c ^ h) for c in cubes if len(c) == m)
            assert 2*gap >= m or 2*size_dist < m
            equal = []
            for j in range(1, max(1, d-1)+1):
                eligible = 2**j*size_dist >= m
                assert not eligible or 2**j*gap >= j*m
                equal.append(int(eligible and 2**j*gap == j*m))
            if 0 in h:
                values = [1, 0, int(size_dist == 0), int(2*size_dist >= m),
                          int(2*size_dist >= m and 2*gap == m), *equal]
                for i, x in enumerate(values):
                    tally[d, i] += x
            tally[d, 1] += 1
    for d in range(n+1):
        want = counts[n, d]
        assert want == [tally[d, i] for i in range(len(want))]
    assert total == (1 << N)-1
    print(n, total, len(cubes), strict, sharp)


def costs():
    # Check the large-slice inequality at each integer choice of t and u.
    # The largest allowed link count is the hardest case.
    checked = 0
    for r in range(13):
        N = 2**r
        f = [0]
        for x in range(2*N):
            f.append(f[-1]+x.bit_count())
        for t in range(N//6+1):
            assert 2*f[N-t]+(r+1)*(N+t)+N <= (r+1)*2*N
            for u in range((N+1)//2, N+t+1):
                v = N+t-u
                k = min(u, v+N//2+t)
                assert 2*(f[N-t]+f[v]+v+f[u]+k)+N <= (r+1)*2*N
                checked += 1
    print("Large-slice tests through r=12", checked)


def witnesses():
    # Explicit constructions with all vertices of a d-cube except its top.
    for j in range(1, 17):
        d = j+1
        m = 2**d
        family = set(range(m-1)) | {m}
        n = d+1
        boundary = sum((x ^ (1 << i)) not in family for x in family for i in range(n))
        assert len(family) == m
        assert 2**j*(boundary-(n-d)*m) == j*m
        assert len(family ^ set(range(m))) == 2
    print("Attaining examples checked for j=1,...,16")


if __name__ == "__main__":
    counts = cpp_counts()
    print("n, nonempty families, cubes, strict inequalities, positive-distance linear ties")
    for n in range(5):
        run(n, counts)
    costs()
    witnesses()
