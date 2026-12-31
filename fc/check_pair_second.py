"""Integer split tests, orbit sizes and explicit certificates on 12 to 17 marks."""
from itertools import combinations
from math import comb, factorial, prod
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run without -O")

old = run_path(str(Path(__file__).with_name("check_pair_limit.py")))


def arithmetic():
    for d in range(9, 15):
        scale = 1 << (d-9)
        k = 31*scale
        assert old["bracket"](d) == k
        phi = [0]
        for x in range(k):
            phi.append(phi[-1]+d-1-2*x.bit_count())
        assert phi[k]+k == 129*scale
        ok = []
        for l in range(k//2+1):
            split = k-2*l+phi[l]+phi[k-l]
            if 24*split < 100*k:
                ok.append(l)
        assert ok == [0, 15*scale] + ([k//2] if scale > 1 else [])
        sizes = [(x, y) for x in range(d+1) for y in range(d-x+1)
                 if 129 <= 31*x+y and 24*(31*x+y) < 3100]
        assert sizes == [(4, 5)]
        assert 24*129+2 < 3100 <= 24*129+31
        print("Dimension", d, "omissions", k, "admissible split sizes", *ok)


def counts(n, t):
    """Stabilizer of the pivot, the four zeros, and the two overlapping subsets."""
    m = n-2
    parts = [1, 4, t, 5-t, 2-t, n-12-(2-t)]
    assert min(parts) >= 0 and sum(parts) == m
    den = prod(factorial(r) for r in parts)
    assert factorial(m) % den == 0
    return factorial(m)//den


def generate(n):
    """Construct every labelled projection on twelve or thirteen marks."""
    m = n-2
    points = set(range(m))
    columns = [sum(1 << x for x in range(1 << m) if x >> j & 1) for j in points]
    seen = set()
    occurrences = [0]*3
    for i in points:
        for z in combinations(points-{i}, 4):
            fixed = set(z)
            other = points-fixed-{i}
            a = columns[z[0]] | columns[z[1]] | columns[z[2]] | columns[z[3]]
            for b in combinations(other, 5):
                g = columns[b[0]] & columns[b[1]] & columns[b[2]] & columns[b[3]] & columns[b[4]]
                high = columns[i] & (a | g)
                for j, k in combinations(other, 2):
                    low = (columns[j] | columns[k]) & ~columns[i]
                    mask = low | high
                    assert mask.bit_count()*1024 == 865*(1 << m)
                    assert mask not in seen
                    seen.add(mask)
                    occurrences[len(set(b) & {j, k})] += 1
    return occurrences


def obstruction(n, t):
    """Reconstruct a failing example for every intersection size."""
    d = n-3
    p, q, i = 1 << (d+1), 1 << (d+2), 1 << d
    z = (1 << 4)-1
    five = ((1 << 5)-1) << 4
    j = (((1 << t)-1) << 4) | (((1 << (2-t))-1) << 9)
    assert j.bit_count() == 2 and (j & five).bit_count() == t and j < i
    rows = [0]+[p | q | x for x in range(i) if x & j]
    rows.extend(p | q | i | x for x in range(i) if x & z or x & five == five)
    assert len(rows)-1 == 865*(1 << (d-9))
    core = i | j
    scale = 10*i
    weights, minima, tests = [], [], []
    for k in range(n):
        u = 1 << k
        if u in (p, q):
            w, roots = 75*scale, [p ^ q ^ u, core]
        elif u == i:
            w = 50*scale-3
            roots = [p, q]+[z | (1 << a) for a in range(4, 9)]
        elif u & j:
            w, roots = 50*scale+1, [p, q]
        else:
            w, roots = 48*scale, [p, q, core]
        weights.append(w)
        minima.append(roots)
        # Inclusion-exclusion on deleted subcubes. The verifier reconstructs the rows directly.
        values = [0]*n
        for r in range(1, len(roots)+1):
            for sub in combinations(roots, r):
                union = 0
                for a in sub:
                    union |= a
                size = (-1)**r * (1 << (n-1-union.bit_count()))
                values[k] += size
                for a in range(n):
                    if union >> a & 1:
                        values[a] -= size
        tests.append(values)
    proof = {"kind": "non-FC", "potential": weights, "minima": minima,
             "multiplicities": old["solver"]["multipliers"](tests)}
    status, _, worst = old["verify"](old["encode"](n, rows), proof)
    assert status == "non-FC" and worst < 0
    return worst


def main():
    arithmetic()
    print("Marks, counts at intersection 0 1 2, total, certificates verified")
    for n in range(12, 18):
        sizes = [0]*3
        total = (n-2)*comb(n-3, 4)*comb(n-7, 5)*comb(n-7, 2)
        for t in range(max(0, 14-n), 3):
            sizes[t] = counts(n, t)
            assert obstruction(n, t) < 0
        assert sum(sizes) == total
        if n <= 13:
            assert generate(n) == sizes
        expected = [n, 865*(1 << (n-12)), *sizes, total]
        for name in ["pair-second.md", "pair-second-zh.md"]:
            path = Path(__file__).with_name(name)
            lines = [line for line in path.read_text(encoding="utf-8").splitlines()
                     if line.startswith(f"| {n} |")]
            assert len(lines) == 1
            assert [int(x.replace(",", "")) for x in lines[0].split("|")[1:-1]] == expected
        print(n, *sizes, total, sum(x > 0 for x in sizes), flush=True)


if __name__ == "__main__":
    main()
