"""Verify a signed extension, using the rows of the tests directly on small cubes.

AI research draft without independent human peer review.
This checker reconstructs the input tests. It does not solve the linear system.
"""
import argparse
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path
import json

folder = Path(__file__).resolve().parent
old = run_path(str(folder / "check_extension.py"))
require = old["require"]
natural = old["natural"]


def core(data, omit):
    require(type(omit) is bool)
    out = set() if omit else {0}
    for row in data["rows"]:
        x = sum(1 << (i-1) for i in row)
        require(x != 0 or not omit)
        out.update({x} | {x | t for t in out})
    return out


def mark(rows, j):
    return sum(1 if x >> j & 1 else -1 for x in rows)


def tests(n, proof):
    return [old["test_rows"](proof, i+1, n) for i in range(n)]


def all_layers(n, families):
    require(len(families) == n)
    cube = set(range(1 << n))
    return [set(a) for a in families] + [cube-{1 << i} for i in range(n)] + [cube-{0}]


def check_layers(n, initial, layers):
    """Check every stability and union condition that defines a test."""
    require(all(0 <= x < 1 << n for x in initial))
    require(all(x | y in initial for x, y in combinations(initial, 2)))
    for rows in layers:
        require(all(0 <= x < 1 << n for x in rows))
        require(all(x | y in rows for x, y in combinations(rows, 2)))
        require(all(x | y in rows for x in rows for y in initial))


def shape(n, w):
    copies = [natural(k) for k in w["copies"]]
    require(len(copies) == 2*n+1)
    b, s, r = (natural(w[key]) for key in ("bits", "tag_bits", "level"))
    require(natural(w["extra"]) == b+s)
    cap = 1 << b
    chunks = sum((x+cap-1)//cap for x in copies)
    require(natural(w["tags"]) == chunks <= comb(s, r))
    require((1 <= r <= s) if chunks else b == s == r == 0)
    full = sum(comb(s, k) for k in range(r+1, s+1))*cap
    require(natural(w["full_traces"]) == full)
    return b, s, r, full, copies


def check_sum(n, initial, vectors, sizes, w):
    _, _, _, full, copies = shape(n, w)
    require(len(vectors) == len(sizes) == len(copies))
    total = len(initial) + (full << n) + sum(k*v for k, v in zip(copies, sizes))
    require(natural(w["size"]) == total)
    require(len(w["target"]) == n and all(type(z) is int for z in w["target"]))
    for j, target in enumerate(w["target"]):
        value = mark(initial, j)+sum(k*v[j] for k, v in zip(copies, vectors))
        require(value == target and abs(target) <= total and (total+target) % 2 == 0)
    return total


def rebuild(n, initial, layers, w):
    b, s, r, _, copies = shape(n, w)
    cap = 1 << b
    tags = iter(sum(1 << j for j in t) for t in combinations(range(s), r))
    family = set(initial)
    for k, layer in zip(copies, layers):
        while k:
            tag = next(tags)
            length = min(cap, k)
            k -= length
            family.update(x | (tag << n) | (bits << (s+n))
                          for bits in range(cap-length, cap) for x in layer)
    for tag in range(1 << s):
        if tag.bit_count() > r:
            family.update(x | (tag << n) | (bits << (s+n))
                          for bits in range(cap) for x in range(1 << n))
    require(len(family) == w["size"])
    require({x for x in family if x < 1 << n} == set(initial))
    require(all(mark(family, j) == z for j, z in enumerate(w["target"])))
    # Adjoin the empty set temporarily. Removing it preserves union closure.
    generators = old["rebuild"](family | {0})
    return generators


def check(data, proof, w, expand=False):
    n = data["n"]
    use = "block_check" if "blocks" in proof else "global_check"
    require(old[use](data, proof)[0] == "non-FC")
    initial = core(data, w["omit_empty"])
    require(all(x.bit_count() != 1 for x in initial))
    vectors, sizes = [], []
    for i in range(1, n+1):
        fraction, rates = old["local_count"](n, i, proof)
        removed = (1 << (n-1))*fraction
        v = [removed*rates.get(j, 0) for j in range(1, n+1)]
        require(removed.denominator == 1 and all(x.denominator == 1 for x in v))
        vectors.append([int(x) for x in v])
        sizes.append((1 << n)-int(removed))
    for i in range(n+1):
        vectors.append([1-2*int(i == j) for j in range(n)])
        sizes.append((1 << n)-1)
    total = check_sum(n, initial, vectors, sizes, w)
    result = [n, len(initial), w["extra"], total]
    if expand:
        layers = all_layers(n, tests(n, proof))
        check_layers(n, initial, layers)
        require(sizes == list(map(len, layers)))
        require(vectors == [[mark(t, i) for i in range(n)] for t in layers])
        result.append(rebuild(n, initial, layers, w))
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("input", "proof", "report"):
        p.add_argument(name, type=Path)
    p.add_argument("--expand", action="store_true", help="build all rows on small examples")
    a = p.parse_args()
    print(*check(*(json.loads(path.read_text()) for path in (a.input, a.proof, a.report)),
                 expand=a.expand))
