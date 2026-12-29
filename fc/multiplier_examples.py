"""Explicit marked extensions for ties, one nonzero pair sum and four pairs.

All rows are expanded as integer bit masks. The verifier checks every union.
AI research draft without independent human peer review.
"""

import argparse
from itertools import combinations, product
import json
from math import comb


def check(n, base, rows, target):
    assert rows and {x for x in rows if x < (1 << n)} == set(base)
    assert all(x | y in rows for x in rows for y in rows)
    cols = max(x.bit_length() for x in rows)
    counts = [sum((x >> i) & 1 for x in rows) for i in range(cols)]
    assert [2*c - len(rows) for c in counts[:n]] == target
    print(f"target {target}, {len(rows)} rows on {cols} columns, counts {counts}")
    return {"marks": n, "internal": sorted(base), "rows": sorted(rows), "target": target}


def small():
    # Bit 0 is free. Bits 1,2 form a pair. Bit 3 is uncovered.
    base = {0, 1, 6, 7}
    ties = base | {x | 8 | 16 for x in base}
    shifted = ties | {x | 8 | 16 | 32 for x in base | {2, 3}}
    return [check(4, base, ties, [0, 0, 0, 0]),
            check(4, base, shifted, [0, 2, -2, 6])]


def states(sizes, reverse=False):
    alphabet = {2: (0, 3), 3: (0, 2 if reverse else 1, 3)}
    return {sum(x << (2*j+2) for j, x in enumerate(choice))
            for choice in product(*(alphabet[s] for s in sizes))}


def layers(p, j):
    # Realize 2^(p-1-j) 3^j in the first coordinate with at most three tests.
    assert p >= 2 and 0 <= j <= p-2
    tail = [3]*j + [2]*(p-2-j)
    a, b = [2] + tail, [3] + tail
    lo, hi = states(a), states(b)
    main = {y | x for y in (0, 1, 2, 3) for x in (hi if y & 1 else lo)}
    mirror = [{y | x for y in (0, 3) for x in states(shape, reverse=True)}
              for shape in (b, a)]
    return [main] + mirror[:2 if j else 1]


def expand(n, base, tests):
    # Use an antichain of labels and fill all strict supersets with full cubes.
    count = len(tests)
    k = 1
    while comb(k, (k+1)//2) < count:
        k += 1
    weight = (k+1)//2
    tags = [sum(1 << i for i in part) for part in combinations(range(k), weight)][:count]
    rows = set(base)
    for tag, block in zip(tags, tests, strict=True):
        rows.update(tag << n | x for x in block)
    for mask in range(1 << k):
        if any(mask != tag and mask & tag == tag for tag in tags):
            rows.update(mask << n | x for x in range(1 << n))
    return rows


def four_pairs(coefficients):
    p = 4
    base = {sum(x << (2*j) for j,x in enumerate(t))
            for t in product((0,3), repeat=p)}
    tests = [test for j in coefficients for test in layers(p,j)]
    amount = sum(2**(p-1-j) * 3**j for j in coefficients)
    return check(2*p, base, expand(2*p, base, tests), [amount]+[0]*(2*p-1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", help="write all expanded families as JSON")
    args = parser.parse_args()
    cases = small() + [four_pairs(c) for c in ([0], [1], [2], [0, 2])]
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as out:
            json.dump(cases, out, separators=(",", ":"))
            out.write("\n")
