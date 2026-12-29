"""Enumerate densest non-FC systems on at most six points with integer certificates.

Use --all-cuts to keep candidates even when a second one-point deletion
was already ruled out by a previous dimension. The extra tests are slower.
"""
import argparse
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
solve = run_path(str(folder / "solve.py"))["solve"]
check = run_path(str(folder / "verify.py"))["check"]


def renamed(rows, order):
    return tuple(sorted(sum(((x >> i) & 1) << j for j, i in enumerate(order)) for x in rows))


def canonical(n, rows):
    """Sort columns by degree, minimizing the remaining tuple within ties."""
    degrees = [sum((x >> i) & 1 for x in rows) for i in range(n)]
    groups = [[i for i in range(n) if degrees[i] == d] for d in sorted(set(degrees))]
    return min(renamed(rows, sum(g, ())) for g in product(*(permutations(s) for s in groups)))


def capped_upsets(r):
    """Complement downsets of exactly floor(2^r/3) vertices, in integer order."""
    size = 1 << r
    predecessors = [[x ^ (1 << j) for j in range(r) if (x >> j) & 1] for x in range(size)]

    def append(down, start, left):
        if not left:
            yield tuple(size - 1 - x for x in down)
            return
        for x in range(start, size - left + 1):
            if all(y in down for y in predecessors[x]):
                yield from append(down + (x,), x + 1, left - 1)

    yield from append((), 0, size // 3)


def non_fc(n, rows):
    data = {"n": n, "rows": [[k+1 for k in range(n) if x & (1 << k)] for x in rows]}
    certificate = solve(data)
    return check(data, certificate)[0] == "non-FC"


def delete(rows, i):
    bit = 1 << i
    return tuple((x % bit) + (x // (2*bit))*bit for x in rows if not (x & bit))


def extend(n, floor, previous, previous_floor, full):
    r = n - 1
    size = 1 << r
    if floor - size // 3 < previous_floor and previous_floor > 1:
        raise ArithmeticError("the list for the lower face may be incomplete")
    maximum = max(map(len, previous))
    known = {renamed(row, order) for order in permutations(range(r)) for row in previous}
    seen = set()
    kept = []
    caps = list(capped_upsets(r))
    for lower in previous:
        for top in caps:
            for k in range(max(0, floor - len(lower)), len(top) + 1):
                for upper in combinations(top, k):
                    if any(x.bit_count() < 2 for x in upper):
                        continue
                    if any((x | y) not in upper for x in upper for y in lower + upper):
                        continue
                    rows = lower + tuple(sorted(x + size for x in upper))
                    for i in range(r):
                        face = delete(rows, i)
                        if len(face) > maximum:
                            break
                        if not full and len(face) >= previous_floor and face not in known:
                            break
                    else:
                        rep = canonical(n, rows)
                        if rep in seen:
                            continue
                        seen.add(rep)
                        if non_fc(n, rep):
                            kept.append(rep)
    counts = Counter(map(len, kept))
    print(n, floor, len(caps), len(seen), len(kept), sorted(counts.items()))
    best = max(counts)
    for rows in sorted(kept):
        if len(rows) == best:
            print("maximum", n, *rows)
    return kept


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-cuts", action="store_true", help="use only the size test on other faces")
    options = parser.parse_args()
    previous, base = [(0,)], 1
    print("n floor caps certified nonFC sizes")
    for n, floor in ((3, 1), (4, 1), (5, 4), (6, 14)):
        previous = extend(n, floor, previous, base, options.all_cuts)
        base = floor


if __name__ == "__main__":
    main()
