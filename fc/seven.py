"""Exhaust small four-uniform systems under relabelling, using integer certificates."""
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
sv = run_path(str(base / "solve.py"))
verify = run_path(str(base / "verify.py"))["check"]


def need(test):
    if not test:
        raise ArithmeticError("small-system comparison failed")


def representations(n, last):
    # Represent an edge by its point mask. A family uses bit x for edge x.
    edges = [x for x in range(1 << n) if x.bit_count() == 4]
    action = []
    for p in permutations(range(n)):
        table = [0]*(1 << n)
        for x in edges:
            table[x] = 1 << sum(1 << p[j] for j in range(n) if x & (1 << j))
        action.append(table)
    prev = {0}
    for k in range(1, last+1):
        candidates = {f | (1 << x) for f in prev for x in edges if not f & (1 << x)}
        prev = set()
        covered = 0
        while candidates:
            f = candidates.pop()
            sets = [x for x in edges if f & (1 << x)]
            orbit = {sum(p[x] for x in sets) for p in action}
            candidates.difference_update(orbit)
            rep = min(orbit)
            need(rep not in prev)
            prev.add(rep)
            covered += len(orbit)
        need(covered == comb(len(edges), k))
        yield k, covered, [[x for x in edges if f & (1 << x)] for f in sorted(prev)]


def direct(n, masks):
    # Form each restricted family directly as lower cube plus upper closure.
    matrix = []
    for i in range(n):
        m = 1 << i
        rows = [x for x in range(1 << n) if not x & m or
                any(y & m and y & x == y for y in masks)]
        matrix.append(tuple(2*sum((x >> j) & 1 for x in rows)-len(rows) for j in range(n)))
    return matrix


def scores(matrix, v):
    return [sum(a*b for a, b in zip(row, v)) for row in matrix]


def classify(n, masks):
    matrix = direct(n, masks)
    w, t = sv["optimize"](n, matrix)
    need(min(w) >= 0 and sum(w) > 0)
    if t < 0:
        # A positive row combination strictly negative in every coordinate
        # independently rules out a nonzero nonnegative restricted solution.
        z = sv["multipliers"](matrix)
        need(min(z) > 0 and max(scores(zip(*matrix), z)) < 0)
        return "fails"
    need(min(scores(matrix, w)) >= 0)
    rows = [[i+1 for i in range(n) if x & (1 << i)] for x in masks]
    data = {"n": n, "rows": rows}
    kind = verify(data, sv["solve"](data))[0]
    if kind == "non-FC":
        print("exception", n, " ".join("".join(map(str, row)) for row in rows))
        return "exception"
    need(kind == "FC")
    return kind


def run():
    print("n k labelled orbits fails FC exception")
    total = 0
    for n in range(4, 8):
        last = comb(n, 4) if n < 7 else 6
        for k, covered, reps in representations(n, last):
            counts = Counter(classify(n, f) for f in reps)
            need(counts["exception"] == (3 if n == 7 and k == 6 else 0))
            total += len(reps)
            print(n, k, covered, len(reps), counts["fails"], counts["FC"], counts["exception"])
    print("total orbits", total)


if __name__ == "__main__":
    run()
