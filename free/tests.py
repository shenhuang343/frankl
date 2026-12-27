"""Checks of individual steps, including deliberate certificate mutations."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys
import json

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
import stars
import system


def synthetic(n, d, width):
    # Internal members are the empty set, the upper ranks on a width-set,
    # and the full n-set. The hitting number is exactly d.
    start = width-d+1
    assert start >= 6
    rows = {s for s in range(1 << width) if s.bit_count() >= start}
    rows.update([0, (1 << n)-1])
    tested = 0
    for lo in range(width+1):
        for ext in range(n-width+1):
            mask = ((1 << lo)-1) | (((1 << ext)-1) << width)
            layer = {mask | x for x in rows}
            counts = [0]*(n+1)
            for x in layer:
                counts[x.bit_count()] += 1
            probs = [F(counts[i], comb(n, i)) for i in range(n+1)]
            for row in system.exterior(n, d):
                assert sum(v*probs[i] for i, v in row.items()) <= 0
            tested += 1
    return tested


def expect_rejection(call):
    try:
        call()
    except AssertionError:
        return
    raise AssertionError("mutation survived")


def star_tests():
    for args in stars.CASES:
        tree = json.loads((stars.DIRECTORY / f"star{args[0]}.json").read_text())
        bad = tree.copy()
        bad[0] = (1 << args[0])-1
        expect_rejection(lambda: stars.exclusions(*args, bad))
        expect_rejection(lambda: stars.exclusions(*args, [[]]))


def rank_tests():
    for n, d, p, q, rich, top, end in check.CASES:
        goal = system.target(n, p, q, True)
        rows = list(system.interior(n, d, rich))
        pay = check.load(n, "in")
        expect_rejection(lambda: check.lower(goal, rows, pay+[pay[0]]))
        expect_rejection(lambda: check.lower(goal, rows, [[0, -1]]))
        expect_rejection(lambda: check.lower(goal, rows, [[len(rows), 1]]))
        # No multipliers must give an insufficient bound at the endpoint.
        _, _, bad = check.lower(goal, rows, [])
        assert -(-bad//check.SCALE)-p+p*end <= q*n*((end-1)//2)


if __name__ == "__main__":
    cases = sum(synthetic(n, d, width)
                for n, d, *_ in check.CASES if n in (11, 13, 16)
                for width in range(d+5, n+1))
    print("Stable synthetic layers", cases)
    star_tests()
    rank_tests()
    print("Four star mutations and twenty rank controls passed")
