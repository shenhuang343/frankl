"""Verify two local weight tests for three triples with a common point."""
from itertools import combinations
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("Assertions must be enabled")

DIRECTORY = Path(__file__).resolve().parent / "weights"
SCALE = 10**6
CASES = ((6, (7, 11, 49), (65, 55, 40, 40, 24, 24)),
         (7, (7, 25, 97), (2, 1, 1, 1, 1, 1, 1)))


def exclusions(n, required, weights, tree):
    assert n == len(weights) and min(weights) > 0
    top = (1 << n) - 1
    masks = range(top+1)
    values = [SCALE*sum(w if s >> i & 1 else -w for i, w in enumerate(weights))
              for s in masks]
    # A tuple (i, j, k) denotes x_i + x_j - x_k <= 1.
    # When j is None the row is x_i - x_k <= 0.
    clauses = [(i, j, i | j) for i, j in combinations(masks, 2) if i | j != j]
    clauses += [(i, None, i | s) for i in masks for s in required if i | s != i]
    stats = [0, 0, 0]

    def visit(yes, no, node):
        assert type(node) is list
        stats[0] += 1
        while True:
            count = len(yes)+len(no)
            for r in (*required, *tuple(yes)):
                yes.update(x | r for x in tuple(yes))
                no.update(x for x in masks if x | r in no)
            if not yes.isdisjoint(no):
                assert node == []
                return
            if count == len(yes)+len(no):
                break
        if len(node) == 3:
            bit, left, right = node
            assert type(bit) is int and bit in masks and bit not in yes and bit not in no
            visit(yes.copy(), no | {bit}, left)
            visit(yes | {bit}, no.copy(), right)
            return
        assert len(node) == 1
        stats[1] += 1
        cost, const = values.copy(), 0
        for index, w in node[0]:
            assert type(index) is int and 0 <= index < len(clauses)
            assert type(w) is int and w > 0
            i, j, k = clauses[index]
            cost[i] += w
            cost[k] -= w
            if j is not None:
                cost[j] += w
                const -= w
            stats[2] += 1
        lower = const + sum(c if s in yes else 0 if s in no else min(0, c)
                            for s, c in enumerate(cost))
        assert lower > -SCALE  # The unscaled objective is integral.

    visit({top}, set(), tree)
    return stats


def check():
    for args in CASES:
        n = args[0]
        tree = json.loads((DIRECTORY / f"star{n}.json").read_text())
        print(f"Star on {n}, nodes, bounded leaves, multipliers", *exclusions(*args, tree))


if __name__ == "__main__":
    check()
