"""Seven distinct quadruples on six points force an abundant element.

The five-point common-element test is an input. Compare the two six-point
charge searches, enumerating the labelled lists independently in each.
"""
from itertools import combinations
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rows"))
import six
import six_audit


def main():
    witnesses = json.loads((HERE / "weights" / "quad.json").read_text())
    assert len(witnesses) == 22
    counts = []
    groups = []
    for rows, w in witnesses:
        assert len(rows) == len(set(rows)) == 7
        assert all(type(x) is int and 0 <= x < 64 and x.bit_count() == 4 for x in rows)
        assert len(w) == 6 and sum(w) > 0 and all(type(t) is int and t >= 0 for t in w)
        counts.append(six.verify_price(rows, w))
        groups.append(six_audit.groups(rows, w))
    print("Representatives, union and intersection nodes", len(witnesses),
          sum(counts), sum(groups))
    four = [x for x in range(64) if x.bit_count() == 4]
    all_patterns = list(combinations(four, 7))
    surviving = [p for p in all_patterns if six.local(p, 6)]
    needed = {six.representative(p, 6) for p in surviving}
    assert needed == {tuple(rows) for rows, w in witnesses}
    assert len(needed) == len(witnesses)
    print("All labelled lists, lists after common-point test", len(all_patterns), len(surviving))

    # In the complement graph a five-set has empty intersection of
    # quadruples exactly when the omitted vertex has all five neighbours.
    edges = [a | b for a, b in combinations(six_audit.POINTS, 2)]
    left = six_audit.missing_tests(witnesses)
    checked = 0
    for graph in combinations(edges, 7):
        if any(sum(bool(i & edge) for edge in graph) == 5 for i in six_audit.POINTS):
            continue
        assert not left(graph)
        checked += 1
    assert checked == len(surviving)
    assert len(needed - {tuple(rows) for rows, w in witnesses[:-1]}) == 1
    print("Complementary graphs covered", checked)
    print("All quadruple checks passed")


if __name__ == "__main__":
    main()
