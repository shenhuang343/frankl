"""Lower bounds on the size of an internal restriction.

The restriction includes the empty set. The rank target below weights
each nonempty row by one. Each multiplier list is checked both by
probabilities and by actual nested counts.
"""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import check
import recount
import system

CASES = ((11, 6, 292), (12, 6, 186), (13, 6, 126), (14, 7, 364))


def bound(n, d, weights):
    return check.lower(system.target(n, -1, 0, True), system.interior(n, d), weights)


def main():
    assert check.SCALE == recount.UNIT == 10**10
    print("support hitting constraints weights scaled-nonempty rows-including-empty")
    for n, d, size in CASES:
        w = check.load(n, "trace")
        count, entries, num = bound(n, d, w)
        value = recount.recount(n, d, -1, 0, True, "trace")
        assert value * check.SCALE == num
        assert 1 - (-num // check.SCALE) == size
        assert bound(n, d, [])[2] <= (size - 2) * check.SCALE
        print(n, d, count, entries, num, size)
    print("Both calculations agree")


if __name__ == "__main__":
    main()
