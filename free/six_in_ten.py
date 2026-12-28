"""An exact score check for six free columns among ten."""
from functools import partial
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import SCALE, load, lower
from balance import free, floor, goal
from pairs import external, internal
from recount import recount, UNIT
from recount_pairs import groups, interior
from rebalance import available


def main():
    n, d, p, q, end = 10, 5, 48082, 10000, 1094
    assert floor(n, d) == (0, 3, 6, 8, 9, 10)
    assert all(free(n, i) == available(n, i) for i in range(n+1))
    assert free(n, n-1) == n-d and SCALE == UNIT
    for ins, label in [(True, "six-in"), (False, "six-out")]:
        target = goal(n, d, p, q, ins)
        data = list(internal(n, d) if ins else external(n, d, None))
        length, paid, score = lower(target, data, load(n, label))
        if ins:
            value = recount(n, d, p, q, True, label, profile=partial(available, n),
                            supplement=partial(interior, n, d))
            bound = -(-score//SCALE)
        else:
            value = groups(n, d, p, q, label, None)
        assert score == value*SCALE and score >= 0
        assert lower(target, data, [])[-1] < 0
        print(label, length, paid, score)
    gap = min(bound-p+p*m-n*q*((m-1)//2) for m in range(1, end+1))
    print("Internal score", bound, "through", end, "gap", gap)
    assert gap == 432
    print("Integer and rational checks agree. Empty payment tables rejected.")


if __name__ == "__main__":
    main()
