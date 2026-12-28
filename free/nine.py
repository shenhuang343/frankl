"""Two internal counts when nine free columns cannot be selected."""
from functools import partial
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import SCALE, load, lower
from balance import goal, free
from pairs import internal
from recount import recount, UNIT
from rebalance import available
from recount_pairs import interior


def verify():
    assert SCALE == UNIT == 10**10
    for n, d, expected in [(14, 6, 119), (15, 7, 283)]:
        assert n-d+1 == 9
        assert all(free(n, k) == available(n, k) for k in range(n+1))
        target = goal(n, d, -1, 0, True)
        rows, terms, score = lower(target, internal(n, d), load(n, "nine"))
        value = recount(n, d, -1, 0, True, "nine", profile=partial(available, n),
                        supplement=partial(interior, n, d))
        assert score == value*SCALE and -(-value//1) == expected
        print(n, d, "rows", rows, "multipliers", terms, "numerator", score,
              "nonempty", expected)
    print("Integer and rational checks agree")


if __name__ == "__main__":
    verify()
