"""Finite sizes using the first eight sections and the six-point bound."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from envelope import verify, exact


def old_tail(n):
    # Including the empty row. Units throughout are one eighth.
    return 8*n-5 + sum((8*s-37)*((1 << (n-s))//3) for s in range(n-5, n-1))


def six_tail(n):
    # Case split at 14 and 15 rows in the last six columns.
    assert n >= 14
    return max(602+112*(n-14), 597+120*(n-14))


def forward(dims):
    options = verify.options()
    values = []
    for _, bounds, first in verify.cells():
        chosen, _ = verify.choose(options, bounds, first)
        values.append(tuple(8*verify.rounded(n, bounds, chosen)-old_tail(n) for n in dims))
    assert len(values) == 25920
    return tuple(map(max, zip(*values)))


def reverse(dims):
    rows, cuts = exact.statements()
    seen = []
    for box in product(*(exact.pieces(points) for points in cuts)):
        scores = exact.optimum(box, rows)
        seen.append(tuple(8*exact.integer_bound(n, box, scores)-old_tail(n) for n in dims))
    assert len(seen) == 23328
    return tuple(map(max, zip(*seen)))


def main():
    dims = range(14, 18)
    front = forward(dims)
    assert front == reverse(dims)
    print("Forward and reverse totals agree for 25920 and 23328 boxes")
    for n, score in zip(dims, front):
        assert isinstance(score, Fraction) and score.denominator == 1
        bias = 8*n-13
        tail = six_tail(n)
        cap = score + tail
        odd = 2*((cap-bias-8)//16)+1
        even = 2*((cap-2*bias)//16)
        for m, b in ((odd, bias), (even, 2*bias)):
            assert 8*m+b <= cap < 8*(m+2)+b
        print(n, "eighths", score, "+", tail, "=", cap, "odd", odd, "even", even)
        if n == 14:
            assert (score, tail, bias, odd) == (4316, 602, 99, 601)
            possible = [m for m in range(1, 2**14 + 1, 2)
                        if 8*m+bias <= cap and (m > 4096 or 1+12*n < m)]
            assert possible == list(range(171, 602, 2))
            print("14 columns remaining odd sizes", len(possible), min(possible), max(possible))


if __name__ == '__main__':
    main()
