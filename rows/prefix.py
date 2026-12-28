"""Prefix costs for projection stops with 7 to 11 coordinates left."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from dense import verify, exact


def forward():
    opts = verify.options()
    # Sources are genuine sections. Suppress every projection from
    # beyond the prefix. The first unselected minimum is >= 1/3.
    assert all(t > 0 for row in opts for *_, r, t, _ in row if r)
    for s in range(7, 12):
        k = 14-s
        best, count = 0, 0
        for _, box, first in verify.cells():
            if box[k+1][1] != Q(1, 3):
                continue
            if any(v[0] for v in box[k+2:]) or any(v[0] for j, v in first.items() if j > k):
                continue
            prices, names = verify.choose(opts, box, first)
            assert all(r <= k for j in range(1, k+1) for _, name, _, _, _, r, *_ in opts[j]
                       if name == names[j-1])
            score = 0
            for j in range(1, k+1):
                size = 2**(14-j)
                step = 16 if j == 3 else 1
                price = step*((8*size*prices[j])//step)
                if j >= 6:
                    price = min(price, (8*j-37)*int(size*box[j][1]))
                score += price
            best = max(best, score)
            count += 1
        print("Forward", s, "left,", count, "cells, maximum", best)
        yield best


def backward():
    # Compute the prices anew with all unchosen sources removed.
    # A floor whose witness interval reaches any later position
    # may use the first unchosen minimum.
    rows, cuts = exact.statements()
    for s in range(7, 12):
        k = 14-s
        slots = [j for j in range(1, 12) if j <= k or 9 <= j <= k+4]
        values = []
        for segment in product(*(exact.pieces(cuts[j]) for j in slots)):
            box = dict(zip(slots, segment))
            score = 0
            for i in range(k, 0, -1):
                l, h = box[i]
                def low(j):
                    if j > k:
                        return Q(1, 3)
                    return max(box[j][0], box[j+4][0] if 5 <= j <= 7 else 0)
                size = 1 << (14-i)
                prices = []
                if i >= 6:
                    prices.append((8*i-37)*int(h*size))
                for p, lower, upper, needs, src, demand, cap in rows[i]:
                    if lower > l or h > upper or src > k:
                        continue
                    if src and box[src+4][0] < demand:
                        continue
                    if cap < Q(1, 3) and box[i+4][1] > cap:
                        continue
                    if all(max(map(low, positions)) >= w for positions, w in needs):
                        z = int(8*p*size)
                        prices.append(z-z%16 if i == 3 else z)
                score += min(prices)
            values.append(score)
        print("Backward", s, "left,", len(values), "cells, maximum", max(values))
        yield max(values)


if __name__ == "__main__":
    bounds = [3740, 2980, 2273, 1698, 2122]
    assert list(forward()) == bounds
    assert all(0 < z <= cap for z, cap in zip(backward(), bounds, strict=True))
    print("All prefix bounds reproduced")
