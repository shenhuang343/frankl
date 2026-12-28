"""Internal member counts from residue restrictions. No optimization package."""
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import balance
from check import load, lower, SCALE
from system import key, line, interior, target

CASES = ((12, 6, 209), (13, 6, 146), (13, 7, 540), (14, 7, 399))
LIMIT = (0, 3, 6, 8, 9, 10, 12, 13)


def available(s):
    return balance.free(13, min(13, s))


def cuts(n, d, available=available, limits=LIMIT):
    def visit(path, t):
        s = path[-1]
        for a in [0, *range(3, s)]:
            r, u = s-a, t-a+available(a)

            def count(i, coef):
                return comb(r, i)*coef, key(path, a, a+i)

            if a and r >= 3:
                # Count pairs of two-point extensions with a common point.
                for b in range(1, r):
                    yield line(count(2, 2*b), count(3, -3), count(0, -r*comb(b+1, 2)))
            for k in range(r-u+2, r+1):
                j = u-r+k
                for p, blocked in ((2, (1,)), (3, (1,)), (3, (2,)), (3, (1, 2))):
                    if len(blocked) >= j or p > k:
                        continue
                    need = (1 << (j-len(blocked)))-1
                    keep = [i for i in range(1 if a else 3, k+1) if i % p not in blocked]
                    yield line(count(0, need*comb(r, k)),
                               *[count(i, -comb(r-i, k-i)) for i in keep])
        if t >= 2:
            for h in range(limits[t-1], s):
                yield from visit(path+(h,), t-1)

    yield from visit((n,), d)


def inequalities(n, d):
    simple = (n, d) == (13, 7)
    yield from interior(n, d, not simple, available=available, limits=LIMIT)
    if not simple:
        # The shared routine uses only the minimum support sizes below d.
        assert balance.floor(n, d)[:d] == LIMIT[:d]
        yield from balance.caps(n, d)
        yield from cuts(n, d)


def main():
    for t in range(8):
        assert LIMIT[t] == min(s for s in range(15) if s-available(s) >= t)
    print("support transversal constraints multipliers scaled-nonempty including-empty")
    for n, d, number in CASES:
        goal = target(n, -1, 0, True)
        rows = list(inequalities(n, d))
        w = load(n, f"mod{d}")
        size, cost, bound = lower(goal, rows, w)
        assert 1-(-bound//SCALE) == number
        assert lower(goal, rows, [])[2] <= (number-2)*SCALE
        if (n, d) != (13, 7):
            # Deleting the residue inequalities cannot improve this certificate.
            old = size-len(list(cuts(n, d)))
            old_price = [(i, v) for i, v in w if i < old]
            assert lower(goal, rows[:old], old_price)[2] <= (number-2)*SCALE
        print(n, d, size, cost, bound, number)
    print("Internal row certificates passed")


if __name__ == "__main__":
    main()
