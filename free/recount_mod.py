"""Rational recomputation of the four restricted-family certificates."""
from functools import partial
from math import comb as C
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from recount import UNIT, recount
from rebalance import caps_only


def free(s):
    if s < 3:
        return s
    if s < 5:
        return s-1
    if s < 7:
        return 4
    return 5 if s < 11 else 6


def supplement(n, d, add, take):
    caps_only(n, d, add, take)
    return residue_part(n, d, add, take, free)


def residue_part(n, d, add, take, free):
    def walk(path, t):
        s = path[-1]
        for a in range(s):
            if a in (1, 2):
                continue
            r = s-a
            if a and r > 2:
                for b in range(1, r):
                    v = take()/C(s, a)
                    if not v:
                        continue
                    assert all(b*m-C(b+1, 2) <= C(m, 2) for m in range(r))
                    add(2*b*v, path, a, a+2)
                    add(-3*v, path, a, a+3)
                    add(-r*C(b+1, 2)*v, path, 0, a)
            gap = s-t-free(a)
            for k in range(gap+2, r+1):
                for p in range(2, min(3, k)+1):
                    for mask in range(2, 1 << p, 2):
                        power = k-gap-mask.bit_count()
                        if power < 1:
                            continue
                        w = take()/C(s, a)
                        if not w:
                            continue
                        add(w*C(r, k)*((1 << power)-1), path, 0, a)
                        for size in range(1, k+1):
                            if size+a < 3 or mask & (1 << (size % p)):
                                continue
                            add(-w*C(r-size, k-size), path, a, a+size)
        if t >= 2:
            for h in range(s):
                if h-free(h) >= t-1:
                    walk(path+(h,), t-1)

    walk((n,), d)
    return 0


def main():
    for n, d, answer in ((12, 6, 2070766936799), (13, 6, 1440166698712),
                         (13, 7, 5380142855453), (14, 7, 3975292786096)):
        strong = (n, d) != (13, 7)
        more = partial(supplement, n, d) if strong else None
        bound = recount(n, d, -1, 0, strong, f"mod{d}", profile=free, supplement=more)
        assert bound*UNIT == answer
        print(n, d, "expected counts reproduce", answer)
    print("Internal row recounts passed")


if __name__ == "__main__":
    main()
