"""Combine the order summaries for the two deleted coordinates.

Run after double.cpp or paired.cpp. All inequalities are integer comparisons.
See double_small.py for the three small-tail facts used below.
"""
import hashlib
import sys
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

PREFIX = (5149, 5042, 5042, 4983, 4881, 4666, 4316, 3740, 2980, 2273, 1698, 2122)
EXPECTED = "fa3ed7166bfbdf9a71e8146fb5dff04ef747d08071527d2eca4d5e80fe15acbe"


def ceil(a, b):
    assert b > 0
    return -(-a // b)


def read(path):
    raw = Path(path).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == EXPECTED
    result = {}
    for line in raw.decode("ascii").splitlines():
        if line[0].isdigit():
            s, capacity, charge, score = map(int, line.split())
            assert 4 <= s <= 14 and 1 <= capacity <= 2**(s+1)
            assert capacity * 2**(14-s) >= (351 if name == "first" else 343)
            assert charge % 2 == ((e + int(name == "first")) * s) % 2
            assert (s > 11 and score == 0) or (s <= 11 and score >= int(global_score))
            table[s].append((capacity, charge, score))
        else:
            name, value, global_score = line.split()
            e = int(value)
            assert name in ("first", "second") and (name, e) not in result
            table = defaultdict(list)
            result[name, e] = int(global_score), table
    assert len(result) == 15
    return result


@lru_cache(None)
def terms(s, mode, n):
    """Return (lower cost, forced occurrences per good group) alternatives.

    Mode 0 has no singleton. Modes 1 and 2 have a singleton. In mode 2
    every internal row avoiding that point lifts only with both bits zero.
    """
    singleton = int(mode != 0)
    if n > 2**s - s + singleton:
        return ()
    # Apply the rank-tail estimate with j = 2.
    c = max(0, ceil(s*(s-1)*(n-1-singleton), 2**s-1-s) - s - (s-2)*singleton)
    forced = 0
    if mode == 2:
        # At most floor(n/2)-1 nonempty rows can avoid the singleton.
        # Start them all at price 1 and pay for the possible reductions.
        remaining = n//2 - 1
        lower = n - s - 1
        for j in range(3, s//2 + 1):
            cap = comb(s-1, j)
            if j == 3:
                cap = min(cap, 2*(s-1)//3)
            count = min(remaining, cap)
            lower -= count*(s+1-2*j)
            remaining -= count
        c = max(c, lower)
        if s <= 6:
            forced = max(ceil(n, 2), n - {4: 2, 5: 4, 6: 10}[s])
            if forced > 2**(s-1):
                return ()
    if mode == 0:
        if s == 6 and n >= 23:
            c = max(11, c)
        if s == 4 and n >= 11:
            forced = n - 2
    c += (n*s - c) % 2
    if mode == 0 and s == 5 and n >= 16 and c <= 13:
        # Separate actual costs at most 13 from the larger ones.
        return ((c, n-4), (14+n%2, 0))
    return ((c, forced),)


def check(r, t, s, v, cap, left, right):
    h, w, q = r+t, s-2, 107-8*s
    first = ceil(v + 8*701 - PREFIX[s], q)
    assert first >= 2
    # Rank inequality relaxed by allowing one singleton and the full budget.
    last = min(2**s, 2 + (cap+2*s-2)*(2**s-1-s)//(s*(s-1)))
    min_groups = max(ceil(351, left), ceil(353-r, right))
    d = (h-1)//2
    tight = 0
    for mode in range(3):
        if mode == 1 and min(left, right)*d + h < 353-r:
            continue
        for n in range(first, last+1):
            for c, forced in terms(s, mode, n):
                if c > cap:
                    continue
                # 8m + v <= prefix + q*n - 8*c.
                limit = (PREFIX[s] + q*n - 8*c - v)//8
                if limit < 701:
                    continue
                b = (cap-c)//2
                a = w*n + c
                fixed = cap - w*h + (a - w*(n//2) - 1)*b
                upper = (w*limit + fixed)//a
                if mode == 1:
                    upper = min(upper, d+b)
                if upper < min_groups:
                    continue
                tight += 1
                for groups in range(min_groups, min(upper, 2**(14-s))+1):
                    # At fixed group count the remaining restrictions are
                    # just bounds on the odd integer m.
                    hi = min(limit, 2*groups*left-1, 2*groups*right+2*r-5)
                    lo = max(701, ceil(groups*a-fixed, w))
                    if forced:
                        lo = max(lo, 2*(groups + (forced-1)*max(0, groups-b)) + 1)
                    if mode == 1:
                        hi = min(hi, 2*(min(left, right)*d+h) + 2*r-5)
                    lo += 1-lo%2
                    assert lo > hi, (r, t, s, v, cap, left, right, mode, n, c, forced, lo, hi, groups)
    return tight


def run(data):
    total = tight = pairs = 0
    print("first second global_floor profile_pairs final_branches")
    for r in range(5, 11):
        last = {5: 11, 6: 10, 7: 10, 8: 8, 9: 7, 10: 6}[r]
        for t in range(3 if r <= 7 else ceil(r, 2), last+1):
            a, p = data["first", r]
            b, q = data["second", t]
            score = 8*701 + a + b
            assert score > PREFIX[0]
            for s in range(1, 4):
                assert score > PREFIX[s] + (107-8*s)*(2**s-s+1)
            count = close = 0
            for s in range(4, 15):
                for (left, x, u), (right, y, v) in product(p[s], q[s]):
                    if x+y > 0 or right * 2**(14-s) < 353-r:
                        continue
                    assert s <= 11
                    count += 1
                    close += check(r, t, s, u+v, -x-y, left, right)
            print(r, t, score, count, close)
            total += count
            tight += close
            pairs += 1
    assert pairs == 35 and total > 0
    print("Excluded all", pairs, "loss pairs,", total, "profile pairs,", tight, "final branches")


if __name__ == "__main__":
    run(read(sys.argv[1]))
