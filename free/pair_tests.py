"""Construct stable external fibres and evaluate each pair inequality directly."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Enable assertions.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
import pairs as p
from balance_tests import holds, least
from tests import expect_rejection


def actual(n, d, group, branch):
    stats = Counter()
    prob = defaultdict(Q)

    def measure(H, t, w, parent=0):
        s = max(H).bit_count()
        counts = Counter(x.bit_count() for x in H)
        for i, v in counts.items():
            key = (parent, t+1, s, i) if parent else p.state(n, d, s, t, i)
            prob[key] += w*v/comb(s, i)
        nested = Counter((a.bit_count(), b.bit_count()) for a in H for b in H
                         if a != b and b != max(H) and a & b == a)
        for (a, b), v in nested.items():
            key = ('edge', parent, t+1, s, a, b) if parent else ('row', s, t, a, b)
            prob[key] += w*v/(comb(s, b)*comb(b, a))

    here = {frozenset(group): Q(1)}
    for t in range(d, 0, -1):
        there = defaultdict(Q)
        for H, w in here.items():
            ground = max(H)
            assert all(x & ground == x for x in H)
            s = ground.bit_count()
            measure(H, t, w)
            if t <= 1:
                continue
            for v in range(n):
                if not (ground >> v & 1):
                    continue
                child = frozenset(x for x in H if not (x >> v & 1))
                if not child:
                    stats["stop"] += 1
                    continue
                h = max(child).bit_count()
                assert h >= p.floor(n, d)[t-1]
                stats["shrink" if h < s-1 else "full"] += 1
                measure(child, t-1, w/s, s)
                there[child] += w/s
        here = there
    assert prob[()] == 1 and all(0 <= z <= 1 for z in prob.values())
    holds(p.external(n, d, branch), prob)
    return stats


def examples():
    stats = Counter()
    visited = set()
    for n, d, width in [(8, 3, 8), (9, 3, 8), (10, 4, 9), (12, 2, 10), (12, 2, 12)]:
        P = {0, (1 << n)-1} | {x for x in range(1 << width) if x.bit_count() > width-d}
        assert least(P, (1 << n)-1).bit_count() == d
        for starts in [[0], [1], [3], [7], [1 << (n-1)], [3, 12], [3, 4, 9],
                       *[[1 << i for i in range(j)] for j in range(2, 9)]]:
            H = set()
            for v in starts:
                H |= {x | v for x in H | P}
            if n == 12 and len(H) > 374:
                continue
            assert all(x | y in H for x in H for y in H | P)
            branch = None
            if n == 12:
                k = sum(x.bit_count() == 1 for x in H)
                branch = () if 0 in H else next((l, h) for l, h in p.SINGLES if l <= k <= h)
                visited.add(branch)
            stats.update(actual(n, d, H, branch))
            stats["groups"] += 1
            stats["omitting"] += int(not P <= H)
    assert visited == {(), *p.SINGLES}
    print("Groups, missing internal rows, full steps, shrinks, stops, branches",
          stats["groups"], stats["omitting"], stats["full"], stats["shrink"], stats["stop"],
          len(visited))
    assert min(stats[k] for k in ("omitting", "full", "shrink", "stop")) > 0


def controls():
    controls = 0
    for n, d, a, b, end in p.CASES:
        for name, branch in [("pair-in", None), *p.branches(n)]:
            inside = name == "pair-in"
            rows = list(p.internal(n, d) if inside else p.external(n, d, branch))
            score = p.goal(n, d, a, b, inside)
            weights = p.load(n, name)
            for bad in (weights + weights[:1], [[0, -1]], [[len(rows), 1]], [[0, 1.0]]):
                expect_rejection(lambda: p.lower(score, rows, bad))
                controls += 1
            _, _, bad = p.lower(score, rows, [])
            if inside:
                assert -(-bad//p.SCALE)-a+a*(end-1) <= n*b*(end//2-1)
            else:
                assert bad < 0
            controls += 1
    print("Malformed and empty certificate controls", controls)


if __name__ == "__main__":
    examples()
    controls()
    print("Pair controls passed")
