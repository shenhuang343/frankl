"""Three marks. Enumerate local trace ideals and test the second move.

No row-count exclusion or global minimality assumption is used.
"""
from collections import Counter
from itertools import combinations

A, B, C = 1, 2, 4
marks = (A, B, C)
pairs = (A | B, A | C, B | C)
cube = frozenset(range(8))


def subsets(s):
    for k in range(len(s) + 1):
        for sub in combinations(sorted(s), k):
            yield frozenset(sub)


def join(x, y):
    return frozenset(a | b for a in x for b in y)


def extra(f, row):
    return join(f, [row]) - f


def rule(d):
    selected = {p for p in pairs if p in d and any(i & p and i not in d for i in marks)}
    singles = set(marks) & d
    if len(singles) == 2 and sum(singles) in d and selected:
        c, = set(marks) - singles
        a = next(i for i in sorted(singles) if i | c in d)
        b, = singles - {a}
        return "late", selected, (a, b, c)
    if len(selected) == 3:
        return "triangle", selected, None
    return "ordinary", selected, None


def check(add, remove):
    vals = [sum(1 - 2 * bool(x & i) for x in add)
            - sum(1 - 2 * bool(x & i) for x in remove) for i in marks]
    j = vals.count(0)
    assert all(v == 0 or v >= 2**j for v in vals)
    assert len(add) + len(remove) + 2**j <= 8
    return j


def all_masks():
    kinds = Counter()
    tails = Counter()
    for s in subsets(cube - {0, 7}):
        d = s | {0}
        mode, remove, order = rule(d)
        kinds[mode] += 1
        if mode == "late":
            a, b, c = order
            additions = [{c}] if (b | c) in d else [{c}, {c, b | c}]
            for e in additions:
                assert not (e & d)
                tails[check(d | e, set())] += 1
        else:
            tails[check(set() if mode == "triangle" else d, remove)] += 1
    print("masks", sum(kinds.values()), *sorted(kinds.items()), "tails", *sorted(tails.items()))


def all_ideals():
    systems = [t for t in subsets(cube) if 0 in t and join(t, t) == t]
    hist = Counter()
    later = Counter()
    for k in systems:
        for l in subsets(k - {0}):
            if not l or not join(k, l) <= l:
                continue
            d = k - l
            mode, remove, order = rule(d)
            hist[mode] += 1
            for p in remove:
                assert p not in join(k - {p}, k - {p})
            if mode != "late":
                continue
            a, b, c = order
            assert c not in k and {a, b, a | b, a | c, 7} <= k
            for h in systems:
                if not k <= h or c in h:
                    continue
                e = extra(h, c)
                assert e == {c} or (e == {c, b | c} and (b | c) not in d)
                assert join(h | e, h | e) == h | e
                later[len(d), len(e), check(d | e, set())] += 1
    print("systems", len(systems), "ideals", sum(hist.values()), *sorted(hist.items()))
    print("first_second_remaining", *sorted(later.items()))


def example():
    x, y = 8, 16
    k = {0, A, B, A | B, A | C, 7}
    g = k | {x | 7} | {x | y | t for t in k}
    h = g | extra(g, x)
    assert join(g, g) == g and join(h, h) == h
    bad = h | {x | C, x | B | C}
    assert (x | y | C) in join(bad, bad) - bad
    moved = extra(h, x | y | C)
    assert moved == {x | y | C, x | y | B | C}
    j = h | moved
    assert join(j, j) == j and len(j) == len(g) + 7
    assert check(j - g, set()) == 0
    print("example", len(g), len(h), len(j), "missing_if_local", *sorted(join(bad, bad) - bad))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    all_masks()
    all_ideals()
    example()
