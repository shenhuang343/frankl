"""Expanded checks for the ninefold bound. Only the general proof is in Lean.

The four marked columns have bits 0,1 and 2,3. Added columns have bits 4,5.
Each extension has exactly the prescribed internal rows.
AI research draft without independent human peer review.
"""

import argparse
from itertools import product
import json


T, R = 3, 12
BASE = (0, T, R, T | R)


def stable(rows):
    return all((x | T) in rows and (x | R) in rows and (x & ~R) in rows
               for x in rows) and all(x | y in rows for x in rows for y in rows)


def profile(rows):
    # Transfer of T, signed split count of T, signed split count of R.
    c = [sum(x & T == t for x in rows) for t in range(4)]
    d = sum((x & R == 4) - (x & R == 8) for x in rows)
    return c[3]-c[0], c[1]-c[2], d


def can_precede(f, g):
    return all((x | y) in g for x in f for y in g)


def inspect():
    families = []
    for code in range(1, 1 << 16):
        rows = tuple(i for i in range(16) if code & (1 << i))
        if stable(rows):
            families.append(rows)
    data = {f: profile(f) for f in families}
    assert all(d >= 0 for d, _, _ in data.values())
    regular = [f for f in families if data[f][0] == 0]
    special = [f for f in families if data[f][0] == 1]
    assert min(map(len, regular)) == 4
    print("four marks   nonempty families inspected 65535   stable with R toggles",
          len(families), "  regular", len(regular), "  one defect", len(special))

    # An exceptional top could receive no contribution with the opposite R sign.
    for g in special:
        assert data[g][2] and all(data[f][2] * data[g][2] >= 0
                                  for f in regular if can_precede(f, g))
    # For a regular top both orientations of both splits must occur somewhere.
    split = lambda f, mask: {x & mask for x in f}
    candidates = []
    for g in regular:
        prior = [f for f in regular + special if can_precede(f, g)]
        if {1, 2} <= set().union(*(split(f, T) for f in prior)) and \
           {4, 8} <= set().union(*(split(f, R) for f in prior)):
            candidates.append(g)
    assert candidates == [tuple(range(16))]
    print("possible regular tops carrying both split directions", len(candidates))

    # The base costs 4, the top 16. List all remaining choices through size 16.
    # Ignore compatibility first, hence a superset of the feasible possibilities.
    winners = []
    trials = 0
    for g in special:
        for k in range((16 - len(g))//4 + 1):
            for extra in product(regular, repeat=k):
                size = len(g) + sum(map(len, extra))
                if size > 16:
                    continue
                trials += 1
                if sum(data[f][1] for f in extra) + data[g][1] != 1:
                    continue
                if sum(data[f][2] for f in extra) + data[g][2] != 0:
                    continue
                assert size == 16 and k == 1
                h, = extra
                assert not can_precede(g,h) and not can_precede(h,g)
                winners.append((g,h))
    assert len(winners) == 2
    print("ordered lists within the budget", trials, "  possible equality patterns", len(winners))
    for g,h in winners:
        print("special", list(g), "  regular", list(h))
    return winners


def blocks(s, p):
    pairs = [3 << (6 + 2*j) for j in range(p-2)]
    singles = [1 << (6 + 2*(p-2) + j) for j in range(s)]
    return pairs + singles


def verify(s, p, g, h):
    bs = blocks(s, p)
    choices = [sum(v) for v in product(*[(0,b) for b in bs])]
    core = set(BASE) | {16 | x for x in g} | {32 | x for x in h} | set(range(48,64))
    rows = {x | y for x in core for y in choices}
    base = {x | y for x in BASE for y in choices}
    assert len(rows) == 9 * len(base) == 9 * 2**(s+p)
    assert {x for x in rows if not x & 48} == base
    assert all(x | y in rows for x in rows for y in rows)
    marks = [0,1,2,3] + list(range(6,6 + s + 2*(p-2)))
    counts = [sum((x >> i) & 1 for x in rows) for i in marks + [4,5]]
    assert [2*u - len(rows) for u in counts[:-2]] == [2**(s+p-1)] + [0]*(len(marks)-1)
    return {"marks": marks, "new": [4,5], "counts": counts,
            "base": sorted(base), "rows": sorted(rows)}



def one_new(p):
    # A nonempty projection is encoded by the allowed split orientations.
    # For each auxiliary pair its two bits indicate the extra states 10 and 01.
    r = p-1
    n = 1 << (2*r)
    sizes = [0]*(n+1)
    balance = []
    subs = []
    for m in range(n):
        factors = [(m >> (2*i)) & 3 for i in range(r)]
        k = 1
        for x in factors:
            k *= 2 + (x & 1) + (x >> 1)
        sizes[m] = k
        balance.append(tuple((k//3 if x == 1 else -k//3 if x == 2 else 0)
                             for x in factors))
        subs.append([z for z in range(n) if not z & ~m])
    # Index n denotes the empty projection.
    balance.append((0,)*r)
    values = set()
    possible = valid = 0
    for d in range(n):
        for l in subs[d]+[n]:
            mids = [m for m in subs[d] if l == n or not l & ~m] + [n]
            possible += len(mids)**2
            delta = sizes[d] - sizes[l]
            if not delta:
                continue
            for c, e in product(mids, repeat=2):
                if sizes[c] - sizes[e] != delta:
                    continue
                if any(sum(diffs) for diffs in zip(*(balance[x] for x in (d,l,c,e)))):
                    continue
                values.add(2*delta)
                valid += 1
    formula = {2**p * (2**a - b) for a in range(p)
               for b in [0]+[2**j for j in range(a)]}
    assert values == formula
    if p == 2:
        assert possible == 124
    print(f"one new column p={p}   choices {possible}   feasible {valid}   biases {sorted(values)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json-out", help="write every expanded example to this JSON file")
    args = parser.parse_args()
    winners = inspect()
    for p in range(1,6):
        one_new(p)
    docs = []
    for s, p in [(0,p) for p in range(2,7)] + [(1,2),(1,4),(2,3),(3,3),(4,2)]:
        for g,h in winners:
            docs.append(verify(s,p,g,h))
        w = docs[-1]
        print(f"s={s} p={p}   both orientations   {len(w['rows'])} rows   counts {w['counts']}")
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as dest:
            json.dump(docs, dest, separators=(",",":"))
            dest.write("\n")
