"""Compare exact max flows with direct increasing-family minimization."""
from itertools import product
from pathlib import Path
from runpy import run_path

Face = run_path(str(Path(__file__).resolve().with_name("solve.py")))["Face"]


def need(ok):
    if not ok:
        raise ArithmeticError("flow and enumerated test disagree")


def events(d):
    # Lower and upper slices, ordered by inclusion.
    if not d:
        return [frozenset(), frozenset([0])]
    prev = events(d-1)
    return [a.union(x+(1 << (d-1)) for x in b) for b in prev for a in prev if a <= b]


def run(d):
    n = d+1
    top = (1 << d)-1
    all_events = events(d)
    weights = list(product(range(4), repeat=n))
    cube = range(1 << d)
    negative = 0
    support = 0
    for e in all_events:
        # The complement of every excluded vertex, marked at d.
        rows = [1 << d | (top ^ x) for x in cube if x not in e]
        probe = Face(n, rows, d)
        need(set(probe.nodes) == e)
        cuts = []
        for f in all_events:
            if f <= e:
                row = [2*sum((x >> j) & 1 for x in f)-len(f) for j in range(n)]
                cuts.append((f, row))
        support += len(cuts)
        for w in weights:
            best = min((sum(v*y for v, y in zip(w, row)), -len(f)) for f, row in cuts)
            vec, info = probe.cut(w)
            if best[0] < 0:
                negative += 1
                bad = {y for y in cube if any(y & x == x for x in info)}
                need(bad <= e and -len(bad) == best[1])
                need(vec is not None and (bad, list(vec)) in cuts)
                need(sum(v*y for v, y in zip(w, vec)) == best[0])
            else:
                need(vec is None)
                net = [0]*(top+1)
                seen = set()
                for x, j, amount in info:
                    k = 1 << (j-1)
                    need(0 <= x <= top and 0 < k <= top and not x & k)
                    need(0 < amount <= w[j-1] and (x, k) not in seen)
                    seen.add((x, k))
                    net[x+k] += amount
                    net[x] -= amount
                need(all(net[y] >= w[d] for y in e))
    print(n, len(all_events), support, len(weights)*len(all_events), negative)


if __name__ == "__main__":
    print("n events nested_pairs flow_problems negative")
    for dim in range(5):
        run(dim)
