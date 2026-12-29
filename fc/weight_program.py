"""Generate the bounded-weight LP and replay exact certificates for triples.

Run without arguments for checks or with --lp k B for an LP on standard output.
Only the Python standard library is required. The LP is intended for small inputs.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import lcm
import argparse


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def denominator(k):
    return lcm(*(2**i-1 for i in range(1, k)))


def row(weights, q):
    """Integer costs for the active positions, or None for an infeasible row."""
    tags = []
    for i, w in enumerate(weights):
        rest = sorted(weights[:i] + weights[i+1:])
        total = 0
        best = q*w
        for size, u in enumerate(rest, 1):
            total += u
            best = min(best, (q//(2**size-1))*total)
        if best >= q*w:
            return None
        tags.append((w, best))
    return tuple(tags)


def patterns(k, bound):
    q = denominator(k)
    for active in range(2, k+1):
        for weights in combinations_with_replacement(range(1, bound+1), active):
            tags = row(weights, q)
            if tags is not None:
                yield weights, tags


def network(k, bound):
    """Create homogeneous equalities plus one normalization, all variables nonnegative."""
    q = denominator(k)
    costs = {w: set() for w in range(1, bound+1)}
    equalities = {}
    edge_vars = []
    for i, (_, tags) in enumerate(patterns(k, bound)):
        var = f"e{i}"
        edge_vars.append(var)
        for (w, c), n in Counter(tags).items():
            costs[w].add(c)
            equalities.setdefault(f"tag{w}_{c}", {})[var] = -n
    equalities["total"] = {f"p{w}": 1 for w in costs}
    for w, fees in costs.items():
        states = set([0])
        for s in range(q*w):
            if s not in states:
                continue
            flow = equalities.setdefault(f"flow{w}_{s}", {})
            if s == 0:
                flow[f"p{w}"] = 1
            flow[f"stop{w}_{s}"] = -1
            for c in sorted(fees):
                t = s+c
                if t >= q*w:
                    break
                states.add(t)
                var = f"x{w}_{s}_{c}"
                flow[var] = -1
                equalities.setdefault(f"flow{w}_{t}", {})[var] = 1
                equalities[f"tag{w}_{c}"][var] = 1
    return edge_vars, equalities


def write_lp(k, bound):
    def emit(prefix, items, rhs):
        line = prefix
        for var, coef in items:
            token = (" + " if coef > 0 else " - ") + str(abs(coef)) + " " + var
            if len(line)+len(token) > 150:
                print(line)
                line = " "
            line += token
        print(line+rhs)
    edge_vars, rows = network(k, bound)
    print("Maximize")
    emit(" obj:", [(var, k) for var in edge_vars] or [("p1", 0)], "")
    print("Subject To")
    for label, coefs in rows.items():
        emit(" "+label+":", coefs.items(), " = "+str(int(label == "total")))
    print("End")


def tokens(level, w, c):
    """Every incidence on a triple has c>w. Invalid small tags are unused."""
    if c <= w:
        return 0
    if level == 1:
        return 1
    if level == 2:
        return 2 if c >= 2*w-1 else 1
    if level == 3:
        return 3 if c >= 2*w-1 else 1+int(5*c >= 7*w+11)
    return 1+int(3*c >= 4*w)+int(3*c >= 5*w)+int(c >= 2*w)


PATHS = [
    [1, 1, 1],
    [2, 2, 3, 2, 2],
    [4, 4, 7, 5, 7, 4, 4],
    [12, 12, 23, 17, 27, 17, 23, 12, 12]
]


def certificate(level, bound):
    price = lambda w, c: tokens(level, w, c)
    q = denominator(3)
    edges = list(patterns(3, bound))
    bill = 2*level+1
    for weights, tags in edges:
        check(len(weights) == 3 and all(w < c < q*w for w, c in tags), weights)
        check(sum(price(*z) for z in tags) >= bill, tags)
    for w in range(1, bound+1):
        # Unbounded knapsack. This checks every point configuration at once.
        best = [0]
        for s in range(1, q*w):
            best.append(max(best[s-c]+price(w, c) for c in range(1, s+1)))
        check(max(best) <= level, ("point", w, max(best)))
    costs = [[] for _ in PATHS[level-1]]
    point_weights = PATHS[level-1]
    for i in range(level):
        w = point_weights[2*i:2*i+3]
        tags = row(w, q)
        check(tags is not None and sum(price(*z) for z in tags) == bill, w)
        for j, (x, c) in enumerate(tags):
            costs[2*i+j].append(c)
    for w, tags in zip(point_weights, costs):
        check(0 < sum(tags) < q*w, ("capacity", w, tags))
        check(sum(price(w, c) for c in tags) == level, ("payment", w, tags))
    # Reconstruct a feasible LP flow at the upper end of this range.
    xs, rows = network(3, bound)
    ids = {w: x for (w, _), x in zip(edges, xs)}
    point = Counter()
    for i in range(level):
        point[ids[tuple(sorted(point_weights[2*i:2*i+3]))]] += 1
    for w, charges in zip(point_weights, costs):
        point[f"p{w}"] += 1
        s = 0
        for c in charges:
            point[f"x{w}_{s}_{c}"] += 1
            s += c
        point[f"stop{w}_{s}"] += 1
    for name, coefs in rows.items():
        expected = len(point_weights) if name == "total" else 0
        check(sum(point[v]*c for v, c in coefs.items()) == expected, name)
    check(sum(point[x] for x in xs) == level, "objective")
    print("B", max(point_weights), "through", bound, "value", Fraction(3*level, bill),
          "edge patterns", len(edges), "equalities", len(rows))


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--lp", nargs=2, type=int, metavar=("K", "B"))
    config = arg.parse_args()
    if config.lp:
        k, bound = config.lp
        if k < 3 or bound < 1:
            arg.error("use K >= 3 and B >= 1")
        write_lp(k, bound)
    else:
        for level, bound in enumerate((2, 6, 26, 27), 1):
            certificate(level, bound)
