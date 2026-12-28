"""Check local certificates directly. Enumerate only the supplied disjoint blocks."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


def require(b):
    if not b:
        raise ValueError("invalid block certificate")


def integer(x, floor=0):
    require(type(x) is int and x >= floor)
    return x


def array(x):
    require(type(x) is list)
    return x


def labels(row, support):
    a = frozenset(integer(j, 1) for j in array(row))
    require(len(a) == len(row) and a <= support)
    return a


def cube(block):
    return [frozenset(x) for k in range(len(block)+1) for x in combinations(block, k)]


def rate(block, link, weights, positive):
    order = block["labels"]
    size = len(order)

    def decode(mask):
        require(integer(mask) < 1 << size)
        return frozenset(j for i, j in enumerate(order) if mask & (1 << i))

    roots = [decode(t) for t in array(block["minima"])]
    require(roots and len(set(roots)) == len(roots))
    require(all(not a < b for a in roots for b in roots))
    points = cube(order)
    event = [x for x in points if all(x & g for g in link)]
    require(all(x in event for x in roots))
    cuts = [x for x in event if any(a <= x for a in roots)]
    value = sum(weights[j-1] * (1 if j in x else -1) for x in cuts for j in order)
    count = len(cuts)
    require(value >= 0 and count > 0)
    if positive:
        net = dict.fromkeys(points, 0)
        used = set()
        for edge in array(block["flow"]):
            code, index, amount = array(edge)
            x = decode(code)
            require(integer(index, 1) <= size)
            j = order[index-1]
            require(j not in x and (x, j) not in used)
            used.add((x, j))
            require(integer(amount, 1) <= count*weights[j-1])
            net[x] -= amount
            net[x | {j}] += amount
        require(all(net[x] >= value for x in event))
    return Fraction(value, count)


def check(data, cert):
    n = integer(data["n"], 1)
    support = frozenset(range(1, n+1))
    family = [labels(row, support) for row in array(data["rows"])]
    kind = cert["kind"]
    require(kind in ("FC", "non-FC"))
    positive = kind == "FC"
    w = [integer(x, 0 if positive else 1) for x in array(cert["weights"])]
    parts = array(cert["blocks"])
    require(len(w) == len(parts) == n and sum(w) > 0)
    count = width = 0
    for i, part in enumerate(parts, 1):
        link = {a-{i} for a in family if i in a}
        if not w[i-1] or frozenset() in link:
            require(positive and part is None)
            continue
        link = {g for g in link if not any(h < g for h in link)}
        seen = {i}
        total = Fraction(0)
        for block in array(part):
            b = labels(block["labels"], support)
            require(b and not b & seen)
            inside = {g for g in link if g <= b}
            require(inside and frozenset.union(*inside) == b)
            link -= inside
            seen.update(b)
            count += 1
            width = max(width, len(b))
            total += rate(block, inside, w, positive)
        require(not link)
        require((total >= w[i-1]) == positive)
    return kind, count, width


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(*check(json.loads(args.input.read_text()), json.loads(args.certificate.read_text())))
