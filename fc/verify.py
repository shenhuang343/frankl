"""Check one integer certificate independently of the search algorithm."""
import argparse
import json
from pathlib import Path


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def number(x, lower, upper=None):
    require(type(x) is int and lower <= x and (upper is None or x <= upper),
            "integer out of range")
    return x


def array(a, size=None):
    require(type(a) is list and (size is None or len(a) == size), "wrong list size")
    return a


def vector(w, n, lower):
    v = [number(x, lower) for x in array(w, n)]
    require(sum(v) > 0, "zero vector")
    return v


def decode(x, ground):
    return frozenset(i for i in ground if x & (1 << (i-1)))


def check(data, proof):
    n = number(data["n"], 1)
    labels = range(1, n+1)
    ground = frozenset(labels)
    prescribed = []
    for row in array(data["rows"]):
        s = frozenset(number(j, 1, n) for j in array(row))
        require(len(s) == len(row), "duplicate element")
        prescribed.append(s)
    size = 1 << n
    cube = [decode(x, ground) for x in range(size)]

    def face(x, i):
        s = cube[number(x, 0, size-1)]
        require(i not in s, "wrong face")
        return s

    if proof["kind"] == "FC":
        w = vector(proof["weights"], n, 0)
        used = 0
        for i, flow in zip(labels, array(proof["flows"], n)):
            net = dict.fromkeys((s for s in cube if i not in s), 0)
            seen = set()
            for item in array(flow):
                x, j, amount = array(item, 3)
                s = face(x, i)
                number(j, 1, n)
                require(i != j and j not in s, "invalid upward edge")
                require((s, j) not in seen, "duplicate arc")
                seen.add((s, j))
                number(amount, 1, w[j-1])
                net[s] -= amount
                net[s | {j}] += amount
            used += len(seen)
            for s, received in net.items():
                # Equivalently, the complementary set has no prescribed
                # subrow containing i.
                if not any(i in a and a <= ground-s for a in prescribed):
                    require(received >= w[i-1], "unmet net inflow demand")
        return "FC", sum(w), used

    require(proof["kind"] == "non-FC", "unknown certificate kind")
    q = vector(proof["potential"], n, 1)
    mult = vector(proof["multiplicities"], n, 1)
    total = [0]*n
    for i, codes in zip(labels, array(proof["minima"], n)):
        roots = [face(x, i) for x in array(codes)]
        require(roots and len(set(roots)) == len(roots), "missing or duplicate root")
        require(not any(x < y for x in roots for y in roots), "nonminimal root")
        # Reconstruct the ordinary, uncomplemented union-closed family.
        # All rows omitting i are included. Within the other face, the
        # definition is increasing since enlarging x only shrinks ground-x.
        rows = [x for x in cube if i not in x or not any(r <= ground-x for r in roots)]
        fam = set(rows)
        require(all(a in fam for a in prescribed), "missing prescribed row")
        for x in rows:
            if i in x:
                require(all(x | {j} in fam for j in ground-x), "upper face is not increasing")
        bal = [2*sum(j in x for x in rows)-len(rows) for j in labels]
        require(all(t < 0 if j == i else t >= 0 for j, t in zip(labels, bal)),
                "wrong signs")
        require(sum(t*y for t, y in zip(bal, q)) < 0, "invalid potential")
        for j, t in enumerate(bal):
            total[j] += mult[i-1]*t
    require(max(total) < 0, "multiplicities do not give strict deficits")
    return "non-FC", sum(mult), max(total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    print(*check(json.loads(args.input.read_text()), json.loads(args.certificate.read_text())))
