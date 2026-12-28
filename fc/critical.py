"""Construct incidence graphs, verify the local counts, and test a minimal example."""
from collections import defaultdict
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent


def require(check):
    if not check:
        raise ArithmeticError("incidence check failed")


def parameters(k, step=0):
    """Return the low/high counts L,H and the two average parameters c,e."""
    require(k >= 4 and step in (0, 1))
    r = k-1
    a, h = divmod((1 << r)-1, r)
    d, b = a+1, r-h
    c, z = divmod(a+step, h+1)
    x = a*h-step
    require(1 <= h < r and h*c >= step and x > 0)
    e = Fraction(z*d*h, (b+1)*x)
    ratio = Fraction(x, d*b)
    require(0 <= e <= d//(b+1))
    require(h*z+(h+1)*(h*c-step) == x)
    require(Fraction(h*z, b+1) == ratio*b*e)
    require(Fraction((h+1)*(h*c-step), b) == ratio*(d-(b+1)*e))
    low = lcm(*(v.denominator for v in
                (ratio, ratio*e, ratio*e/k, Fraction(c, k),
                 Fraction(z, b+1), Fraction(h*c-step, b))))
    high = int(ratio*low)
    require(high*d*b == low*x and (a*low+d*high) % k == 0)
    return low, high, c, e


def template(k, step=0):
    """Fill slots in order. Equal point indices can occur in one base edge."""
    r = k-1
    a, h = divmod((1 << r)-1, r)
    d, b = a+1, r-h
    low, high, c, avg = parameters(k, step)
    slots = {j: ([], []) for j in (0, h, h+1, k)}
    for i in range(low):
        for j, count in [(0, c), (h, a+step-(h+1)*c), (h+1, h*c-step)]:
            require(count >= 0)
            slots[j][0].extend([i]*count)
    first, rem = divmod(int(avg*high), high)
    for i in range(high):
        e = first+(i < rem)
        for j, count in [(h, b*e), (h+1, d-(b+1)*e), (k, e)]:
            require(count >= 0)
            slots[j][1].extend([low+i]*count)
    edges = []
    for j, (lo, hi) in slots.items():
        count = (len(lo)+len(hi))//k
        require(len(lo) == count*(k-j) and len(hi) == count*j)
        for i in range(count):
            edges.append(lo[i*(k-j):(i+1)*(k-j)] + hi[i*j:(i+1)*j])
    require(len(edges)*k == low*a+high*d)
    return low, edges


def partite(k, step=0, *, system=None):
    """Replace each node by k copies and take the component of point zero."""
    low, edges = template(k, step) if system is None else system
    incidence = defaultdict(list)
    for f, row in enumerate(edges):
        for j, x in enumerate(row):
            incidence[x].append((f, j))
    pending = [0]
    seen = {0}
    rows = {}
    for p in pending:
        x, col = divmod(p, k)
        for f, pos in incidence[x]:
            shift = (col-pos) % k
            if (f, shift) in rows:
                continue
            e = [k*y+(shift+j) % k for j, y in enumerate(edges[f])]
            require(p in e and {v % k for v in e} == set(range(k)))
            for q in e:
                if q not in seen:
                    pending.append(q)
                    seen.add(q)
            rows[f, shift] = e
    return low*k, list(rows.values())


def offsets(k, rows, n):
    """Choose a spanning tree, a shift by one, then avoid zero cycle sums."""
    at = defaultdict(dict)
    labels = [{} for _ in rows]
    for f, row in enumerate(rows):
        for p in row:
            at[p][f] = None

    def assign(p, f, s):
        require(0 <= s < n and at[p][f] is None)
        at[p][f] = labels[f][p] = s

    queue = [0]
    seen = {0}
    for p in queue:
        for f in at[p]:
            if labels[f]:
                continue
            assign(p, f, 0)
            for q in rows[f]:
                if q not in seen:
                    assign(q, f, 0)
                    seen.add(q)
                    queue.append(q)
    require(len(seen) == len(at))
    extra = False
    for f, row in enumerate(rows):
        for p in row:
            if p in labels[f]:
                continue
            avoid = set()
            for q, z in labels[f].items():
                for g, y in at[q].items():
                    x = at[p].get(g)
                    if x is not None and y is not None:
                        avoid.add((x-y+z) % n)
            require(len(avoid) < n)
            s = 1 if not extra else 0
            while s in avoid:
                s += 1
            assign(p, f, s)
            extra = True
    require(extra)
    return labels


def verify_offsets(k, low, labels, n, step=0):
    """Check the lift at every point of index zero, using translation invariance."""
    r = k-1
    D = (1 << r)-1
    a, h = divmod(D, r)
    d = a+1
    at = defaultdict(list)
    for f, edge in enumerate(labels):
        require(len(edge) == k and {v % k for v in edge} == set(range(k)))
        for p, s in edge.items():
            at[p].append((f, s))
    # Connectivity is certified by one connected layer and a unit shift.
    queue = [0]
    seen = {0}
    unit = False
    visited_edges = set()
    for p in queue:
        for f, s in at[p]:
            if s != 0 or f in visited_edges:
                continue
            visited_edges.add(f)
            for q, z in labels[f].items():
                if z == 1:
                    unit = True
                if z == 0 and q not in seen:
                    seen.add(q)
                    queue.append(q)
    require(seen == set(at) and len(visited_edges) == len(labels) and unit)
    for p, stars in at.items():
        degree = len(stars)
        require(degree == a+(p >= low))
        neighbours = [(q, (s-z) % n) for f, s in stars
                      for q, z in labels[f].items() if q != p]
        require(len(neighbours) == len(set(neighbours)) == degree*r)
        require(sum(q >= low for q, _ in neighbours) == degree*h-step*(p < low))
        total = sum(len(at[q]) for q, _ in neighbours)
        require(total == D*degree-step*(p < low))
    return sum(p < low for p in at)*n, sum(p >= low for p in at)*n


def lift(k, step=0, n=None):
    r = k-1
    a = ((1 << r)-1)//r
    if n is None:
        n = r*a+1
    require(n > r*a)
    low, rows = partite(k, step)
    labels = offsets(k, rows, n)
    left, right = verify_offsets(k, low, labels, n, step)
    return n, left, right, labels


def expand(n, labels):
    pts = sorted(set().union(*(set(e) for e in labels)))
    ids = {x: i for i, x in enumerate(pts)}
    return [[ids[x]*n+(t-s) % n+1 for x, s in row.items()]
            for row in labels for t in range(n)]


def quadruples(t):
    require(t >= 1)
    v, m = 4*t, 6*t
    pairs = [(i+1, (i+1) % v+1) for i in range(v)]
    pairs += [(i+1, i+v//2+1) for i in range(v//2)]
    u = [v+2*j+1 for j in range(m)]
    w = [x+1 for x in u]
    rows = [[x, y, u[i], w[i]] for i, (x, y) in enumerate(pairs)]
    rows += [[u[i], u[i+1], w[(i+2) % m], w[(i+3) % m]] for i in range(0, m, 2)]
    return rows


def actual(k, rows, *, shift=0):
    """Use the set lists alone to reconstruct every degree, pair and sum."""
    graph = defaultdict(list)
    for row in rows:
        require(len(row) == len(set(row)) == k)
        for x in row:
            graph[x].extend(y for y in row if y != x)
    D = (1 << (k-1))-1
    d = (D+k-2)//(k-1)
    degree = {x: len(v)//(k-1) for x, v in graph.items()}
    require(set(degree.values()) == {d-1, d})
    queue = [1]
    seen = {1}
    for x in queue:
        neighbours = graph[x]
        require(len(neighbours) == len(set(neighbours)))
        require(sum(degree[y]+shift for y in neighbours) == D*(degree[x]+shift))
        for y in neighbours:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    require(seen == set(range(1, len(graph)+1)))
    return len(seen)


def test():
    for k in range(4, 257):
        parameters(k)
    print("slot identities", 4, 256)
    for k in range(4, 10):
        n, left, right, labels = lift(k)
        print("lift", k, n, left, right, n*len(labels))
        if k <= 6:
            edges = expand(n, labels)
            require(actual(k, edges) == left+right)
    for t in [1, 2, 3, 5, 13, 100, 1000]:
        rows = quadruples(t)
        require(len(rows) == 9*t and actual(4, rows) == 16*t)
        print("quadruples", t, t*16, t*9)
    solve = run_path(str(base / "components.py"))["solve"]
    check = run_path(str(base / "check_blocks.py"))["check"]
    rows = quadruples(1)
    for i in range(-1, len(rows)):
        data = {"n": 16, "rows": [row for j, row in enumerate(rows) if i != j]}
        cert = solve(data)
        report = check(data, cert)
        require(report[0] == ("FC" if i < 0 else "non-FC"))
        print("delete", i+1 if i >= 0 else "none", *report)


if __name__ == "__main__":
    test()
