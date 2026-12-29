"""Independent integer check of the cut estimates and the exceptional trace."""

from itertools import combinations


def upsets(dimension):
    events = (0, 1)
    for k in range(dimension):
        events = tuple(lo | (hi << (1 << k))
                       for lo in events for hi in events if lo & ~hi == 0)
    return events


def column(width, j):
    return sum(1 << y for y in range(width) if y & (1 << j))


def cuts(dim):
    width = 1 << dim
    columns = [column(width, j) for j in range(dim)]
    for d in upsets(dim):
        h = d.bit_count()
        r = [(d & ~c).bit_count() for c in columns]
        g = [h - 2*x for x in r]
        assert min(g) >= 0
        for j in range(dim):
            edges = sum((d >> (x | (1 << j)) & 1) and not (d >> x & 1)
                        for x in range(width) if x & (1 << j) == 0)
            assert g[j] == edges
        yield d, h, r, g


def closures(rows, dim):
    return [sum(1 << y for y in range(1 << dim)
                if any(x & (1 << j) and x & y == x for x in rows))
            for j in range(dim)]


def lower_faces():
    pool = [x for x in range(16) if x.bit_count() >= 3]
    for z in range(4):
        for a in combinations(pool, z):
            yield z, closures(a, 4)


def on_five():
    count = events = tight = 0
    for d, h, r, g in cuts(4):
        events += 1
        if not 4 <= h < 16:
            continue
        for z, y in lower_faces():
            x = 7-z
            b = [k.bit_count() + (k & ~d).bit_count() for k in y]
            for w in range(x, min(8, h) + 1):
                q = [min(10, 2 + max(4, v + x - u, v + w - 2*u))
                     for v, u in zip(b, r)]
                paid = sum(price*delta for price, delta in zip(q, g))
                due = (2 + w)*(16-h)
                assert paid >= due, (d, z, b, w, q, g, paid, due)
                count += 1
                tight += paid == due
    assert events == 168
    print(f"five marks    {events} upsets, {count} bounds, {tight} tight")


def price(u):
    return (75, 81, 86, 90, 97, 100)[max(0, min(5, u-9))]


def on_six():
    count = events = tight = 0
    for d, h, r, g in cuts(5):
        events += 1
        if not 9 <= h < 32:
            continue
        common = [j for j, u in enumerate(r) if not u]
        assert len(common) <= 1
        for w in range(9, h+1):
            # At 14 and higher, the weight of the common mark is constant.
            # Every other lower bound is weakest in that branch.
            start = min(14, max(12, w)) if common else 14
            for level in range(start, 15):
                q = []
                for j, u in enumerate(r):
                    if j in common:
                        q.append(price(level))
                        continue
                    n = max(9, 12-u, w-2*u)
                    if level <= 13:
                        n = max(n, 13-u, w+3-u)
                    if level == 12:
                        n = max(n, w+6-u)
                    q.append(price(n))
                paid = sum(delta*value for delta, value in zip(g, q))
                due = (32-h)*price(w)
                assert paid >= due, (d, h, r, w, level, q, paid, due)
                count += 1
                tight += paid == due
    assert events == 7581
    print(f"six marks     {events} upsets, {count} bounds, {tight} tight")


def exceptional():
    # Low four bits carry the marked columns. Exterior labels are the high bits.
    base = {0, 7, 11, 15}
    layers = {0: base, 31: set(range(16)),
              30: set(range(8)) | {11, 15},
              29: {0, 1, 2, 3, 7, 8, 9, 10, 11, 15}}
    for x in range(1, 7):
        layers[31 ^ (4*x)] = base | {4, 8, 12}
    rows = {16*t + x for t in layers for x in layers[t]}
    assert len(rows) == 82 and {x for x in rows if x < 16} == base
    assert all((x | y) in rows for x, y in combinations(rows, 2))
    degrees = tuple(sum((x >> i) & 1 for x in rows) for i in range(4))
    assert degrees == (41, 41, 41, 41)
    print(f"two triples   {len(rows)} rows, marked degrees {degrees}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    on_five()
    on_six()
    exceptional()
