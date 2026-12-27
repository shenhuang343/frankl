"""Exact tests of private projections and union target sizes, no external packages."""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import prod


def require(value):
    if not value:
        raise ValueError("test failed")


def families(i, rows=()):
    # A union of different incomparable masks is greater than either one.
    if i < 0:
        if rows:
            yield rows
        return
    yield from families(i-1, rows)
    if all((x | i) in rows for x in rows):
        yield from families(i-1, rows+(i,))


def partitions(n):
    if n == 0:
        yield ()
        return
    last = 1 << (n-1)
    for p in partitions(n-1):
        yield p + (last,)
        for i in range(len(p)):
            yield p[:i] + (p[i] | last,) + p[i+1:]


def rank(rows):
    # Gaussian elimination over Q, clearing denominators at each pivot.
    basis = {}
    for row in rows:
        for i in range(len(row)):
            a = row[i]
            if a == 0:
                continue
            if i not in basis:
                basis[i] = row
                break
            b = basis[i]
            row = [b[i]*y-a*x for x, y in zip(b, row)]
    return len(basis)


def masks(p):
    for x in range(1 << len(p)):
        yield sum(a for i, a in enumerate(p) if (x >> i) & 1)


def check(n):
    cases = 0
    capped = 0
    pairs = 0
    strict = 0
    all_families = list(families((1 << n)-1))
    for blocks in partitions(n):
        masks_out = list(masks(blocks))
        sup = [sum((1 << i) for i, a in enumerate(blocks) if x & a)
               for x in range(1 << n)]
        b = len(blocks)

        @lru_cache(None)
        def fibre(rows):
            # D(prefix) = product of cell_size**cell_size.  For n0 rows
            # the charge on bit i is log2(D_before/D_after)/n0.
            def D(mask):
                c = Counter(x & mask for x in rows)
                return prod(a**a for a in c.values())
            ds = [D(masks_out[(1 << j)-1]) for j in range(b+1)]
            require(ds[0] == len(rows)**len(rows) and ds[-1] == 1)
            out = []
            for keep, mask in enumerate(masks_out):
                k = len({x & mask for x in rows})
                idx = [i for i in range(b) if (keep >> i) & 1]
                require(prod(ds[i] for i in idx) <=
                        k**len(rows) * prod(ds[i+1] for i in idx))
                out.append(k)
            return out

        for rows in all_families:
            groups = defaultdict(list)
            for x in rows:
                groups[sup[x]].append(x)
            q = {s: fibre(tuple(v)) for s, v in groups.items()}
            r = rank([[1] + [(s >> i) & 1 for i in range(b)] for s in groups])-1
            require(0 <= r <= b and len(groups) <= 1 << r)
            cases += 1
            for s, t in product(groups, repeat=2):
                k = q[s][s & ~t] * q[t][t & ~s]
                require((s | t) in groups and k <= len(groups[s | t]))
                pairs += 1
                strict += k < len(groups[s | t])
            if any(rows) and all(2*sum(bool(x & a) for x in rows) <= len(rows)
                                 for a in blocks):
                capped += 1
                # 2^(4*(kappa*r*r + r*log2(6))) = (27/16)^(r*r) * 6^(4*r).
                require(r and len(rows)**4 * 16**(r*r) <= 27**(r*r) * 6**(4*r))
        fibre.cache_clear()
    return len(all_families), cases, capped, pairs, strict


def inequalities():
    # Verify kappa = 3/4 log2 3 - 1, g = log2(3/2), and small comparisons.
    require(3**12 > 2**19 and 3**5 < 2**8)
    require(3**2 > 2**3 and 4**16 < 3**16 * 2**7)
    # Column order matters to elimination. This input changes its last
    # entry to a nonzero pivot when the leading entry is removed.
    require(rank([[1, 1], [1, 0]]) == 2)
    require(rank([[1, 1], [1, 1]]) == 1)
    # For the spectral moment, r+1 equiprobable singleton supports,
    # unit charge on their only occupied position.  W is 2 off the
    # diagonal and 0 on it. This rank test does not require closure.
    for r in range(1, 65):
        d = r+1
        mass = 2*d*r
        square = 4*d*r
        require(d*mass**2 == r*square*d**2)
        require(r*mass**2 > (r-1)*square*d**2)
    # Deliberately omit a target and then delete one of its private patterns.
    left = (0b0001, 0b0011)
    right = (0b0100, 0b1100)
    out = {x | y for x in left for y in right}
    require(len(out) == len(left)*len(right))
    for bad in (set(), out-{0b1111}):
        try:
            require(len(left)*len(right) <= len(bad))
        except ValueError:
            continue
        raise ValueError("accepted a deficient target")
    # Two rational bounds on log2 3 certified by integer comparisons.
    lo, d = 176251, 111202
    hi, e = 301994, 190537
    require((1 << lo) < 3**d)
    require((1 << hi) > 3**e)
    require((3*lo-4*d)*10**9 > 16*d*47180468)
    require((3*hi-4*e)*10**9 < 16*e*47180469)
    require((3*hi-4*e)*46038**2 < 16*e*10**8)
    for r in (10, 15, 16, 20, 50, 100, 1000):
        top = (3*r*r+4*r)*hi + (r-r*r)*4*e
        units = (top*100 + 4*e-1)//(4*e)
        print(f"rank {r}: L < {units//100}.{units%100:02d}")


if __name__ == "__main__":
    print("points, families, partitions with families, capped, ordered pairs, slack pairs")
    def closed(m):
        a = [x for x in range(16) if m >> x & 1]
        return all(m >> (i | j) & 1 for i in a for j in a)
    direct = {m for m in range(1, 1 << 16) if closed(m)}
    require(direct == {sum(1 << s for s in L) for L in families(15)})
    for n, total in enumerate((3, 13, 121, 4959), start=1):
        ans = check(n)
        require(ans[0] == total)
        print(n, *ans)
    inequalities()
    print("PASS")
