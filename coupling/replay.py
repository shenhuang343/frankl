"""Independently rebuild the tested cases. Read 2mn-denominator tables from stdin."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import prod
from sys import stdin

def demand(test, msg):
    if not test:
        raise ValueError(msg)

def generate(upper=(), x=15):
    if x < 0:
        if upper:
            yield upper
        return
    yield from generate(upper, x - 1)
    if all((x | y) in upper for y in upper):
        yield from generate(upper + (x,), x - 1)

def code(rows):
    return sum(1 << x for x in rows)

def exp_entropy(counts):
    """2^(t H) for a histogram of total mass t."""
    t = sum(counts)
    return Q(t**t, prod(c**c for c in counts))

bits = (1, 2, 4, 8)
reads = list(permutations(bits))
rename = [[sum(b for a, b in zip(bits, p) if x & a) for x in range(16)]
          for p in reads]
powers = [i**i for i in range(513)]

def fair(rows, s, bit):
    """Two tokens per input word. Within each s-fibre, give one half of
    all tokens a zero on the extra bit, serving zero inputs first."""
    parts = defaultdict(list)
    for x in rows:
        parts[x & s].append(int(bool(x & bit)))
    outcomes = []
    for values in parts.values():
        result = sorted(values * 2)[:len(values)] + [1] * len(values)
        outcomes.extend(Counter(result).values())
    return exp_entropy(outcomes)

def candidates(rows, record=None):
    q = tuple(sum(not x & b for x in rows) for b in bits)
    h = [exp_entropy(Counter(x & s for x in rows).values()) for s in range(16)]
    tests = [(s, b, fair(rows, s, b) / (4**u))
             for u, b in zip(q, bits) for s in range(16) if not s & b]
    good = []
    total = 0
    for p in reads:
        if any(q[bits.index(b)] > q[bits.index(c)] for b, c in zip(p, p[1:])):
            continue
        total += 1
        w, s = {}, 0
        for b in p:
            w[b] = h[s + b] / h[s]
            s += b
        if all(prod(w[r] for r in bits if s & r)**2 * w[b] <= limit
               for s, b, limit in tests):
            if record is not None:
                record.append(p)
            good.append(tuple((w[b].numerator, w[b].denominator) for b in bits))
    demand(good, "empty set of orders")
    return q, good, total

def maximum(allocations, q):
    u, v = 0, 1
    for w in allocations:
        n, d = 1, 1
        for (x, y), k in zip(w, q):
            n *= x**k
            d *= y**k
        if n*v > d*u:
            u, v = n, d
    return u, v

def read_table(data, rows, cols):
    n, m = len(rows), len(cols)
    header = code(rows).to_bytes(2, 'little') + code(cols).to_bytes(2, 'little')
    demand(data.read(4) == header, "missing, repeated or out-of-order pair")
    raw = data.read(m*n)
    demand(len(raw) == m*n, "truncated table")
    hist = [0]*16
    for i, x in enumerate(rows):
        line = raw[m*i:m*(i+1)]
        demand(sum(line) == 2*m, "row total")
        for y, e in zip(cols, line):
            hist[x | y] += e
    for j in range(m):
        demand(sum(raw[j::m]) == 2*n, "column total")
    return hist

def compare(hist, left, right):
    u, v = left
    x, y = right
    a = powers[sum(hist)] * (v*y)**2
    b = prod(powers[c] for c in hist) * (u*x)**2
    demand(a >= b, "insufficient entropy")
    return a == b

def main(data):
    laws = []
    n_perms = n_keep = 0
    for rows in generate():
        name = min(code(p[x] for x in rows) for p in rename)
        q, w, count = candidates(rows)
        n_perms += count
        n_keep += len(w)
        laws.append((rows, name, q, len(w), set(w)))
    pairs = tight = orders = orbits = 0
    for rows, a, q, k, w in laws:
        if code(rows) != a:
            continue
        orbits += 1
        memo = {}
        for cols, b, r, l, z in laws:
            if b < a:
                continue
            h = read_table(data, rows, cols)
            if r not in memo:
                memo[r] = maximum(w, r)
            tight += compare(h, memo[r], maximum(z, q))
            orders += k*l
            pairs += 1
    demand(data.read(1) == b'', "trailing data")
    print("families", len(laws), "orbits", orbits, "sorted orders", n_perms, "retained", n_keep)
    print("pairs", pairs, "order pairs covered", orders, "tight", tight)
    demand((len(laws), orbits, pairs) == (4959, 367, 911296), "coverage")

if __name__ == '__main__':
    main(stdin.buffer)
