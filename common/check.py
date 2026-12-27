"""Finite consistency checks. The proofs are independent of this program."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import ceil, log2, sqrt


def require(condition):
    if not condition:
        raise ArithmeticError("a consistency check failed")


def entropy(counts):
    total = sum(counts)
    return log2(total) - sum(n * log2(n) for n in counts if n) / total


@lru_cache(None)
def h(x):
    if x == 0 or x == 1:
        return 0.0
    return -x * log2(x) - (1 - x) * log2(1 - x)


def loss(p):
    z = 0.5 - p
    return 1 - h(0.25) - 2 * log2(9 / 8) * z - log2(256 / 243) * z*z


def split(rows, bit):
    return tuple(r for r in rows if not r & bit), tuple(r for r in rows if r & bit)


def joint(rows, other, order, mass, pairs):
    """Propagate the entire ordered pair of rows, integrating thresholds exactly."""
    if not order:
        require(len(rows) == len(other) == 1)
        pairs[rows[0], other[0]] += mass
        return
    a, b = split(rows, order[0])
    c, d = split(other, order[0])
    x, y = F(len(a), len(rows)), F(len(c), len(other))
    for s, t, prob in ((a, c, min(x, y)), (a, d, max(0, x-y)),
                       (b, c, max(0, y-x)), (b, d, 1-max(x, y))):
        if prob:
            joint(s, t, order[1:], mass*prob, pairs)


def experiment(rows, reps, order):
    m = len(rows)
    cells = {s: tuple(r for r in rows if (r & reps) == s) for s in {r & reps for r in rows}}
    pairs = Counter()
    for s in cells.values():
        for t in cells.values():
            joint(s, t, order, F(len(s)*len(t), m*m), pairs)
    left, right, joins = Counter(), Counter(), Counter()
    for (a, b), weight in pairs.items():
        require(a | b in rows)
        left[a] += weight
        right[b] += weight
        joins[a & reps, b & reps, a | b] += weight
    require(all(left[a] == right[a] == F(1, m) for a in rows))
    k = entropy([len(s) for s in cells.values()])
    output = entropy(joins.values()) - 2*k
    gain = total = 0
    for bit in order:
        forced = sum(len(s) for s in cells.values() if all(not a & bit for a in s))/m
        next_cells = {}
        e = score = 0
        for j, s in cells.items():
            a, b = split(s, bit)
            x = len(a)/len(s)
            e += len(s)*h(x)/m
            score += len(s)*(h(x) if x <= 0.5 else sqrt(h(x)))/m
            if a:
                next_cells[j] = a
            if b:
                next_cells[j | bit] = b
        total += e
        gain += 2*forced*e + score*score
        cells = next_cells
    # Deliberately mark all forced prefixes for a negative test only.
    require(abs(k + total - log2(m)) < 1e-10)
    return output, len(pairs), gain


def static_gain(rows, reps, order):
    gain = 0
    read = reps
    m = len(rows)
    for bit in order:
        active = {a & reps for a in rows if a & bit}
        forced = sum((a & reps) not in active for a in rows)/m
        count = Counter(a & read for a in rows)
        zeros = Counter(a & read for a in rows if not a & bit)
        e = score = 0.0
        for j, n in count.items():
            x = zeros[j]/n
            e += n*h(x)/m
            score += n*(h(x) if x <= 0.5 else sqrt(h(x)))/m
        gain += 2*forced*e + score**2
        read |= bit
    return gain


def square(rows, reps, bits):
    counts = Counter(a & reps for a in rows)
    u = Counter((a | b) & reps for a in rows for b in rows)
    k, d = entropy(counts.values()), entropy(u.values())
    p = max(sum(bool(a & i) for a in rows) for i in bits)/len(rows)
    gap = log2(len(rows)) - k
    slack = k - d - (1-2*p)*gap - gap*gap/(len(bits)-reps.bit_count())
    return slack, p, k, d


def legal(law, order):
    for j, bit in enumerate(order):
        if not any(row & bit for row in law):
            continue
        seen = sum(order[:j])
        for t in {a & seen for a in law}:
            balance = sum(w*(1 if a & bit else -1) for a, w in law.items() if a & seen == t)
            if balance < 0:
                return False
    return True


def verify():
    bits = (1, 2, 4, 8)
    bad = None
    families = covers = weak = pairs = runs = 0
    for m in range(1, 17):
        for rows in combinations(range(16), m):
            if not all(a | b in rows for a, b in combinations(rows, 2)):
                continue
            families += 1
            for reps in range(1, 15):
                if not all(any(j & reps and all(not a & i or a & j for a in rows)
                               for j in bits) for i in bits):
                    continue
                covers += 1
                gap, p, k, d = square(rows, reps, bits)
                require(gap > -1e-10)
                if p <= 0.5:
                    weak += 1
                    require(k - d <= reps.bit_count()*loss(p) + 1e-10)
                body = tuple(i for i in bits if not i & reps)
                for order in sorted({body, body[::-1]}):
                    output, visited, dynamic = experiment(rows, reps, order)
                    if bad is None and dynamic > output+1e-6:
                        bad = rows, reps, order, dynamic, output
                    gain = static_gain(rows, reps, order)
                    require(gain <= output + 1e-10 and output <= log2(m)-d + 1e-10)
                    pairs += visited
                    runs += 1
    print(f"Nonempty union-closed families on four labelled points: {families}")
    print(f"Proper nonempty covers: {covers}, including {weak} at the half cap")
    print(f"Shared-threshold experiments: {runs}, positive ordered input pairs: {pairs}")
    require(bad is not None)
    out, _, dynamic = experiment((0, 1, 3), 0, (1, 2))
    require(static_gain((0, 1, 3), 0, (1, 2)) < out)
    require(dynamic > out + 0.14 and abs(out - log2(3)) < 1e-10)
    print(f"Rejected dynamic marking on three rows: {dynamic:.9f} > {out:.9f} bits.")
    require(square((0, 1, 2, 5, 10), 3, bits)[0] < -0.1)
    require(square((0, 1, 2, 3), 1, (1, 2))[0] < -0.1)
    require(legal({0: 1, 1: 1, 3: 2}, (2, 1)))
    require(not legal({0: 1, 1: 1, 3: 2}, (1, 2)))
    require(abs(loss(0.5)-(1-h(0.25))) < 1e-12)
    need = ceil((400-100)**2/(100*loss(0.5)))
    require(need == 4769)
    print("Rejected missing closure, missing cover and a reversed read order.")
    print(f"At log2(m) = 400 and b = 100 the lower bound on n - b is {need}.")


if __name__ == "__main__":
    verify()
