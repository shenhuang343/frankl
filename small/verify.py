"""Integer dynamic program for the eight-bit first section (Python 3.10+).

The lists contain one entry per row. A state records their total size so
far, the least admissible next entry and the remaining parity. It keeps
separate upper bounds from every two-cutoff estimate.
"""
from functools import cache
from math import lcm

D = 8
N = 1 << D
K = (N-1)//3
F = [0]
for j in range(N):
    F.append(F[-1] + j.bit_count())
P = [D*j-2*f for j, f in enumerate(F)]
S = lcm(*range(1, N+1))
UNIT = S**3


def coefficients(ell, cutoff, order):
    """Return one row's contribution to S(1) before the entrance deduction."""
    adjusted = [P[i]-2*(order-1)*max(0, i-N//4) for i in range(K+1)]
    output = [None]
    for j in range(1, K+1):
        reward = 2*F[j]*(S//j)
        tau = min(ell, 2*ell-j)*(S//ell) if j <= cutoff else 0
        bonus = min(S//cutoff, max(0, S//j-S//ell))
        base = S+reward-order*j*bonus
        line = [(base-(adjusted[i+j]-adjusted[i])*(S//max(j, ell)))*S*S
                for i in range(K-j+1)]
        output.append((line, reward*tau))
    return output


def check_size(total, step, menu):
    """step 1 starts with three ones. Step 2 starts with two and uses even parts."""
    c = min([S] + [P[i]*(S//i) for i in range(1, N-total+1)])
    first = 2 if step == 2 else 3
    tables = []
    for rule in menu:
        values = [None]
        for j in range(1, total+1):
            base, pay = rule[j]
            values.append([x-pay*c for x in base[:total-j+1]])
        tables.append(values)
    size = len(menu)

    @cache
    def suffix(h, least, parity):
        # Entries are returned separately for each estimate. An empty set
        # of continuations is represented by None.
        if h == total:
            return (0,)*size if parity == 0 else None
        if least+h > total:
            return None
        skip = suffix(h, least+step, parity)
        take = suffix(h+least, least, 1-parity)
        if take is None:
            return skip
        filled = tuple(y+t[least][h] for y, t in zip(take, tables))
        if skip is None:
            return filled
        return tuple(map(max, skip, filled))

    @cache
    def multiplicity(h, least):
        if h == total:
            return 1
        if least+h > total:
            return 0
        return multiplicity(h, least+step) + multiplicity(h+least, least)

    nodes = leaves = 0

    def visit(h, least, parity, prefix, cost):
        nonlocal nodes, leaves
        nodes += 1
        for p in (0, 1):
            extra = suffix(h, least, p)
            if extra is None:
                continue
            # S(1) is an integer congruent to the number of rows modulo two.
            # Its first forbidden value is two or three.
            if min(x+y for x, y in zip(extra, cost)) >= (2+(parity ^ p))*UNIT:
                break
        else:
            leaves += 1
            return multiplicity(h, least)
        if h == total:
            raise ArithmeticError(prefix)
        covered = 0
        for j in range(least, total-h+1, step):
            covered += visit(h+j, j, 1-parity, prefix+[j],
                             tuple(c+t[j][h] for c, t in zip(cost, tables)))
        return covered

    count = visit(first, step, first % 2, [1]*first,
                  tuple(sum(t[1][:first]) for t in tables))
    if count != multiplicity(first, step):
        raise ArithmeticError((total, step, count))
    suffix.cache_clear()
    multiplicity.cache_clear()
    return nodes, leaves, count


def main():
    rules = [coefficients(ell, q, order) for ell in range(1, 17)
             for q in sorted({ell, 2*ell-1}) for order in (1, 2)]
    nodes = leaves = 0
    lists = 1  # The one-row ideal has score 1-8.
    for k in range(2, K+1):
        for step in (1, 2):
            if (k < 3 and step == 1) or (step == 2 and k % 2):
                continue
            a, b, c = check_size(k, step, rules)
            nodes += a
            leaves += b
            lists += c
    if lists != 161_994_113:
        raise ArithmeticError(lists)
    print(nodes, 'nodes,', leaves, 'terminal branches,', lists, 'complete lists')
    print('PASS, S(1) at most 1 in an eight-bit first section')


if __name__ == '__main__':
    main()
