"""Construct and check five cyclic lifts and their strict integer potentials.

Independent implementation. Uses no output files and imports no project code.
"""
from fractions import Fraction
from math import gcd


def check(p):
    if not p:
        raise ValueError("failed to certify the lift")


def labels(k, n, m):
    """Read point IDs from each class in passes of coprime stride."""
    a, h = divmod(2**(k-1)-1, k-1)
    high = k*m-a*n
    ones = (a+1)*high-h*m
    for bit, length in enumerate((m-ones, ones)):
        block = [[] for _ in range(length)]
        for group in (0, 1):
            size = high if group else n-high
            offset = n-high if group else 0
            q, t = divmod(ones*(h+1 if group else k-h-1), size)
            sequence = []
            for i, count, num in [(offset+size-t, t, q+1), (offset, size-t, q)]:
                if not count:
                    continue
                passes = num if bit else a+group-num
                for j in range(passes):
                    stride = next(s for s in range(2*j+6, 2*j+7+count) if gcd(s, count) == 1)
                    first = (j*j+2*bit) % count
                    sequence.extend(i+(first+stride*z) % count for z in range(count))
            for index, i in enumerate(sequence):
                row = index % length
                block[row if group else length-1-row].append(i)
        yield from block


def shifts(k, n, edges, period):
    """A slot at position j has offset j modulo k. Forbid repeated differences."""
    used = set()
    for edge in edges:
        parts = []
        for j, b in enumerate(edge):
            for pos in range(j, period, k):
                pairs = set()
                for a, x in parts:
                    pairs.add((a*n+b)*period+(pos-x) % period)
                    pairs.add((b*n+a)*period+(x-pos) % period)
                if len(pairs) == 2*j and pairs.isdisjoint(used):
                    break
            else:
                raise ValueError("no admissible offset")
            used.update(pairs)
            parts.append((b, pos))
        yield parts


def verify(k, n, m, period, steps):
    D = 2**(k-1)-1
    a, h = divmod(D, k-1)
    high = k*m-a*n
    edges = list(labels(k, n, m))
    check(len(edges) == m and all(len(row) == k for row in edges))
    columns = [[] for _ in range(n)]
    for line, edge in enumerate(edges):
        check(sum(i >= n-high for i in edge) in {h, h+1})
        for i in edge:
            check(0 <= i < n)
            columns[i].append(line)
    degree = [len(col) for col in columns]
    check(degree == [a]*(n-high)+[a+1]*high)

    y = degree[:]
    for _ in range(steps):
        # (A+(a+1)I)y = B B^T y + (a+1-J)y
        total = [sum(map(y.__getitem__, row)) for row in edges]
        y = [sum(map(total.__getitem__, col))+(a+1-len(col))*v for col, v in zip(columns, y)]
    check(min(y) > 0)

    construction = list(shifts(k, n, edges, period))
    check(len(construction) == m and period % k == 0)
    at = [[] for _ in range(n)]
    for line, row in enumerate(construction):
        check(len(row) == k and {x % k for i, x in row} == set(range(k)))
        check([i for i, _ in row] == edges[line])
        for i, x in row:
            check(0 <= x < period)
            at[i].append((line, x))

    # For every label i, verify the neighbors of the copy with coordinate 0.
    # Translation acts transitively on all copies of that label.
    margins = []
    for i, positions in enumerate(at):
        neighbors = [(u, (x-z) % period) for line, z in positions
                     for u, x in construction[line] if (u, x) != (i, z)]
        check(len(positions) == degree[i])
        check(len(neighbors) == len(set(neighbors)) == degree[i]*(k-1))
        check((i, 0) not in neighbors)
        margins.append(D*y[i]-sum(y[j] for j, _ in neighbors))
    check(min(margins) > 0)

    # Materialize the two smallest lifts and repeat the checks on ordinary sets.
    if k <= 5:
        family = {frozenset(period*i+(x+t) % period for i, x in row)
                  for row in construction for t in range(period)}
        check(len(family) == period*m)
        links = [set() for _ in range(period*n)]
        for row in family:
            check(len(row) == k)
            for u in row:
                check(links[u].isdisjoint(row))
                links[u].update(row-{u})
        for u, link in enumerate(links):
            i = u//period
            check(len(link) == degree[i]*(k-1))
            check(D*y[i]-sum(y[j//period] for j in link) == margins[i])
    return n*period, m*period, Fraction(k*m, n), min(margins), max(y)


if __name__ == "__main__":
    for row in [(4, 574, 325, 8, 56), (5, 1298, 961, 10, 34), (6, 6308, 6497, 12, 17),
                (7, 11251, 16843, 14, 10), (8, 30449, 69032, 32, 11)]:
        print(row[0], *verify(*row))
