"""Check a seven-uniform list from the sets alone. No imports from the generator."""

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import gcd
from pathlib import Path
import sys


def check(truth, message):
    if not truth:
        raise ArithmeticError(message)


def verify(data):
    edges = [tuple(map(int, line.split())) for line in data.splitlines()]
    check(all(len(set(e)) == len(e) == 7 for e in edges), "invalid set")
    n, m = 9068, len(edges)
    check(m == 13575 and gcd(n, m) == 1, "size or gcd")
    check(set().union(*edges) == set(range(n)), "support")
    cutoff = Fraction(63, 6)-Fraction(6*7*63, 8*(4*63**2-7))
    check(Fraction(7*m, n) == cutoff == Fraction(95025, 9068), "average")
    incident = [[] for _ in range(n)]
    graph = [set() for _ in range(n)]
    for i, edge in enumerate(edges):
        for v in edge:
            incident[v].append(i)
        for v, w in combinations(edge, 2):
            check(w not in graph[v], "repeated point pair")
            graph[v].add(w)
            graph[w].add(v)
    seen = {0}
    stack = [0]
    while stack:
        for w in graph[stack.pop()]:
            if w not in seen:
                stack.append(w)
                seen.add(w)
    check(len(seen) == n, "disconnected")
    high = [len(items)-10 for items in incident]
    first = [sum(high[v] for v in e)-3 for e in edges]
    flag = [sum(first[i] for i in items)-4-2*high[v] for v, items in enumerate(incident)]
    second = [sum(flag[v] for v in e)-3 for e in edges]
    check(set(high+first+flag+second) == {0, 1}, "type out of range")
    score = [2482+216*s+3*z for s, z in zip(high, flag)]
    check(0 < 3*max(score) <= 4*min(score), "ratio")
    blocks = [[0]*4 for _ in range(4)]
    for v, items in enumerate(incident):
        s, z = high[v], flag[v]
        check(sum(second[i] for i in items) == 4+s+(1+s)*z, "second margin")
        for i in items:
            blocks[2*s+z][2*first[i]+second[i]] += 1
        check(sum(score[w] for w in graph[v]) == 63*score[v], "eigenvector")
    check(blocks == [[12600, 1830, 1830, 7790], [9760, 1830, 1830, 9760],
                     [9760, 915, 3050, 9760], [7010, 1830, 1830, 13640]], "block totals")
    print("vertices", n, "sets", m, "average", cutoff, "reachable", len(seen))
    print("distinct unordered pairs", sum(map(len, graph))//2)
    print("point counts by weight", sorted(Counter(score).items()))
    print("edge counts by weight", sorted(Counter(sum(score[v] for v in e) for e in edges).items()))
    print("all weighted neighbour sums equal 63 times the point weight")
    print("one deletion preserves support and gives average", Fraction(7*(m-1), n))
    print("SHA-256", sha256(data).hexdigest())


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name("seven_uniform.txt")
    verify(path.read_bytes())
