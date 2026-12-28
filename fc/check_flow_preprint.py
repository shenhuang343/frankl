"""Recompute numerical data from the printed tables of the v1 flow draft."""
from fractions import Fraction
from itertools import combinations
from math import comb, lcm, prod
from pathlib import Path
import re


def require(ok):
    if not ok:
        raise ArithmeticError("preprint calculation failed")


def numbers(s):
    return list(map(int, re.findall(r"-?\d+", s)))


def table(s, name):
    return re.findall(r"\\begin\{"+name+r"\}(.*?)\\end\{"+name+r"\}", s, re.S)


def digits(text):
    return [int(q) for q in text]


def mask(word):
    v = digits(word)
    require(len(set(v)) == len(v))
    return sum(1 << (i-1) for i in v)


def counts(words, n):
    generators = [mask(t) for t in words]
    base = []
    tests = [[] for _ in range(n)]
    for x in range(2**n):
        joined = 0
        for g in generators:
            if x & g == g:
                joined |= g
        if x == joined:
            base.append(x)
        for i in range(n):
            if not ((x ^ joined) >> i & 1):
                tests[i].append(x)
    return base, tests


def balance(h, n):
    return [2*sum(x >> i & 1 for x in h)-len(h) for i in range(n)]


def matrix(h, n=7):
    return [balance(x, n) for x in h]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mult(m, v):
    return [dot(a, v) for a in m]


def example():
    base, tests = counts(["123"], 3)
    family = set(base)
    for j, h in enumerate(tests):
        family.update((1 << (j+3)) | x for x in h)
    family.update((i << 3) | x for i in range(8) if i.bit_count() >= 2 for x in range(8))
    require(len(family) == 49 and balance(family, 3) == [-1]*3)
    require(all(x | y in family for x in family for y in family))


def six(s):
    p = re.search(r"P=\\\{([\d,]+)\\\}", s)[1].split(",")
    require(len(p) == 6 == len(set(p)) and all(len(x) == 4 for x in p))
    _, tests = counts(p, 7)
    q = matrix(tests)
    h = list(map(len, tests))
    got = [numbers(r) for r in table(s, "array")[0].split(r"\\")]
    require(got == [u+[z] for u, z in zip(q, h)])
    w = numbers(s.split("Take $w=(")[1].split(")")[0])
    v = numbers(s.split(r"v^\top=(")[1].split(")")[0])
    rhs = numbers(s.split("$Qw=(")[1].split(")")[0])
    require(mult(q, w) == rhs and min(rhs+w) > 0)
    denom = numbers(s.split("take $y=v/")[1].split("$")[0])[0]
    c = numbers(s.split("$Qv=")[1].split("h")[0])[0]
    require(sum(v)+c == denom and min(v+[c]) > 0 and mult(q, v) == [c*z for z in h])

    extra = s.split(r"P^+=P\cup\{")[1].split("\\")[0]
    require(extra == "356")
    base, large = counts(p+[extra], 7)
    r = matrix(large)
    require([i+1 for i in range(7) if q[i] != r[i]] == digits(extra))
    got = [numbers(x) for x in table(s, "pmatrix")[0].split(r"\\")]
    require(got == [r[i-1] for i in digits(extra)])
    u = numbers(s.split("With $u=(")[1].split(")")[0])
    result = numbers(s.split("$Ru=(")[1].split(")")[0])
    require(mult(r, u) == result and min(u) > 0 > max(result))

    m = numbers(s.split(r"Use"+"\n"+r"\[")[1].split(")")[0])
    require(len(m) == 7 and min(m) > 0 and sum((x+31)//32 for x in m) == comb(5, 3))
    pieces = [x for a, rows in zip(m, large) for x in rows*(a-1)]
    changes = {}
    tab = table(s, "tabular")[0].split(r"\midrule")[1]
    for line in tab.split(r"\\"):
        if "&" in line:
            j, g, t, old, new = numbers(line)
            big = set(large[j-1])
            big.update(x for x in range(128) if any(x & e == e for e in map(mask, map(str, (g, t)))))
            require(len(large[j-1]) == old and len(big) == new)
            require(all(x | y in big for x in big for y in big))
            changes[j] = big
    require(sorted(changes) == [1, 4, 5])
    for i, h0 in enumerate(large, 1):
        pieces.extend(changes.get(i, h0))
    require((len(base), len(pieces)) == (17, 17608))
    require(balance(pieces+base, 7) == [-1]*7)
    require(len(pieces+base)+6*32*128 == 42201 == 2*21100+1)


def triples(s):
    tabs = table(s, "tabular")
    require(len(tabs) == 1)
    vec = {}
    for row in tabs[0].split(r"\midrule")[1].split(r"\\"):
        if "&" in row:
            name, words, c, t, m = row.strip().split("&")
            vec[name.strip()] = (words.split(), numbers(c), int(t), int(m))
    long, sync, short = [x.split(r"\hline")[1] for x in table(s, "array")]
    rows = lambda tab: [z.split("&") for z in tab.split(r"\\") if "&" in z]
    tabulated = [list(map(int, z[1:])) for z in rows(long)]
    bounds, steps = [list(map(int, z[1:])) for z in rows(sync)]
    paired = {typ.strip().split("{")[1][:2]: (int(k), numbers(u), numbers(v))
              for typ, k, u, v in rows(short)}
    require(list(vec) == "P1 P2 P3 P4 D2 D3 D4".split())
    require([x[3] for x in vec.values()] == [3, 21, 69, 261, 24, 69, 477])
    require(sum(x[3] for x in vec.values()) == comb(12, 6))
    require(list(zip("P2 P3 D2 D3 P4 P4 D4".split(), bounds, steps, strict=True)) ==
            [("P2", 6, 12), ("P3", 22, 44), ("D2", 7, 22), ("D3", 22, 49),
             ("P4", 3, 107), ("P4", 16, 153), ("D4", 17, 238)])
    for index, (typ, (words, c, t, m)) in enumerate(vec.items()):
        n = len(c)
        require(min(c) > 0 and sum(c) == t)
        base, h = counts(words, n)
        a, sizes = len(base), list(map(len, h))
        initial, b = balance(base, n), matrix(h, n)
        d = lcm(*sizes)

        def rates(v):
            require(len(v) == n and min(v) >= 0)
            return mult(zip(*b), [Fraction(i, w) for i, w in zip(v, sizes)])

        require([a, min(sizes), d, d*max(rates(c))] == [z[index] for z in tabulated])
        require(d*max(rates(c)) <= -1 and min(sizes)**t >= d*a**t)
        if typ == "P1":
            require(len(set(sizes)) == 1 and initial == [0]*n)
            require(mult(zip(*b), c) == [-1]*n and t == m)
            continue

        for name, limit, cap in zip("P2 P3 D2 D3 P4 P4 D4".split(), bounds, steps):
            if typ != name:
                continue
            worst = 0
            for r in range(1, limit+1):
                left = [max(0, x)*a**(r-1) for x in initial]
                for count in range(cap+1):
                    if max(left) < 0:
                        worst = max(worst, count)
                        break
                    i = left.index(max(left))
                    left = [x+sizes[i]**(r-1)*y for x, y in zip(left, b[i])]
                else:
                    raise ValueError("synchronous list too long")
            require(worst == cap)

        if typ not in paired:
            require(m == 3*t)
            continue
        k, u, v = paired[typ]
        require((t, k, m) == {"P4": (127, 17, 261), "D4": (224, 31, 477)}[typ])

        def size(w):
            require(sum(w) <= k)
            return 2**(n*(k-sum(w)))*prod(x**y for x, y in zip(sizes, w))

        require(max(size(u)*x+size(v)*y for x, y in zip(rates(u), rates(v))) <= -a**k)
        cost = 107 if typ == "P4" else 238
        require(max(2*t+7, t+(k-1)//2+cost, t+(t-1-k)//2+2*(k+1),
                    t+(t-1-k)//3+2*(k+(t-1)//4-1)) <= m)


if __name__ == "__main__":
    source = Path(__file__).resolve().parents[1] / "docs" / "frankl-flow-v1.tex"
    text = source.read_text(encoding="utf-8")
    example()
    six(text.split(r"\label{sec:six}")[1].split(r"\label{sec:rotations}")[0])
    triples(text.split(r"\label{sec:triples}")[1].split(r"\label{sec:checks}")[0])
    print("49 rows, both arrays of face balances, seven deficits and seven triple types verified.")
