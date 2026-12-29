"""Independent exact check of the scalar proof in quarter.md.

AI research draft without independent human peer review.
Run on Python 3.10 or later without -O. No solver or generated code is imported.
"""
import json
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Assertions are required.")


class Poly(dict):
    """A sparse polynomial in ten variables, with sorted strings as monomials."""

    def __init__(self, value):
        if isinstance(value, str):
            assert len(value) == 1
            super().__init__({value: F(1)})
        elif isinstance(value, dict):
            super().__init__({a: b for a, b in value.items() if b})
        else:
            assert isinstance(value, (int, F))
            super().__init__({"": F(value)} if value else {})

    def __add__(self, other):
        x = dict(self)
        for a, b in Poly(other).items():
            x[a] = x.get(a, 0) + b
        return Poly(x)

    __radd__ = __add__

    def __mul__(self, other):
        x = {}
        for a, b in self.items():
            for c, d in Poly(other).items():
                e = "".join(sorted(a+c))
                assert len(e) <= 2
                x[e] = x.get(e, 0) + b*d
        return Poly(x)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return -self + other

    def __truediv__(self, other):
        return self * F(1, other)


# Each region is an intersection of closed half-planes A h + B d <= C.
axis = {"h": (1, 0), "d": (0, 1), "v": (1, -1), "w": (1, 1), "y": (0, 2)}
h, d, s, m, l, n, t, u, a, b = map(Poly, "hdsmlNtuab")
point = {key: i*h+j*d for key, (i, j) in axis.items()}


def box(halfplanes):
    vertices = set()
    for (i, j, k), (p, q, r) in combinations(halfplanes, 2):
        det = i*q-p*j
        if det == 0:
            continue
        x = F(k*q-j*r, det)
        y = F(i*r-k*p, det)
        if all(r*x+s*y <= c for r, s, c in halfplanes):
            vertices.add((x, y))
    assert vertices
    bounds = {}
    for key, (i, j) in axis.items():
        values = [i*x+j*y for x, y in vertices]
        bounds[key] = (min(values), max(values))
    return bounds


# This lower profile is affine between consecutive multiples of 1/1536.
@lru_cache(None)
def lower(x):
    assert 0 <= x <= 1
    value = 0
    for k in range(8):
        x = min(x, 1-x)
        value += x/2**k
        x *= 2
    x = min(x, 1-x)
    return value + min(2*x, 1-x)/256


@lru_cache(None)
def check_line(slope, intercept, low, high):
    assert 0 <= low <= high <= 1
    start = -((-low*1536)//1)
    end = (high*1536)//1
    args = [low, high] + [F(k, 1536) for k in range(start, end+1)]
    assert all(slope*x+intercept <= lower(x) for x in args)


def verify(root, limits, leaf, lines, used, stats):
    region, branch = map(int, root)
    k = min(branch, 3)
    large = region == 2
    e = d if region == 0 else F(1, 2)-d
    y = s-d
    V = h*(1-h)
    z = F(1, 2)-h+m
    R = F(1, 4)-z
    bounds = box(limits)

    def line(key, index):
        slope, intercept = lines[index]
        assert type(slope) is int
        intercept = F(intercept)
        used.add(index)
        check_line(slope, intercept, *bounds[key])
        return slope*point[key]+intercept

    linear = {
        "one": Poly(1), "hmin": h-F(1, 4), "hmax": F(2, 3)-h,
        "d0": e, "d1": d-e, "d2": h-d, "d3": 1-h-d,
        "s0": s-F(1, 2), "s1": 2*(1-h)-s,
        "m": m, "l": l, "ml": m-l, "z": z, "R": R,
        "N": n, "Nu": F(1, 3)-n, "Nl": n+1-2*h+m+l,
        "tl": t+F(1, 2), "tu": z-t, "tv": R-t, "ul": u+F(1, 2),
        "uv": l+(h-d)/2-u, "um": m-u, "joint": d-t-u,
        "sa": y-k*e, "a": a, "az": z-a, "ar": R-(2**(k+1)-1)*a,
    }
    if not large:
        linear["s2"] = s-2*d
    if k < 3:
        linear.update(sb=(k+1)*e-y, b=b, bz=z-b, br=R-(2**(k+2)-1)*b, ab=a-b)
    elif large:
        linear["sbonus"] = F(3, 4)-s if branch == 3 else s-F(3, 4)
    for key in "hdvw":
        left, right = bounds[key]
        linear[key+"l"] = point[key]-left
        linear[key+"u"] = right-point[key]

    def factor(label):
        if label in linear:
            return linear[label]
        if label[0] == "h":
            return s-line("h", label[1:])
        assert label[0] == "s"
        i, j = label[1:].split("_")
        return s-d-(line("v", i)+line("w", j))/2

    def energy(label):
        if label == "e":
            return Poly(0)
        if label == "f":
            return (s-3*V+d*d)/4
        if label == "g":
            return s/2+d*d-2*V
        assert label.startswith("y")
        return line("y", label[1:])/8+d*d-d/2

    # Bounds for the weighted sums of A and U.
    if k == 3:
        regular = (d-e)*t+(s-d+e)*a
        coefficient = y/7
    else:
        f, g = (k+1)*e-y, y-k*e
        regular = (d-e)*t+(k+1)*a*f+(k+2)*b*g
        coefficient = k*f/(2**k-1)+(k+1)*g/(2**(k+1)-1)
    first = {"r": regular}
    if large:
        first["c"] = d*t+y*((h-d)/2-t)+coefficient*(R-t)

    def margin(label):
        w = energy(label[2:])
        if label[1] == "m":
            second = d*u+y*l+e*(m-u)
        else:
            assert label[1] == "q" and large
            squares = w+2*V-s/2
            second = d*u+y*(F(3, 4)-d-2*u+3*l/2)-(squares-d*d)/2
        return w+(1-h)*(m+l+n)-first[label[0]]-second

    slack, terms = leaf
    residual = F(slack)
    assert residual >= 0 and terms
    score = Poly(0)
    count = 0
    for label, weight in terms.items():
        assert type(weight) is int and weight > 0
        if label.startswith("@"):
            count += 1
            score += weight*margin(label[1:])
        elif "*" in label:
            left, right = label.split("*")
            score -= weight*factor(left)*factor(right)
        elif label == "s4":
            score -= weight*(4*V-s)
        else:
            assert label.startswith("r")
            score -= weight*(s/2+d*s-2*V-energy(label[1:]))
    assert count or residual > 0
    assert score == Poly(residual), (root, bounds, score, residual)
    stats["leaves"] += 1
    stats["terms"] += len(terms)
    stats["zero"] += residual == 0
    stats["empty"] += count == 0


def main():
    cert = json.loads(Path(__file__).with_name("quarter.json").read_text(encoding="ascii"))
    lines, trees = cert["lines"], cert["trees"]
    used, stats = set(), Counter()

    def visit(root, node, limits):
        if len(node) == 2:
            verify(root, limits, node, lines, used, stats)
            return
        split, lo, hi = node
        i, j = axis[split[0]]
        c = F(split[1:])
        visit(root, lo, limits+[(i, j, c)])
        visit(root, hi, limits+[(-i, -j, -c)])

    cuts = [0, F(1, 4), F(1, 3), F(1, 2)]
    for i in range(3):
        # h >= 1/4, h <= 2/3, d <= h, d <= 1-h, and the selected d-range.
        limits = [(-1, 0, -F(1, 4)), (1, 0, F(2, 3)), (-1, 1, 0), (1, 1, 1),
                  (0, -1, -cuts[i]), (0, 1, cuts[i+1])]
        for j in range(1, 5 if i == 2 else 4):
            root = str(i)+str(j)
            before = stats["leaves"]
            visit(root, trees[root], limits)
            print(root, stats["leaves"]-before, "cells")
    assert len(trees) == 10 and used == set(lines)
    print(len(used), "lines checked on their intervals")
    print(stats["leaves"], "identities with", stats["terms"], "positive coefficients")
    print(stats["zero"], "zero constants and", stats["empty"], "infeasible cells")


if __name__ == "__main__":
    main()
