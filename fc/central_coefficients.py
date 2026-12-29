"""Expand the incidence and switching polynomials in two indeterminates."""

from collections import defaultdict
from fractions import Fraction as Q


def check(ok):
    if not ok:
        raise ArithmeticError("coefficient check failed")


def terms(x):
    if isinstance(x, Poly):
        return x.items()
    return [((0, 0), Q(x))]


class Poly(dict):
    def __init__(self, values):
        clean = {i: Q(v) for i, v in values.items() if v}
        super().__init__(clean)

    def __add__(self, other):
        result = defaultdict(Q, self)
        for i, v in terms(other):
            result[i] += v
        return Poly(result)

    __radd__ = __add__

    def __mul__(self, other):
        result = defaultdict(Q)
        for (i, j), v in self.items():
            for (k, m), w in terms(other):
                result[i+k, j+m] += v*w
        return Poly(result)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self+other*(-1)

    def __rsub__(self, other):
        return other+self*(-1)


def data(h, u):
    k = 2*h+1
    A = h*(2*u+1)
    D = k*A
    F = (k+1)*A
    a = k*u+h
    l = (A-1)*Q(1, 2)
    J = 4*k*A*A-1
    P, R = 2*D+h+1, 2*D-h-1
    nodes = [(F+h-1)*P, (h+1)*(2*A+1)*R,
             (F-h+1)*R, (h+1)*(2*A-1)*P]
    edges = [(h+1)*(A*(2*u+3)-u-1)*P,
             (h*(h+1)*(4*u*u-1)-h*(u+1)+u-1)*R,
             (h+1)*(h*(2*u-1)*(2*u+1)+u)*R,
             (h*(h+1)*(2*u+1)*(2*u+3)+h*u-u-2)*P]
    check(sum(nodes) == 4*(h+1)*J)
    check(sum(edges) == 2*((h+1)*(2*u+1)*J-2*h*A))
    table = []
    b = (F+1)*(F+h-1)
    f = h*(2*(h+1)*(2*u+1)-1)
    c = (-1)*k*f-2*h*(h+1)
    for i, n in enumerate(nodes):
        s, z = divmod(i, 2)
        d, t, w = a+s, l+(u+1)*s+z, l+s+(u+s)*z
        y = ((h+1)*Q(1, 2)-s*(1-z))*edges[1]
        table.append([(d-t)*n-y, y, (t-w)*n+y, w*n-y])
        check(d*(b+c*s-k*z)+(f+2*h*s)*t+w == a*b+l*(f+1))
        check(k*(b+f*s+z)+(c+2*h*s)*(h+s)-k*(h+z) == (h+1)*(h+1)*J)
        check(4*(a*b+l*(f+1)) == (h+1)*sum(edges))
        check(sum(table[i]) == n*d)
        check(table[i][2]+table[i][3] == n*t)
        check(table[i][1]+table[i][3] == n*w)
    for i, m in enumerate(edges):
        j, o = divmod(i, 2)
        check(sum(row[i] for row in table) == k*m)
        check(table[2][i]+table[3][i] == (h+j)*m)
        check(table[1][i]+table[3][i] == (h+o)*m)
    L = 2*(k-1)*(a+1)*(1+(k-1)*(a+1))
    return nodes, edges, [v for row in table for v in row], 4*(h+1)*L


def report(label, polys, m, n):
    indices = {(i, j) for i in range(m+1) for j in range(n+1)}
    for p in polys:
        check(set(p) == indices)
        check(all(c > 0 for c in p.values()))
    print(label, len(polys), len(indices), min(min(p.values()) for p in polys))


if __name__ == "__main__":
    H, V = Poly({(1, 0): 1}), Poly({(0, 1): 1})
    print("group, polynomial count, coefficients per polynomial, least coefficient")
    N, M, T, _ = data(H+3, V+1)
    report("nodes", N, 4, 2)
    report("edges", M, 4, 3)
    report("incidences", T, 5, 3)
    _, _, T, cost = data(H+9, V+766)
    report("switching", [t-cost for t in T], 5, 3)
