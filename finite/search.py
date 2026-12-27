"""Optional witness discovery, never called by verify.py.

Run python3 finite/search.py to create a new candidate in the current directory.
LP solutions can vary across platforms. A candidate is saved only after it passes
the exact checker. Tested with Python 3.12, NumPy 2.3.5 and SciPy 1.17.0.
"""
from itertools import combinations_with_replacement
import json
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

import verify


def linear_program(region):
    k, left, right = region
    m = 1 << k
    pairs = list(combinations_with_replacement(range(m), 2))
    i, j = np.array(pairs).T
    # One column per unordered input pair. Its weight includes both orders.
    b = [verify.features(k, left/10000, right/10000, x) for x in range(m)]
    C = sp.csr_matrix(np.array([
        list(verify.charges(k, x, y, b[x], b[y])) for x, y in pairs
    ], dtype=float))
    P = sp.coo_matrix((np.full(2 * len(i), .5),
                       (np.tile(np.arange(len(i)), 2), np.r_[i, j])),
                      shape=(len(i), m)).tocsr()
    Q = sp.coo_matrix((np.ones(len(i)), (np.arange(len(i)), i | j)),
                      shape=(len(i), m)).tocsr()
    beta = float(verify.BETA)
    # Variables are the nonnegative coefficients, f, g, two exponential
    # epigraphs and one lower bound to maximize.
    R = sp.hstack([C, -beta*Q, -.5*(P+Q), beta*P, P, np.ones((len(i), 1))],
                  format="csr")
    rows = []
    for x in range(m):
        for a in range(k):
            if x & (1 << a):
                continue
            y = x + (1 << a)
            r = np.zeros(m)
            r[x], r[y] = 1, -1
            rows.append(r)
            for bit in range(a):
                if x & (1 << bit):
                    continue
                r = np.zeros(m)
                r[x], r[y] = 1, -1
                r[x + (1 << bit)], r[y + (1 << bit)] = -1, 1
                rows.append(r)
    F = sp.hstack([sp.csr_matrix((len(rows), C.shape[1]+m)), np.vstack(rows),
                   sp.csr_matrix((len(rows), 2*m+1))])
    R = sp.vstack([R, F], format="csr")
    return R, np.zeros(R.shape[0]), C.shape[1], len(i)


def solve(region):
    k, _, _ = region
    m = 1 << k
    R, h, n, pairs = linear_program(region)
    objective = np.zeros(n + 4*m + 1)
    objective[-1] = -1
    bounds = [(0, None)]*n + [(-4, 2)]*(2*m) + [(-1, 9)]*(2*m) + [(None, None)]
    grid = [np.full(2*m, x) for x in [-4, -2, -1, 0, 1, 2]]
    best = -np.inf
    for _ in range(20):
        for point in grid:
            slope = np.exp(point)
            tangent = sp.hstack([sp.csr_matrix((2*m, n)), sp.diags(slope),
                                 -sp.eye(2*m), sp.csr_matrix((2*m, 1))])
            R = sp.vstack([R, tangent], format="csr")
            h = np.r_[h, 1 + slope*(point-1)]
        solution = linprog(objective, R, h, bounds=bounds, method="highs")
        if not solution.success:
            raise ArithmeticError(solution.message)
        z = solution.x.copy()
        logs = z[n:n+2*m]
        z[n+2*m:-1] = np.expm1(logs)
        z[-1] = 0
        value = -(R[:pairs] @ z).max()
        if value > best:
            best, witness = value, z
        if -solution.fun - best < 1e-5:
            break
        grid = [logs]
    values = np.rint(witness * verify.UNIT).astype(int).tolist()
    g = values[n+m:n+2*m]
    # Add a small, increasing, strictly submodular function to allow rounding.
    for x in range(m):
        s = x.bit_count()
        g[x] += 1000*s*(2*k-s)
    return dict(region=list(region), f=values[n:n+m], g=g,
                coefficients=[max(0, c) for c in values[:n]])


if __name__ == "__main__":
    records = [solve(region) for region in verify.REGIONS]
    verify.verify(records)
    outfile = Path("candidate.json")
    outfile.write_text(json.dumps(records, separators=(",", ":")) + "\n",
                       encoding="utf-8")
    print(f"Wrote {outfile}")
