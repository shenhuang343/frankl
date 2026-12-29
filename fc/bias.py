"""Prescribe every marked bias of a non-FC family, using integer tests.

AI research draft without independent human peer review.
The optional search changes only the sizes of the witnesses. The exact
construction from the uniform solution always supplies a candidate first.
"""
import argparse
from fractions import Fraction as F
from itertools import chain
import json
from math import ceil, floor, lcm
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
ext = run_path(str(folder / "extension.py"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def solve(rows, rhs):
    """Solve M^T X = rhs, with M = minus the supplied table of biases."""
    n = len(rows)
    a = [[F(-row.get(i, 0)) for row in rows] + [F(col[i]) for col in rhs]
         for i in range(n)]
    for i in range(n):
        p = next((j for j in range(i, n) if a[j][i]), None)
        require(p is not None, "singular matrix")
        a[i], a[p] = a[p], a[i]
        v = a[i][i]
        a[i] = [x/v for x in a[i]]
        for j, row in enumerate(a):
            if i != j and row[i]:
                a[j] = [x-row[i]*y for x, y in zip(row, a[i])]
    return [[row[n+j] for row in a] for j in range(len(rhs))]


def base_family(data, omit_empty):
    base = ext["closure"](data)
    if omit_empty:
        require([] not in data["rows"], "an empty row was prescribed")
        base.remove(0)
    return base


def signed_sum(rows, copies):
    n = len(rows)
    out = [0]*n
    for k, row in zip(copies, rows):
        for j, b in row.items():
            out[j] += k*b
    return out


def construct(n, base, rows, target, search=True):
    """Return counts for n tests, n singleton deletions and one empty deletion."""
    require(n >= 1 and len(rows) == n and len(target) == n, "dimension mismatch")
    require(all(type(x) is int for x in target), "integer targets required")
    require(len({x % 2 for x in target}) == 1, "all targets must have the same parity")
    require(all(x.bit_count() != 1 for x in base), "singleton in base")
    original = ext["balances"](base, n)
    gap = [x-y for x, y in zip(target, original)]
    direction, offset = solve(rows, [[1]*n, [-x for x in gap]])
    require(min(direction) > 0, "missing uniform decrease")
    D = lcm(*(x.denominator for x in direction))
    c = [int(x*D) for x in direction]
    require(signed_sum(rows, c) == [-D]*n, "incorrect inverse")
    volume = 1 << n

    def finish(seed, high=None):
        # The remaining requirements d_i all have the same parity.
        d = [x-y for x, y in zip(gap, signed_sum(rows, seed))]
        w = max(d) if high is None else high
        require(all(x <= w and (w-x) % 2 == 0 for x in d), "invalid common level")
        punctures = [(w-x)//2 for x in d]
        shift = w-sum(punctures)
        # If shift is negative, use the least number of uniform decreases.
        h = max(0, (-shift+D-1)//D)
        ones = shift+h*D
        counts = [x+h*y for x, y in zip(seed, c)]
        copies = counts+punctures+[ones]
        require(min(copies) >= 0, "negative copy count")
        changes = signed_sum(rows, counts)
        require(all(x == y+sum(punctures)+ones-2*t
                    for x, y, t in zip(gap, changes, punctures)), "wrong target")
        extra, full, b, s, r, t = ext["plan"](copies)
        size = len(base)+full*volume + (ones+sum(punctures))*(volume-1)
        size += sum(k*(volume+rows[i][i]) for i, k in enumerate(counts))
        return dict(copies=copies, bits=b, tag_bits=s, level=r, tags=t,
                    extra=extra, full_traces=full, size=size, target=target)

    def trials():
        # The proof uses the empty seed. Other seeds can reduce padding.
        upper = max(max(target), -(target[0] % 2))
        yield finish([0]*n, upper+len(base))
        if not search:
            return
        yield finish([0]*n)
        lo = max(0, ceil(max(-y/x for x, y in zip(direction, offset))))
        for k in chain(range(128), (1 << j for j in range(7, n+6))):
            y = [a+(lo+k)*b for a, b in zip(offset, direction)]
            for rounding in (floor, round, ceil):
                yield finish([rounding(x) for x in y])

    return min(trials(), key=lambda w: (w["extra"], w["size"], sum(w["copies"])))


def build(data, proof, target, omit_empty=False, search=True):
    rows = ext["matrix"](data, proof)
    base = base_family(data, omit_empty)
    report = construct(data["n"], base, rows, target, search)
    report["omit_empty"] = omit_empty
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--omit-empty", action="store_true", help="use only nonempty unions")
    p.add_argument("--direct", action="store_true", help="skip the size search")
    p.add_argument("--target", type=int, nargs="+", help="one integer per column, default all -1")
    a = p.parse_args()
    data = json.loads(a.input.read_text())
    proof = json.loads(a.proof.read_text())
    w = build(data, proof, a.target or [-1]*data["n"], a.omit_empty, not a.direct)
    print(json.dumps(w, separators=(",", ":")))
