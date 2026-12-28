"""Realize a negative FC certificate with a finite set of new points."""
import argparse
from collections import deque
from itertools import combinations
import json
from math import comb, prod
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
verify = run_path(str(folder / "verify.py"))["check"]
blocks = run_path(str(folder / "check_blocks.py"))["check"]


def require(test):
    if not test:
        raise ValueError("invalid negative test or extension")


def mask(row):
    return sum(1 << (j-1) for j in row)


def closure(data):
    family = {0}
    for row in data["rows"]:
        u = mask(row)
        family |= {x | u for x in family}
    return family


def event(size, roots):
    return [x for x in range(1 << size) if any(x & u == u for u in roots)]


def matrix(data, proof):
    """Sparse b(H_i) with zero-based indices. Check the input certificate first."""
    n = data["n"]
    if "blocks" in proof:
        require(blocks(data, proof)[0] == "non-FC")
        parts = proof["blocks"]
    else:
        require(verify(data, proof)[0] == "non-FC")
        parts = []
        for i, roots in enumerate(proof["minima"]):
            labels = [j+1 for j in range(n) if j != i]
            roots = [(x & ((1 << i)-1)) | ((x >> (i+1)) << i) for x in roots]
            parts.append([{"labels": labels, "minima": roots}])
    rows = []
    for i, part in enumerate(parts):
        pieces = [(blk["labels"], event(len(blk["labels"]), blk["minima"]))
                  for blk in part]
        free = n-1-sum(len(labels) for labels, _ in pieces)
        size = (1 << free)*prod(len(a) for _, a in pieces)
        row = {i: -size}
        for labels, a in pieces:
            for j, v in enumerate(labels):
                t = 2*sum((x >> j) & 1 for x in a)-len(a)
                require(t >= 0)
                if t:
                    row[v-1] = t*(size//len(a))
        rows.append(row)
    return rows


def balances(family, n):
    return [2*sum((x >> j) & 1 for x in family)-len(family) for j in range(n)]


def settle(initial, rows, reverse=False):
    """Least counts for strict negativity. Batch consecutive moves at a single mark."""
    debt = initial.copy()
    n = len(rows)
    times = [0]*n
    todo = deque(i for i in range(n) if debt[i] >= 0)
    if reverse:
        todo.reverse()
    while todo:
        i = todo.popleft()
        require(debt[i] >= 0 and rows[i][i] < 0)
        count = 1+debt[i]//(-rows[i][i])
        times[i] += count
        for j, t in rows[i].items():
            old = debt[j]
            debt[j] += count*t
            if old < 0 <= debt[j]:
                todo.append(j)
    require(max(debt) < 0)
    return times, debt


def tag_shape(t):
    if not t:
        return 0, 0
    s = 1
    while comb(s, (s+1)//2) < t:
        s += 1
    return s, (s+1)//2


def plan(times):
    """Minimize extra points, then the number of fully padded trace classes."""
    def choices():
        for b in range(max(0, max(times)-1).bit_length()+1):
            t = sum((c+(1 << b)-1) >> b for c in times)
            s, r = tag_shape(t)
            # At height r the unused tags are empty. Use the upper middle level.
            heavy = sum(comb(s, k) for k in range(r+1, s+1))
            yield b+s, heavy << b, b, s, r, t
    return min(choices())


def extension(data, proof, coarse=False):
    rows = matrix(data, proof)
    n = data["n"]
    if coarse:
        upper = min((1 << (n-1))-1, (1 << len(data["rows"]))-2)
        initial = [upper]*n
    else:
        family = closure(data)
        initial = balances(family, n)
    times, final = settle(initial, rows)
    extra, full, b, s, r, t = plan(times)
    report = {"base": "upper bound" if coarse else "exact", "copies": times,
              "bits": b, "tag_bits": s, "level": r, "tags": t, "extra": extra,
              "full_traces": full}
    if not coarse:
        report["size"] = (len(family)+(full << n)
                          +sum(c*((1 << n)+rows[i][i]) for i, c in enumerate(times)))
        report["balances"] = final
    return report


def chunks(report):
    """The code for each chunk is in the first s exterior positions."""
    s, r = report["tag_bits"], report["level"]
    tags = combinations(range(s), r)
    cap = 1 << report["bits"]
    for i, c in enumerate(report["copies"]):
        while c:
            m = min(c, cap)
            yield i, sum(1 << k for k in next(tags)), cap-m
            c -= m


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    p.add_argument("proof", type=Path)
    p.add_argument("--coarse", action="store_true", help="bound the base instead of enumerating it")
    a = p.parse_args()
    result = extension(json.loads(a.input.read_text()), json.loads(a.proof.read_text()), a.coarse)
    print(json.dumps(result, separators=(",", ":")))
