"""Exact Frankl-completeness solver on the connected blocks of each link."""
import argparse
import json
from math import prod
from pathlib import Path
from runpy import run_path
import sys

core = run_path(str(Path(__file__).resolve().with_name("solve.py")))
Face = core["Face"]
ensure = core["ensure"]


def bits(x):
    while x:
        yield (x & -x).bit_length()-1
        x &= x-1


def split(link):
    # Partition the minimal members of a link by chains of intersections.
    left = {x for x in link if not any(x != y and x & y == y for y in link)}
    parts = []
    while left:
        edges = [min(left)]
        left.remove(edges[0])
        for e in edges:
            more = sorted(y for y in left if y & e)
            edges.extend(more)
            left.difference_update(more)
        mask = 0
        for x in edges:
            mask |= x
        parts.append((list(bits(mask)), edges))
    return sorted(parts)


class Block:
    def __init__(self, labels, edges):
        self.labels = labels
        size = len(labels)
        renumber = {j: 1 << k for k, j in enumerate(labels)}
        local = [(1 << size)+sum(renumber[j] for j in bits(x)) for x in edges]
        self.face = Face(size+1, local, size)
        self.initial = tuple(2*sum((x >> j) & 1 for x in self.face.nodes)-len(self.face.nodes)
                             for j in range(size))+(-len(self.face.nodes),)
        self.roots = [x for x in self.face.nodes if
                      all(x ^ (1 << j) not in self.face.index for j in bits(x))]

    def minimum(self, weights):
        local = [weights[i] for i in self.labels]
        vec, roots = self.initial, self.roots
        # Begin with all allowed vertices. A strict cut improves the ratio
        # and has fewer vertices. At termination the flow proves optimality.
        while True:
            count = -vec[-1]
            total = sum(x*y for x, y in zip(local, vec))
            ensure(count > 0 and total >= 0)
            new, out = self.face.cut([x*count for x in local]+[total])
            if new is None:
                return vec, roots, out
            ensure(0 < -new[-1] < count)
            vec, roots = new, out


def probe(n, blocks, i, w):
    if w[i] == 0:
        return None, None
    sol = [block.minimum(w) for block in blocks]
    scale = prod(-vec[-1] for vec, _, _ in sol)
    row = [0]*n
    row[i] = -scale
    info = []
    for block, (vec, roots, flow) in zip(blocks, sol):
        for j, a in zip(block.labels, vec):
            row[j] = a*(scale//(-vec[-1]))
        info.append({"labels": [j+1 for j in block.labels], "minima": roots, "flow": flow})
    bad = sum(x*y for x, y in zip(row, w)) < 0
    return tuple(row) if bad else None, info


def solve(data):
    n, masks = core["prescribe"](data)
    links = [set() for _ in range(n)]
    for x in masks:
        for i in bits(x):
            links[i].add(x ^ (1 << i))
    if any(0 in a for a in links):
        i = next(j for j, a in enumerate(links) if 0 in a)
        return {"kind": "FC", "weights": [int(i == j) for j in range(n)], "blocks": [None]*n}
    blocks = [[] for _ in range(n)]
    for i in range(n):
        blocks[i] = [Block(points, edges) for points, edges in split(links[i])]
    rows = []
    # Cheap candidate vectors can settle regular and nearly regular inputs.
    starters = [[max(1, len(a)) for a in links], [1]*n]
    while True:
        w, t = (starters.pop(), 0) if starters else core["optimize"](n, rows)
        checks = [probe(n, bs, i, w) for i, bs in enumerate(blocks)]
        info = [item for _, item in checks]
        new = [row for row, _ in checks if row is not None]
        if t < 0 or len(new) == n:
            ensure(len(new) == n)
            for part in info:
                for block in part:
                    del block["flow"]
            return {"kind": "non-FC", "weights": w, "blocks": info}
        if not new:
            return {"kind": "FC", "weights": w, "blocks": info}
        rows.extend(row for row in new if row not in rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    cert = solve(json.loads(parser.parse_args().input.read_text()))
    json.dump(cert, sys.stdout, separators=(",", ":"))
    print()
