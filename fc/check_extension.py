"""Recheck the sizes and marked balances of the coded FC extensions."""
import argparse
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
block_check = run_path(str(base / "check_blocks.py"))["check"]
global_check = run_path(str(base / "verify.py"))["check"]
rebuild = run_path(str(base / "seventeen.py"))["check_closure"]


def require(x):
    if not x:
        raise ValueError("invalid witness")


def natural(k):
    require(type(k) is int and k >= 0)
    return k


def local_count(n, i, proof):
    """Return the omitted proportion on one face and the conditional biases."""
    if "blocks" in proof:
        parts = [(b["labels"], b["minima"]) for b in proof["blocks"][i-1]]
    else:
        # Use original bit numbers for the global certificate.
        parts = [(list(range(1, n+1)), proof["minima"][i-1])]
    proportion = Fraction(1)
    bias = {i: Fraction(-1)}
    for order, roots in parts:
        def decode(mask):
            return {x for k, x in enumerate(order) if mask >> k & 1}

        required = [decode(x) for x in roots]
        labels = set(order)-{i}
        event = []
        for k in range(len(labels)+1):
            for u in combinations(labels, k):
                if any(x <= set(u) for x in required):
                    event.append(u)
        proportion *= Fraction(len(event), 2**len(labels))
        for j in labels:
            bias[j] = Fraction(2*sum(j in u for u in event), len(event))-1
    return proportion, bias


def test_rows(proof, i, n):
    """Use only for small cases. Work with literal sets of labels."""
    def hits(y):
        if "blocks" in proof:
            for blk in proof["blocks"][i-1]:
                if not any(all(v in y for j, v in enumerate(blk["labels"]) if r >> j & 1)
                           for r in blk["minima"]):
                    return False
            return True
        return any(all(j+1 in y for j in range(n) if r >> j & 1)
                   for r in proof["minima"][i-1])

    ground = set(range(1, n+1))
    return [x for x in range(1 << n)
            if x & (1 << (i-1)) == 0 or not hits({j for j in ground if not x >> (j-1) & 1})]


def expanded(data, proof, w, core):
    n = data["n"]
    s, b, r = w["tag_bits"], w["bits"], w["level"]
    tags = iter(combinations(range(s), r))
    slices = {}
    for i, count in enumerate(w["copies"], 1):
        test = test_rows(proof, i, n)
        for _ in range((count+2**b-1)//2**b):
            key = sum(2**j for j in next(tags))
            length = min(2**b, count)
            slices[key] = test, length
            count -= length
    full = list(range(2**n))
    family = set(core)
    for z in range(2**(b+s)):
        y, t = divmod(z, 2**s)
        if t.bit_count() > r:
            region = full
        elif t in slices:
            test, length = slices[t]
            region = test if y >= 2**b-length else []
        else:
            continue
        family.update(x+z*(1 << n) for x in region)
    require(len(family) == w["size"])
    freq = [sum((u >> j) & 1 for u in family) for j in range(n)]
    require([2*d-len(family) for d in freq] == w["balances"])
    return rebuild(family)


def check(data, proof, w, expand=False):
    verify = block_check if "blocks" in proof else global_check
    require(verify(data, proof)[0] == "non-FC")
    n = data["n"]
    require(w["base"] in ("exact", "upper bound"))
    exact = w["base"] == "exact"
    if exact:
        core = {0}
        for row in data["rows"]:
            v = sum(2**(j-1) for j in row)
            core |= {u | v for u in core}
        size = len(core)
        total = [sum(1 if x >> j & 1 else -1 for x in core) for j in range(n)]
    else:
        # The empty set is present. At most 2^(n-1) rows use a given mark.
        bound = min(2**(n-1)-1, 2**len(data["rows"])-2)
        total = [bound]*n
    c = [natural(x) for x in w["copies"]]
    require(len(c) == n)
    for i, count in enumerate(c, 1):
        proportion, bias = local_count(n, i, proof)
        mass = proportion*(2**(n-1))
        require(mass.denominator == 1)
        if exact:
            size += count*(2**n-mass)
        for j, rate in bias.items():
            term = mass*rate
            require(term.denominator == 1)
            total[j-1] += count*term.numerator
    require(max(total) < 0)
    b, s, r = (natural(w[key]) for key in ("bits", "tag_bits", "level"))
    require(natural(w["extra"]) == s+b)
    chunks = sum((a+2**b-1)//2**b for a in c)
    require(natural(w["tags"]) == chunks <= comb(s, r))
    require((1 <= r <= s) if chunks else (s == b == r == 0))
    padded = (2**s-sum(comb(s, k) for k in range(r+1)))*2**b
    require(natural(w["full_traces"]) == padded)
    if exact:
        require(natural(w["size"]) == size+2**n*padded)
        require(all(type(t) is int for t in w["balances"]) and total == w["balances"])
    else:
        require("size" not in w and "balances" not in w)
    result = [n, s+b, sum(c), max(c), w["base"]]
    if exact:
        result += [w["size"], max(total)]
    if expand:
        require(exact)
        result.append(expanded(data, proof, w, core))
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("input", "proof", "extension"):
        p.add_argument(name, type=Path)
    p.add_argument("--expand", action="store_true", help="materialize a small exact extension")
    a = p.parse_args()
    print(*check(*(json.loads(path.read_text()) for path in (a.input, a.proof, a.extension)),
                 expand=a.expand))
