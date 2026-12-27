"""Independent upper charges, relabeling classes and witness counts. Write ASCII."""
from itertools import combinations
from collections import Counter
import importlib.util
from pathlib import Path
from functools import lru_cache

spec = importlib.util.spec_from_file_location("replay", Path(__file__).with_name("replay.py"))
v = importlib.util.module_from_spec(spec)
spec.loader.exec_module(v)
S = 1 << 16

def floor_and_ceiling(t):
    x = t**S
    a = x.bit_length()-1
    b = a+int(x != 1 << a)
    v.demand(1 << a <= x <= 1 << b, "log")
    return t*a, t*b

logs = [(0, 0)] + [floor_and_ceiling(x) for x in range(1, 257)]
for lo, hi in logs:
    print(lo, hi)

def witnesses(rows):
    edges = [(frozenset((x, y)), x | y)
             for x, y in combinations(rows, 2) if x | y not in rows]
    if not edges:
        return 0
    return 1 + int(any(z != w and s.isdisjoint(t)
                       for (s, z), (t, w) in combinations(edges, 2)))

@lru_cache(None)
def sorted_orders(misses):
    return [order for order in v.reads
            if tuple(misses[b.bit_length()-1] for b in order) == tuple(sorted(misses))]

def upper(rows, k):
    if k:
        m = tuple(sum(not x & b for x in rows) for b in v.bits)
        orders = sorted_orders(m)
    else:
        orders = []
        _, _, total = v.candidates(rows, orders)
        if all(x < 8 for x in rows):
            v.demand(len(orders) == total, "three-point order rejected")
    bounds = {}
    def proj(s):
        if s not in bounds:
            h = Counter(x & s for x in rows)
            bounds[s] = tuple(sum(logs[t][j] for t in h.values()) for j in (0, 1))
        return bounds[s]
    nums = dict.fromkeys(v.bits, 0)
    for order in orders:
        prefix = 0
        for b in order:
            nums[b] += proj(prefix)[1]-proj(prefix+b)[0]
            prefix += b
    return tuple(-(-nums[b]//len(orders)) for b in v.bits)

# Generate whole orbits from the least incidence code. Recompute orbit
# images of the charges also under the stabilizer as a consistency test.
images = {}
for mask in range(1, 65536):
    if mask not in images:
        rows = tuple(x for x in range(16) if (1 << x) & mask)
        k = witnesses(rows)
        w = upper(rows, k)
        for rename in v.rename:
            bit_order = [rename[a] for a in v.bits]
            result = tuple(w[bit_order.index(b)] for b in v.bits)
            code = v.code(rename[x] for x in rows)
            data = (mask, k, *result)
            v.demand(images.setdefault(code, data) == data, "conflicting images")
    print(mask, *images[mask])
v.demand(len(images) == 65535, "missing law")
