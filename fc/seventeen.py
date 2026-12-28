"""Construct a 17-point extension for the six quadruples. Check every generated union."""
from itertools import combinations


def require(v):
    if not v:
        raise ValueError("extension check failed")


def row(text):
    return sum(1 << (int(j)-1) for j in text)


def check_closure(family):
    """Maintain all unions of a growing list of generators."""
    require(0 in family)
    built = {0}
    generators = 0
    for x in sorted(family, key=lambda u: (u.bit_count(), u)):
        if x not in built:
            built.update({x | y for y in built})
            generators += 1
    require(built == family)
    return generators


def make():
    prescribed = [row(t) for t in "1245 1356 2356 3456 1237 1247".split()]
    lifted = prescribed + [row("356")]
    base = {0}
    for x in lifted:
        base.update({x | y for y in base})
    counts = (29, 29, 44, 16, 44, 34, 14)
    extras = ["136 1246", "", "", "1246 2345", "12567 2456", "", ""]
    family = base.copy()
    tags = iter(sum(1 << j for j in t) for t in combinations(range(5), 3))
    for i, (count, more) in enumerate(zip(counts, extras)):
        def face(rows):
            return {x for x in range(128)
                    if not (x >> i) & 1 or any(y >> i & 1 and x & y == y for y in rows)}
        small = face(lifted)
        big = face(lifted+[row(t) for t in more.split()])
        require(small <= big)
        print("mark", i+1, "copies", count, "sizes", len(small), len(big))
        while count:
            t = next(tags)
            length = min(count, 32)
            for u in range(32-length, 32):
                use = big if u == 31 and count <= 32 else small
                family.update((u << 12) | (t << 7) | x for x in use)
            count -= length
    require(next(tags, None) is None)
    for t in range(32):
        if t.bit_count() >= 4:
            family.update((u << 12) | (t << 7) | x for u in range(32) for x in range(128))
    require(all(x in family for x in prescribed))
    require(len(family) == 42201 and max(family) == (1 << 17)-1)
    return family


if __name__ == "__main__":
    family = make()
    deg = [sum(x >> i & 1 for x in family) for i in range(17)]
    print("rows", len(family), "generators", check_closure(family))
    print("frequencies", *deg)
    require(deg[:7] == [21100]*7 and all(2*d > len(family) for d in deg[7:]))
