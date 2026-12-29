"""Two seventeen-column witnesses preserving the exact internal families.

AI research draft without independent human peer review.
The constants are counts of nested tests, not solver output trusted at runtime.
"""
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
checker = run_path(str(folder / "check_bias.py"))
require = checker["require"]

# For each column, enter a list of (row mask, number of final levels).
# The least significant bit is column 1.
CASES = {
    "pulaj": (
        [21, 2, 61, 61, 17, 22, 44],
        [[], [(62, 1)], [], [(62, 2), (60, 2), (30, 2)], [(63, 1)], [(108, 3)], []],
        44403,
    ),
    "six": (
        [31, 31, 47, 17, 47, 36, 15],
        [[(23, 5)], [(94, 1), (47, 2)], [(109, 1)], [(110, 1)], [(93, 1)], [], []],
        43371,
    ),
}


def witness(name):
    def read(suffix):
        return json.loads((folder / "examples" / (name+suffix+".json")).read_text())

    data, proof = read(""), read(".blocks")
    require(checker["old"]["block_check"](data, proof)[0] == "non-FC")
    require(data["n"] == 7)
    base = checker["core"](data, False)
    tests = checker["tests"](7, proof)
    counts, additions, size = CASES[name]
    family = set(base)
    tags = iter(sum(1 << j for j in t) for t in combinations(range(5), 3))
    for i, (count, pairs, original) in enumerate(zip(counts, additions, tests)):
        blocks = (count+31)//32
        previous = set(original)
        require(base <= previous)
        for x, length in pairs:
            require(0 <= x < 128 and x not in original and x >> i & 1)
            require(0 < length <= count)
        for block in range(blocks):
            tag = next(tags)
            for y in range(32):
                step = count-(blocks-block)*32+y+1
                if step <= 0:
                    continue
                test = set(original) | {x for x, k in pairs if step > count-k}
                require(previous <= test)
                require(all(x | z in test for x, z in combinations(test, 2)))
                previous = test
                family.update(x | (tag << 7) | (y << 12) for x in test)
    require(next(tags, None) is None)
    for tag in range(32):
        if tag.bit_count() > 3:
            family.update(x | (tag << 7) | (y << 12) for x in range(128) for y in range(32))
    require(len(family) == size and max(family) == (1 << 17)-1)
    require({x for x in family if x < 128} == base)
    return base, family


if __name__ == "__main__":
    for key in CASES:
        base, family = witness(key)
        count = checker["old"]["rebuild"](family)
        deg = [sum(x >> j & 1 for x in family) for j in range(17)]
        require(all(2*k+1 == len(family) for k in deg[:7]))
        require(all(2*k > len(family) for k in deg[7:]))
        print(key, "internal", len(base), "total", len(family), "generators", count)
        print("counts", *deg)
