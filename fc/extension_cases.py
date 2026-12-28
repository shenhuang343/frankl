"""Reproduce the extension examples and test all clutters of minimum size three on up to five marks."""
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

base = Path(__file__).resolve().parent
ext = run_path(str(base / "extension.py"))
verify = run_path(str(base / "check_extension.py"))["check"]
component = run_path(str(base / "components.py"))["solve"]
global_test = run_path(str(base / "solve.py"))["solve"]
require = ext["require"]


def test(data, proof, coarse=False, expand=False):
    w = ext["extension"](data, proof, coarse)
    n = data["n"]
    if coarse:
        v = [min(2**(n-1)-1, 2**len(data["rows"])-2)]*n
    else:
        v = ext["balances"](ext["closure"](data), n)
    c, b = ext["settle"](v, ext["matrix"](data, proof), reverse=True)
    require(c == w["copies"] and (coarse or b == w["balances"]))
    tags = set()
    counts = [0]*n
    for i, tag, threshold in ext["chunks"](w):
        require(tag < 1 << w["tag_bits"] and tag.bit_count() == w["level"])
        require(tag not in tags and 0 <= threshold < 1 << w["bits"])
        tags.add(tag)
        counts[i] += (1 << w["bits"])-threshold
    require(counts == c and len(tags) == w["tags"])
    return w, verify(data, proof, w, expand)


def inputs(name):
    def get(suffix):
        return json.loads((base / "examples" / (name+suffix+".json")).read_text())
    return get(""), get(".blocks"), get(".extension")


for name in ("six", "pulaj", "hundred", "strict"):
    data, proof, ref = inputs(name)
    small = data["n"] < 10
    w, result = test(data, proof, not small, small)
    require(w == ref)
    print(name, *result)
    if small:
        both, _ = test(data, global_test(data))
        require(both == w)
    for key in ("tags", "level", "extra", "full_traces", "copies", "base"):
        failed = w.copy()
        if key == "copies":
            failed[key] = [0]*data["n"]
        elif key == "level":
            failed[key] = 0
        elif key == "base":
            failed[key] = "unsupported"
        else:
            failed[key] += 1
        try:
            verify(data, proof, failed)
        except ValueError:
            continue
        raise RuntimeError("accepted modified report")


def clutters(rows):
    if not rows:
        yield []
        return
    head, tail = rows[0], rows[1:]
    yield from clutters(tail)
    for rest in clutters([r for r in tail if not set(head) <= set(r)]):
        yield [list(head)]+rest


for n in range(1, 6):
    options = [e for k in range(3, n+1) for e in combinations(range(1, n+1), k)]
    total = negative = expanded = 0
    largest = 0
    for rows in clutters(options):
        total += 1
        data = {"n": n, "rows": rows}
        proof = component(data)
        if proof["kind"] != "non-FC":
            require(ext["blocks"](data, proof)[0] == "FC")
            continue
        negative += 1
        w, _ = test(data, proof)
        largest = max(largest, w["extra"])
        if w["size"] <= 20000:
            verify(data, proof, w, True)
            expanded += 1
        test(data, proof, True)
        test(data, global_test(data))
    print("clutters", n, total, "negative", negative, "expanded", expanded, "max extra", largest)
