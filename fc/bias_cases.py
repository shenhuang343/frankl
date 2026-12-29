"""Finite signed-bias checks, independent of the formal arithmetic.

AI research draft without independent human peer review.
"""
from itertools import chain, product
import json
from math import comb, isqrt
from pathlib import Path
from runpy import run_path

folder = Path(__file__).resolve().parent
alg = run_path(str(folder / "bias.py"))
chk = run_path(str(folder / "check_bias.py"))
small = run_path(str(folder / "check_atoms.py"))
require = chk["require"]


def expect_error(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError("bad test accepted")


def small_cases(n):
    families = totals = actual = maximum = 0
    for g in small["inventory"](n)[0]:
        if small["weight"](n, g, False) is not None:
            continue
        P = small["family"](n, g)
        families += 1
        tests = [{x for x in range(1 << n) if not bit & x or
                  any(bit & y and y & x == y for y in P)}
                 for bit in small["columns"](n)]
        layers = chk["all_layers"](n, tests)
        chk["check_layers"](n, P, layers)
        rows = [dict(enumerate(small["marks"](n, x))) for x in tests]
        vectors = [[chk["mark"](x, i) for i in range(n)] for x in layers]
        sizes = list(map(len, layers))
        for z in chain(product((-3, -1, 1, 3), repeat=n), product((-2, 0, 2), repeat=n)):
            w = alg["construct"](n, P, rows, list(z), search=False)
            totals += 1
            chk["check_sum"](n, P, vectors, sizes, w)
            maximum = max(maximum, w["extra"])
            a = 0 if z == (-1,)*n else (max(map(abs, z)) + (1 << (n-1))-1) >> (n-1)
            m = isqrt(n-1)+1
            ceiling = n*(a+1)*m << ((n-1)**2)
            require(max(w["copies"]) <= ceiling)
            if z == (-1,)*n or z == tuple((-2, 0, 2)[i % 3] for i in range(n)):
                chk["rebuild"](n, P, layers, w)
                actual += 1
        if n > 1:
            expect_error(alg["construct"], n, P, rows, [0]*(n-1)+[1])
    print(n, families, totals, actual, maximum)
    return families, totals, actual


def examples():
    for name in ("pulaj", "six"):
        def read(suffix):
            return json.loads((folder / "examples" / (name+suffix+".json")).read_text())

        data, proof = read(""), read(".blocks")
        for direct, omit, z in ((True, False, [-1]*7), (False, False, [-1]*7),
                                (False, True, [-3, 1, 5, -7, 3, -5, 7])):
            w = alg["build"](data, proof, z, omit, not direct)
            if not direct and not omit:
                require(w == read(".bias"))
            print(name, "direct" if direct else "search", "no-empty" if omit else "with-empty",
                  *chk["check"](data, proof, w))
            for key, val in (("target", [z[0]+2]+z[1:]), ("size", w["size"]+2),
                             ("copies", [w["copies"][0]+1]+w["copies"][1:]),
                             ("extra", w["extra"]+1), ("level", 0)):
                expect_error(chk["check"], data, proof, dict(w, **{key: val}))
        if name == "pulaj":
            proof = read(".cert")
            require(read(".bias") == alg["build"](data, proof, [-1]*7))
            require(chk["check"](data, proof, read(".bias"))[3] == 187337)
    for n in range(1, 1025):
        m = isqrt(n-1)+1
        b = (n*m-1).bit_length()
        s = 1
        while comb(s, s//2) < 2*n+1:
            s += 1
        total = n+(n-1)**2+b+s
        require(total <= n*n+(1 if n >= 13 else 6))
    print("Integer size bounds checked for n = 1 through 1024")


if __name__ == "__main__":
    print("n nonFC targets expanded largest-extra")
    results = [small_cases(n) for n in range(1, 5)]
    print("total", *(sum(k) for k in zip(*results)))
    print("example method base n internal extra rows")
    examples()
