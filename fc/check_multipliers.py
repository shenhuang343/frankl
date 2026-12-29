"""Independent finite checks of counts and semigroup arithmetic.

Run with python3 -IBS fc/check_multipliers.py. This is supplementary to Lean.
AI research draft without independent human peer review.
"""

from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from multipliers import decompose, describe


def check_arithmetic(r):
    gens = [2**(r - j)*3**j for j in range(r + 1)]
    bound = 4*3**r + 2**r
    attainable = bytearray(bound + 1)
    attainable[0] = 1
    for g in gens:
        for k in range(g, bound + 1):
            if attainable[k - g]:
                attainable[k] = 1
    last = -1
    for k, present in enumerate(attainable):
        co = decompose(k, r)
        assert (co is not None) == bool(present)
        if co is not None:
            assert all(x >= 0 for x in co) and all(x < 2 for x in co[1:])
            assert sum(g*x for g, x in zip(gens, co, strict=True)) == k
        else:
            last = k
    assert last + 1 == describe(0, r + 2, 0, 1)["conductor_after_division"]
    assert all(attainable[last + 1:last + 1 + 2**r])
    assert (last + 1) == 2*attainable.count(0)
    print(f"rank {r:2}   checked 0..{bound:<7}  largest gap {last:7}   gaps {attainable.count(0):6}")


def toggle_test(rows, pairs):
    for row in rows:
        for pair in pairs:
            if row | pair not in rows or row & ~pair not in rows:
                return False
    return all(x | y in rows for x in rows for y in rows)


def check_two_pairs():
    # Inspect every subfamily of the four-column cube without assuming a product.
    pairs = [3, 12]
    valid = []
    for code in range(1 << 16):
        rows = {x for x in range(16) if code & (1 << x)}
        if not toggle_test(rows, pairs):
            continue
        states = [{x & pair for x in rows} for pair in pairs]
        assert rows == {x | y for x, y in product(*states)}
        valid.append(rows)
    assert len(valid) == 17
    nested = [(a,b) for a in valid for b in valid if a <= b]
    for a,b in nested:
        assert decompose(len(b) - len(a), 1) is not None
    print(f"two pairs   65536 subfamilies   {len(valid)} closed under toggles and unions"
          f"   {len(nested)} nested choices")


def check_nested_counts(p):
    # Sizes of products from all nested local alphabets, including the empty lower set.
    size_pairs = {(0, 1), (1, 1)}
    for _ in range(p - 1):
        size_pairs = {(a*i, b*j) for a,b in size_pairs for i in (2,3,4) for j in range(i,5)}
    differences = {b-a for a,b in size_pairs}
    r = max(0, p-2)
    assert {2**(r-j)*3**j for j in range(r+1)} <= differences
    assert all(decompose(x, r) is not None for x in differences)
    return len(differences)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    check_two_pairs()
    print("distinct count differences, p = 1..14", [check_nested_counts(p) for p in range(1,15)])
    for rank in range(11):
        check_arithmetic(rank)
