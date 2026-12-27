"""Only four density tables are needed for the thirteen-column proof."""
from fractions import Fraction as F
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O.")
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "density"))
from check_sections import ROOT, check, load_and_check

PARAMS = [("P", "4/3", ".0335"), ("Q", "1/3", ".01"),
          ("U", 1, ".0237"), ("B", 2, ".089")]


def ceiling(n):
    # Work with signs and row scores multiplied by 2^n.
    front = sum(2**(n-s)*F(q) for s, (_, _, q) in enumerate(PARAMS, 1))
    tail = sum((s-4)*(2**(n-s)//3) for s in range(5, n-1))
    return (front+tail+n-(n-F(7, 6)))*F(6, 7)


def main():
    leaves = sum(load_and_check(ROOT/"sections"/(name+".json"),
                                (a, 0, "1/3", 0, q)) for name, a, q in PARAMS)
    print("Density leaves", leaves)
    pairs = 0
    for n in range(1, 14):
        upper = 2**n if n < 7 else ceiling(n)
        odd = 2*((upper-1)//2)+1
        sizes = range(12*n+3, odd+1, 2)
        print(n, "upper", upper, "odd upper", odd, "remaining", len(sizes))
        for m in sizes:
            check(12 <= n <= 13 and 147 <= m <= 465)
            pairs += 1
    check(pairs == 195)
    print("Candidate pairs", pairs)


if __name__ == "__main__":
    main()
