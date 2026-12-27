"""Replay the 1/17 theorem, including the small cubes and the five cases."""
from fractions import Fraction as Q
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_sections import EDGES, ROOT, check, load_and_check

# (score parameter, left shadow endpoint, right endpoint, next-shadow floor,
# upper bound). Endpoints and costs are all rational.
SPEC = {
    "P": ("4/3", 0, "1/3", 0, ".0335"),
    "Q": ("1/3", 0, "1/3", 0, ".01"),
    "R": ("1/3", 0, "1/3", "7/24", ".007"),
    "U": (1, 0, "1/3", 0, ".0237"),
    "B": (2, 0, "1/3", 0, ".089"),
    "C": (1, "7/24", "1/3", 0, ".022"),
    "D": (1, 0, "7/24", ".30", ".017"),
    "E": (2, 0, ".30", 0, ".080"),
    "F": (1, 0, "7/24", ".27", ".0215"),
    "G": (2, 0, ".27", ".28", ".0755"),
}
LAM = Q(7, 6)
CAP = Q(3293, 56000)


def six_dimensional():
    """Small first section on six bits, using the exact edge profile."""
    boundary = [6*k - 2*EDGES[k] for k in range(65)]
    count = 0
    stack = [((1,), 1)]
    while stack:
        parts, total = stack.pop()
        count += 1
        for j in range(parts[-1], 22-total):
            stack.append((parts+(j,), total+j))
        c = min(Q(1), min(Q(boundary[k], k) for k in range(1, 65-total)))
        # Group equal class sizes and apply each truncation.
        for ell in (1, 2, 3, 4, 5):
            z, cost, reward = 0, Q(0), Q(0)
            for j in sorted(set(parts)):
                many = parts.count(j)
                end = z+j*many
                cost += Q(boundary[end]-boundary[z], max(j, ell))
                tau = Q(max(0, min(ell, 2*ell-j)), ell)
                reward += (1-c*tau)*Q(2*many*EDGES[j], j)
                z = end
            # In a six-cube each summand 2|X|-6 is even.
            if 2*((reward-cost)//2) + Q(4*len(parts), 3) <= Q(2, 3):
                break
        else:
            raise ArithmeticError(f"small case failed: {parts}")
    check(count == 2714)
    print(f"Small first section passed for {count} lists of class sizes")


def select(index, current, following):
    a = (Q(4, 3), Q(1, 3), Q(1), Q(2))[index-1]
    x, y = current
    candidates = []
    for row in SPEC.values():
        value, lo, hi, floor, cap = map(Q, row)
        if value == a and lo <= x and y <= hi and following[0] >= floor:
            candidates.append(cap)
    check(candidates, "uncovered shadow interval")
    return min(candidates)


def combine():
    g, u, v, w = Q(1, 3), Q(7, 24), Q(3, 10), Q(27, 100)
    z = Q(7, 25)
    any_shadow = (0, g)
    maximum = Q(0)
    for a3 in [(0, u), (u, g)]:
        for a4 in [(0, w), (w, v), (v, g)]:
            for a5 in [(0, z), (z, g)]:
                shadows = [any_shadow, any_shadow, a3, a4, a5]
                contributions = sum(select(i, shadows[i-1], shadows[i])/2**i
                                    for i in range(1, 5))
                # Section 5 costs at most kappa_5, the infinite sum from
                # section 6 on is sum 2^(-t)*(t-4)/3 = 1/32.
                result = (contributions + a5[1]/32 + Q(1, 32))/LAM
                check(result <= CAP)
                maximum = max(maximum, result)
    check(maximum == CAP < Q(1, 17))
    print("All shadow combinations passed, density bound", maximum)


def arithmetic():
    check(7 + Q(2, 3) + 1 < LAM*CAP*2**7)
    check(8 + 128*Q(SPEC["P"][-1]) + 64*Q(SPEC["Q"][-1]) + 2+2 < LAM*CAP*2**8)
    for n in range(9, 17):
        penalty = sum((i-4)*pow(2, n-i, 3) for i in range(6, n-1))
        check(n + penalty >= 16)
    # n>=16 is automatic. At n=16 use the signs' integer parities.
    for parity in [1, 0]:
        threshold = CAP*2**16 - (Q(penalty, 3) + (2-parity)*(16-LAM))/LAM
        integral = 2*((threshold-parity)//2)+parity
        print(f"16 points, parity {parity}, at most {integral} rows after adjoining empty set")


def main():
    leaves = sum(load_and_check(ROOT/"sections"/(name+".json"), params)
                 for name, params in SPEC.items())
    six_dimensional()
    combine()
    arithmetic()
    print(f"PASS  {len(SPEC)} tables, {leaves} leaves, threshold 1/17")


if __name__ == "__main__":
    main()
