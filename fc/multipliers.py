"""Universal multipliers for a prescribed family satisfying the tie criterion.

Inputs are the numbers of singleton blocks, genuine pairs and uncovered marks.
This program only uses the three counts. It does not check eligibility.
AI research draft without independent human peer review.
"""

import argparse
import json


def scale_rank(s, p, t):
    """Each multiplier is scale times a sum of rank-fold products of 2 and 3."""
    if any(type(a) is not int or a < 0 for a in (s, p, t)):
        raise ValueError("all counts must be nonnegative integers")
    if p:
        return 2**(s + 1), max(p - 2, 0)
    return 2**max(s - 1 + min(t, 2), 0), 0


def generators(r):
    return [2**(r - j) * 3**j for j in range(r + 1)]


def decompose(x, r):
    """Return coefficients in generator order, or None if x is a gap."""
    if type(r) is not int or r < 0 or type(x) is not int:
        raise ValueError("expected an integer and a nonnegative rank")
    bits = []
    for j in range(r, 0, -1):
        bit = x % 2
        x = (x - bit * 3**j) // 2
        bits.append(bit)
    if x < 0:
        return None
    return [x] + bits[::-1]


def describe(s, p, t, m):
    if type(m) is not int or m < 1:
        raise ValueError("the candidate multiplier must be a positive integer")
    scale, r = scale_rank(s, p, t)
    q, u = divmod(m, scale)
    coeff = None if u else decompose(q, r)
    return {
        "singletons": s, "pairs": p, "uncovered": t,
        "scale": scale, "rank": r,
        "generators": [scale * a for a in generators(r)],
        "minimum": scale * 2**r,
        "conductor_after_division": 3**(r + 1) - 4 * 2**r + 1,
        "candidate": m, "universal": coeff is not None, "coefficients": coeff,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("singletons", "pairs", "uncovered", "multiplier"):
        parser.add_argument(field, type=int)
    args = parser.parse_args()
    try:
        report = describe(args.singletons, args.pairs, args.uncovered, args.multiplier)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))
