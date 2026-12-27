# What the checks cover

[Proof](README.md) · [中文证明](proof-zh.md) · [Interval argument](calculation.md) · [Recorded output](checked.txt)

## Replay

From `hidden/` with Python 3.10 or later, the standard library and a compiler with `__int128` support, run

```sh
set -e
g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv cover.cpp -o /tmp/frankl-hidden
/tmp/frankl-hidden /tmp/frankl-hidden-tree.txt
cmp /tmp/frankl-hidden-tree.txt tree.txt
sha256sum tree.txt
python3 -IBS replay.py
python3 -IBS edges.py
python3 -IBS negative.py
```

The three Python commands suffice to check the stored certificate without a compiler. They work offline. The tree has SHA-256 `15c118d0610ecfd9c2a6ef0b67ec1cd71a5fabb97b8e2c1c03ea18580afc8350`.

## Format and arithmetic

The seven roots are explicit in [the calculation](calculation.md). Each tree is stored in preorder. An `L` or `s` node divides the specified axis at the midpoint rounded down on the $10^{-10}$ grid. Both closed children include the cut. An `x` leaf discards an impossible range of $s$. Every other leaf lists two triples $(A,\delta,k)$, ordinary first, in units of $10^{-6}$. The raw integer $-1$ in the last position requests the exact contact formula for $k$ at $b=u_*$. Every other triple uses $b=1$.

* [cover.cpp](cover.cpp) searches for the parameters and checks each leaf using outward fixed-point arithmetic with denominator $10^{10}$. After reduction to $1\le r\le2$ it uses $2\operatorname{atanh}((r-1)/(r+1))$ through degree 31. The tail is at most $2(1/3)^{33}/(33(1-1/9))<10^{-10}$. Heuristic choices can depend on the floating-point library. A different valid tree may be checked by passing its path to `replay.py`.
* [replay.py](replay.py) reads the stored tree and repeats the bounds with arbitrary-precision integers and rational numbers. For $\ln r$ it uses the series for $-\ln(1-y)$ at $y=1-1/r\in[0,1/2]$ through degree 100, rounding outward in units of $2^{-100}$ and allowing one extra unit for the tail. Acceptance includes the hypotheses of the two exponential tests, the two choices of entropy multiplier at all four corners, and exact exhaustion of the forest.
* [edges.py](edges.py) uses rational bounds from the odd series through degree 41. It checks the small integers, the constants for pruning and variance, the numerical endpoints for the unbounded interval, and the displayed comparisons. The monotonicity and tangent arguments are given in the proof.
* [negative.py](negative.py) exercises nine rejection paths by damaging the tree or proposing invalid test parameters. It also reproduces a failure of the original handwritten tail bound for $P<\alpha$. The [corrected argument](calculation.md#4-unbounded-interval) treats that sign separately.

There are **2,239 leaves**, including 23 pruned leaves. The rational replay gives a lower bound $0.000002375565$ on the positive gap over the unpruned leaves. The independent endpoint checks give a normalized margin above $3.53$ below $\alpha$ and $.024$ at or above $\alpha$ in the analytic tail.

## Scope

The [formal development](../formal/README.md) includes the column moment bound from finite probability spaces, the exponential majorant and selected algebraic reductions in the entropy comparison. The derivations involving conditional distributions and marks in [the label argument](labels.md) are written proofs. They use the [audited estimates](../audit/entropy-zh.md) and require separate review. The finite computations do not test the validity of those entropy arguments or prove the half-frequency conjecture.
