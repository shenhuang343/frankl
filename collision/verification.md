# Verification scope and reproduction

[中文证明](proof-zh.md) · [English proof](README.md) · [Original entropy inputs](../audit/entropy/README.md) · [Lean scope](../formal/README.md)

## What changes the coefficient?

| Input | Deduction | Scope |
|---|---|---|
| [Labelled comparison](labels.md) | Equations (3)–(4) for mixtures of possibly overlapping uniform union-closed subfamilies | Written extension of the proof in Dumitru v2. The earlier audit and its numerical checks are dependencies. |
| [Near collisions](README.md) through `5 without the unmarked increment | Frequency coefficient $\alpha(1-r^2)>.40068$. Column-ratio coefficient $2\alpha(1-r^2)/(1-2\alpha)^2>21.8749$ | Does not need the new clipped entropy computations. |
| [Clipped entropy](clipped.md) and [unmarked returns](returns.md) | With probability at least $.62-o(1)$ a selected first row is far from both second rows. This is applied only with the unmarked weight $\omega$. | Raises the respective coefficients to $>.40833$ and $>22.2925$. Neither is an all-size bound. |
| [Stabilization](../formal/Frankl/Stabilize.lean) | Preserves distinct columns and the degree cap, then gives $n+1$ deletions with at most two omissions per point | The theorem `Frankl.Finite.Separated.trim` is proved in Lean for general finite families under the displayed assumptions. |

## Run from the repository root

Python 3.10 or newer and a C++20 compiler with `__int128` are sufficient. These checks use only files from this repository. The separate [upstream replay](../audit/entropy/README.md) needs the pinned external data.

```sh
set -eu
work=$(mktemp -d)
for name in clipped examples
do
    python3 -ESB "collision/$name.py" > "$work/$name.txt"
    diff -u "collision/$name.txt" "$work/$name.txt"
done
for name in direct exhaustive
do
    g++ -std=c++20 -O3 -Wall -Wextra -Wconversion -Werror \
        "collision/$name.cpp" -o "$work/$name"
    "$work/$name" > "$work/$name.txt"
    diff -u "collision/$name.txt" "$work/$name.txt"
done
```

- [clipped.py](clipped.py) uses rational bounds for natural logarithms from [rigor.py](../audit/entropy/rigor.py). Partial derivatives reduce the number of cells. [Log](clipped.txt).
- [direct.cpp](direct.cpp) uses independent fixed-point arithmetic in units of $10^{-13}$ and monotonicity alone on each box. For $1/2\le x\le1$ the atanh argument for $-\ln x$ is at most $1/3$. After odd terms through 39, $2\cdot10^{13}\cdot9/(8\cdot41\cdot3^{41})<1$ bounds the tail in fixed-point units. Larger logarithms use doubling. All products use a signed 128-bit intermediate. The weighted quadratic is evaluated in two stages with outward rounding. [Log](direct.txt).
- [exhaustive.cpp](exhaustive.cpp) generates all nonempty union-closed families on one through five named columns by complementing intersection-closed families. It tests every minimal-column move on every separating family with each column active and omissible. It checks closure and degree caps after effective moves, tests the stationary condition and verifies deletion counts whenever inclusions form stars. It also checks 500,000 weighted pairs of decompositions with equal union. [Log](exhaustive.txt).
- [examples.py](examples.py) constructs overlapping labelled cells with exact rational probabilities. It checks marginal recovery, the common union, the switched entropy identities and conditioning on projections. For the identities it factors each rational inside a log and checks the coefficients of the logarithms of primes. It also detects dependence when a noisy mark is hidden from the conditioning information. These are finite tests of the setup. [Log](examples.txt).

## Negative controls

1. On four bits, consider the family with integer masks $\{0,1,7,11,15\}$. Using bit 0 to raise bit 1 would change mask $1$ to $3$ and merge those two columns. Bit 1 was not minimal. This is why the proof restricts the move.
2. Put $q=.595699$, $x=.784$ and $\Pr(Z=x)=q/x,\ \Pr(Z=0)=1-q/x$. For $d=.206$ we get $m_c\ge.621d$ but

$$
 .62035<\frac{f-e+(1-q)m_c}{(1-q)d}<.62036.
$$

Thus replacing $.62$ by $.621$ at this clipping level would make the second scalar implication false. This example concerns the scalar lemma alone.

Both checks are in `examples.py`. The log line about factorization failures is an expected negative test. In the unmarked example there are zero failures. In the marked example the returns are independent given the **entire** record, and dependence remains when the mark is forgotten.

## What still needs review

The analytic label extension, the use of minimax and entropy continuity, subsequence selection, conditional entropy decompositions, Jensen reduction and the correspondence to the two interval tests remain written arguments. The formal [collision](../formal/Frankl/Collision.lean) and [clipping](../formal/Frankl/Clipped.lean) modules cover specified implications. The numerical programs and the independent kernels do not supply an end-to-end proof of the paper, establish historical priority or provide human peer review.
