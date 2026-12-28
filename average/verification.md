# Checking the relative size theorem

**AI research draft without independent human peer review.** [Proof](README.md) · [中文](relative-zh.md)

## Formal coverage

The [project audit](../formal/README.md) adds 49 named statements for this note. The inequalities for arbitrary finite grounds have Lean proofs.

* [UnionImage](../formal/Frankl/UnionImage.lean) proves the product inequality by splitting the ground.
* [Rising](../formal/Frankl/Rising.lean) builds the map, proves the downset property and bounds the sum of the interval sizes.
* [RelativeSize](../formal/Frankl/RelativeSize.lean) proves the real and integer estimates, including the bound on the binary profile.
* [RelativeRows](../formal/Frankl/RelativeRows.lean) applies the estimates to upper subfamilies, complete edges and exterior fibres. The last two numerical applications use hypotheses on the sizes. For the full projection argument one also needs the [731 bound](../rows/band.md) and the [ordering estimate](../rows/orders.md).

The equality proof is in the text. The two programs below provide supplementary checks of finite cases. Neither is an input to the Lean proofs.

## Reproduction

Run from the repository root with a C++20 compiler and Python 3.10 or later.

```sh
set -eo pipefail
d=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all average/relative.cpp -o "$d/relative"
"$d/relative" | diff -u average/relative.txt -
python3 -IBS average/relative.py | diff -u average/relative-check.txt -
echo 'Relative size transcripts match.'
```

Both programs test the product bound by forming every family of unions on up to three points. In dimension three there are $65{,}536$ ordered pairs, with $5{,}325$ equalities.

For a given nonempty union-closed $P$, the largest admissible $Q$ consists of all $y$ such that $x\cup y\in P$ for every $x\in P$. This is the strongest test of (1), (2) and (4) because their lower bounds on the quantities for $P$ are nondecreasing in $q$. For (2) both programs optimize over the integer parameter. The reported logarithmic equalities refer to the two ends of (1).

* [C++](relative.cpp) checks (4) and (2) through five points. It visits rows in descending bit-mask order. For any selected row, all its strict supersets have been decided. An admissible next row must preserve each selected row under union. On including it we discard all shifts failing at this row. The new row itself remains admissible, as does every previously selected row, by commutativity. This enumerates each nonempty union-closed family once, including those without the empty row. At five points it visits **2,771,103** families. [Transcript](relative.txt)
* [Python](relative.py) starts with all subfamilies through four points and tests closure directly. It checks (1) by integer powers, tests the equality criterion for every surviving family with its largest $Q$, and runs the rising map for every order. At four points there are **4,959** families, **119,016** runs and **81** equalities in the real bound. It also checks all 22 complete-order comparisons of Section 4 of the note by direct evaluation of the profile. [Transcript](relative-check.txt)
