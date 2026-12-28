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

## One-fifth gap

[Proof](gap.md) · [中文证明](gap-zh.md)

The 48 further audited statements include complete proofs of both theorems in the note. The final Lean statement `Frankl.AverageGap.abundant` assumes union closure, the existence of a nonempty member and the strict upper bound on the mean. It derives the existence of a point of degree at least half the cardinality. The ground type can be infinite since the family and its members are finite. `Frankl.AverageGap.sparse_gap` gives the mean lower bound from internal sparsity for $m\ge5$.

| Part | Modules |
|---|---|
| No stop and the internal density bound | [InsideDensity](../formal/Frankl/InsideDensity.lean), using the earlier [StopRanks](../formal/Frankl/StopRanks.lean) |
| Entropy and distance to a cube | [AsymmetricGap](../formal/Frankl/AsymmetricGap.lean), [CubeApprox](../formal/Frankl/CubeApprox.lean) |
| The injection and integer estimates | [IntervalLoss](../formal/Frankl/IntervalLoss.lean), [IntervalBudget](../formal/Frankl/IntervalBudget.lean) |
| Four logarithm chords and the two theorems | [GapLines](../formal/Frankl/GapLines.lean), [NearAverage](../formal/Frankl/NearAverage.lean) |

Run the supplementary tests in Bash from the repository root.

```bash
set -eo pipefail
d=$(mktemp -d)
g++ -O3 -std=c++20 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all average/gap.cpp -o "$d/gap"
"$d/gap" | diff -u average/gap.txt -
python3 -IBS average/gap.py | diff -u average/gap-check.txt -
diff -u <(tail -2 average/gap.txt) <(tail -2 average/gap-check.txt)
echo 'All gap checks and 32 cutoffs agree.'
```

* [C++](gap.cpp) recomputes the first total weight outside the strict low range from $2^{10w}\ge 2^{2m}m^{5m}$. It uses 28 unsigned 32-bit limbs for integers bounded by $2^{864}$. It visits every nonempty union-closed family on up to five points, including $2{,}771{,}103$ at dimension five. Among these, 362 have a nonempty row and lie in the low range. In each such case the program checks abundance directly by counting incidences. There are also 54,692 families of size at least five in dimension five satisfying (1). For each, it computes the rising map in coordinate order and checks (4), (5) and the short-row inequality for every relevant $S$. [Output](gap.txt)
* [Python](gap.py) generates all downsets by pairs of nested faces through dimension five. It checks the minimum over all origin-containing subcubes and compares $2^{7D_*+30w(H)}$ to $m^{15m}$ directly. All 7,580 nonempty downsets in dimension five pass. The script also checks the exact powers for the entropy and logarithm comparisons, the minimizing linear pieces and the five vertices with rational numbers. Its independent computation of the 32 weight cutoffs is compared with the C++ output above. [Output](gap-check.txt)

All enumerations here are supplementary. The formal results hold for arbitrary finite inputs and are independent of those computations.
