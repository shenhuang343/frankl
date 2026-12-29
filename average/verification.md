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

## Cone gap

[Proof](cone.md) · [中文证明](cone-zh.md)

The next 58 audited statements cover two results. The [main theorem](../formal/Frankl/LargeGap.lean) has a Lean proof from the definitions of union closure, row weight and frequency. The [power-of-two result](../formal/Frankl/PowerGap.lean) covers a weaker hypothesis on internal row counts.

| Part | Modules |
|---|---|
| Convexity of the logarithmic weight, constants and cost per split | [WeightSecants](../formal/Frankl/WeightSecants.lean) |
| Arbitrary cone multiplier and its increase | [RankTransfer](../formal/Frankl/RankTransfer.lean) |
| Two supporting lines and the gain of $5/3$ | [ThirdCone](../formal/Frankl/ThirdCone.lean) |
| Three-row origin of the intercept and small lower faces | [SmallInternal](../formal/Frankl/SmallInternal.lean) |
| Splitting, stability, selection by the upper family and induction | [PeelColumn](../formal/Frankl/PeelColumn.lean) |
| Real and integer criteria, strictness and adjoining the empty set | [LargeGap](../formal/Frankl/LargeGap.lean) |
| Power-of-two improvement under internal sparsity | [IdealDistance](../formal/Frankl/IdealDistance.lean), [PowerGap](../formal/Frankl/PowerGap.lean) |

The hypothesis `ConeGap.Reduces` in the internal bound is exactly condition (3). It holds for strict counterexamples by [InsideDensity.fails_stop](../formal/Frankl/InsideDensity.lean), in namespace `Frankl.AverageGap`. The condition quantifies over all finite subsets of columns and includes singleton subsets. The proof of [StopRanks.exit_sum](../formal/Frankl/StopRanks.lean) starts from shadow counts and union closure. No external conjectural assumption enters `ConeGap.abundant`. In particular, the strict inequality for the mean comes from ruling out an integer equality for $m\ge5$. The comparison in the sufficient condition is inclusive.

Run in Bash on x86-64 with POPCNT, a C++20 compiler and Python 3.10 or later. On other platforms the flag `-mpopcnt` can be omitted.

```bash
set -eo pipefail
d=$(mktemp -d)
for f in rounded cone; do
    g++ -O3 -std=c++20 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined -fno-sanitize-recover=all average/"$f".cpp -o "$d/$f"
done
"$d/rounded" > "$d/table"
diff -u average/rounded.txt "$d/table"
python3 -IBS average/cone.py --table | diff -u "$d/table" -
python3 -IBS average/cone.py | diff -u average/cone-check.txt -
"$d/cone" | diff -u average/cone.txt -
diff -u <(tail -2 average/cone.txt) <(tail -2 average/cone-check.txt)
echo 'All cone and split checks agree.'
```

* [cone.cpp](cone.cpp) visits rows in descending mask order. At each inclusion it checks all unions with earlier rows. Any of those unions distinct from both operands is larger than both, so its membership is already known. Through five points the program enumerates all nonempty union-closed families. In dimension five it finds 1,845,697 families with $m\ge5$ in the range (1) and counts incidences to verify abundance. There are 9,062 nonempty families with up-closure of density at most a third. For them the independent integer check of (6) at $q=3b$ compares $2^{6w}$ with $2^{10b}b^{3b}$. It also checks the one-quarter result on 11,560 internally sparse families of power-of-two size at least five.
* On six points the same program **restricts the enumeration to (3)**. Rows of size one and two are impossible. At each inclusion of a nonempty row, violation of (3) on any subground is permanent under additional rows, so the branch can be pruned. The empty row does not affect (3). This visits 36,162,255 nonempty families meeting (3). Among them 60 realize equality in (4) with $m=3$. The program tests 57,234,372 nonempty upper faces selected by a strict shadow inequality, checking the projected multiplier, the rank bound and the one-third estimate. This count concerns splits on the full ground. The [output](cone.txt) keeps the restricted run separate.
* [cone.py](cone.py) constructs families directly by subsets through four points. At five points it considers all families without rows of size one or two, obtaining the same 4,345 nonempty families satisfying (3) as the unrestricted C++ enumeration. Both implementations agree on the 62 rounded thresholds for (4) at $3\le m\le64$. See the [Python output](cone-check.txt).
* [rounded.cpp](rounded.cpp) obtains $F$ by splitting at parity and checks all 13 ranks $0,\ldots,12$, sufficient since $q\le3072$. The Python program instead counts bits directly and uses the optimal rank. The programs independently compute the [table](rounded.txt), including the least minimizing $a$. Python also verifies the analytic threshold for every one of the 524,790 integer splits. The recurrence and this finite table in Section 7 are separate from the end-to-end Lean proof of Theorems 1 and 2.

## Two lines

[Proof](lines.md) · [中文证明](lines-zh.md)

The next 46 audited statements cover Theorems 1 and 2 without a size restriction. [BinaryAverage.abundant](../formal/Frankl/BinaryAverage.lean) uses the rational correction $53/48+5/(4m)$ and the inclusive condition. The same file gives an integer test by powers, a version with the empty set adjoined, and the two integer linear tests at any scale.

* [MassLines](../formal/Frankl/MassLines.lean) compares both lines to the binary logarithm. It handles the three- and four-row cases directly.
* [UpperProfile](../formal/Frankl/UpperProfile.lean) proves the refined bounds on the binary sums. [LineCosts](../formal/Frankl/LineCosts.lean) controls the change of scale and the middle range.
* [SplitLines](../formal/Frankl/SplitLines.lean) proves the two inequalities for any nonempty upper face with the stated multiplier. [BinaryGrowth](../formal/Frankl/BinaryGrowth.lean) applies them to actual faces, proves the induction and recovers the logarithmic lower bound.

Run in Bash from the repository root. As above, omit `-mpopcnt` on other platforms.

```bash
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined -fno-sanitize-recover=all average/lines.cpp -o "$d/lines"
"$d/lines" | diff -u average/lines.txt -
python3 -IBS average/lines.py | diff -u average/lines-check.txt -
echo 'Both two-line checks agree.'
```

[lines.cpp](lines.cpp) checks the unrounded cost at **134,225,910 splits** with $5\le a+b\le16,384$ and $b>0$. For $a=0,1,2$ it starts with weights $0,0,3$. It compares the optimal rank with the required increase in the upper envelope of the two lines by clearing all denominators. There are 2,142 equalities in this arithmetic comparison. These are counts of parameters. They do not imply existence of a family realizing a split. The [output](lines.txt) also gives the integer recurrence, rounded at every step.

[lines.py](lines.py) compares the unrounded logarithmic expression to the two-line expression by exact powers from $m=5$ to $1,024$, checks the entries of the [previous table](rounded.txt) against the lines and evaluates the three-step and five-step comparisons at 15 scales using rational arithmetic. [Output](lines-check.txt). None of these finite enumerations is an input to either theorem.

## Limits of the recurrence

The 22 additional statements cover Section 6 of the [two-line proof](lines.md#6-limits-of-this-recurrence).

* [SplitLimit](../formal/Frankl/SplitLimit.lean) defines `Test D` by quantifying over $a\ge3,b>0$ and allowing **some** rank at each split. `best_rank` proves that any rank $r$ with $q\le2^r\le2q$ gives the maximum. The test permits a full unit of slack at every step. The file also checks the scaling identity, the eight exact costs and both finite sums.
* [LimitRates](../formal/Frankl/LimitRates.lean) takes a real $c$ and any real additive allowance $z$. The hypothesis is $D(m)\ge m\log_2(m)/2+cm-z$ for all integers $m\ge3$. The proof bounds $c$ by $281/252$ for every function satisfying the test, and by $53/48$ under the additional midpoint inequalities $2D(a+b)\le D(a)+D(a+2b)$.
* [SharpSplit](../formal/Frankl/SharpSplit.lean) uses the least real number majorizing the two lines with the additive correction at every scale. This function satisfies the test even with zero rounding allowance. `SplitLimit.optimal` states that $53/48$ is the greatest achievable convex rate.

The upper bounds concern only this specified recurrence. A proof using different information from either face need not satisfy its test. No optimality assertion is made for the unrestricted rate $281/252$.

## Generator classes

[Proof](classes.md) · [中文证明](classes-zh.md)

The 57 additional audited statements use the same finite set representation as the previous notes. All inputs to the low-average criterion and to the sharp constant for up-closure density at most one third are proved in Lean. Neither result assumes a lower bound on the size of counterexamples.

* [GeneratorLevels](../formal/Frankl/GeneratorLevels.lean) counts the classes and proves the estimate for all positive levels. [GeneratorSum](../formal/Frankl/GeneratorSum.lean) proves (6), bounding omissions separately in each class. [GeneratorMean](../formal/Frankl/GeneratorMean.lean) proves (4), with a natural number $k$ and a positive integer $q$. Its direct proof uses the tangent bound for the logarithm on each class.
* [ClassInduction](../formal/Frankl/ClassInduction.lean) proves (8) on every internal family of size at least three under condition (7). [ClassCriterion](../formal/Frankl/ClassCriterion.lean) derives (1), (2), a simpler uniform $7/6$ version, and the comparison after adjoining the empty set. In the integer criterion the exponent $4m-15$ uses natural subtraction. The theorem is valid also for $m<5$, where abundance follows independently.
* [BinaryVariance](../formal/Frankl/BinaryVariance.lean) proves the quadratic inequality and its affine consequences for every rank. [ClassLines](../formal/Frankl/ClassLines.lean) uses them on the actual upper face, proving the bound (10) for **every** nonnegative integer $r$. The displayed maximizing rank follows from the sign of $1-2^r/q$.
* [ThirdModel](../formal/Frankl/ThirdModel.lean) builds an increasing family in each even dimension. [ThirdSharp](../formal/Frankl/ThirdSharp.lean) proves nonattainment and the exact infimum, quantifying over all finite grounds of natural numbers. This representation allows any finite dimension by relabeling. The lower bound applies to any type with decidable equality.

For related generator estimates see [Aguilera, Section 7.3](https://hexagonmath.org/pdf/2612.08211v1) for the edges inside each class and [Long, version 2, Proposition 6](https://hexagonmath.org/pdf/2612.08301v2) for the level-set sum. The [local rank proof](../rows/boolean.md) uses the transfer step for (7). The files here derive the estimates from definitions. They do not import numerical tables or assume those papers as axioms.

Run in Bash with C++20 and Python 3.10 or newer. Omit `-mpopcnt` where unsupported.

```bash
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined -fno-sanitize-recover=all average/classes.cpp -o "$d/classes"
"$d/classes" | diff -u average/classes.txt -
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined -fno-sanitize-recover=all average/class_cost.cpp -o "$d/cost"
"$d/cost" | diff -u average/class-cost.txt -
python3 -IBS average/classes.py --table | diff -u <(sed -n '2,1021p' average/class-cost.txt) -
python3 -IBS average/classes.py | diff -u average/classes-check.txt -
diff -u <(head -7 average/classes.txt) <(head -7 average/classes-check.txt)
echo 'Generator checks agree.'
```

[classes.cpp](classes.cpp) enumerates nonempty union-closed families on each labelled ground through six elements, subject to $3|\uparrow P|\le2^n$. The search visits possible rows in descending binary order. It tests all unions with previously selected rows. It prunes a branch if the up-closure already exceeds one third of the cube. For each shadow point, the first selected subset in descending order is the largest selected subset by inclusion, since the union of all such subsets is selected. These assignments give the classes in the original coordinates.

For each size $h$ the program uses the exact rational $\min_{1\le j\le h}(n-2F(j)/j)$ in place of $k$. This is valid by the written proof. It checks the omission bound in each class, (6), and the best integer linear bound with the actual shadow size. The [output](classes.txt) counts families with all class sizes equal and families with equality in each of the last two tests. In dimension six alone the run checks **42,471,810 families and 630,369,664 classes**. The largest support size is 21 and all denominators divide $\operatorname{lcm}(1,\ldots,21)=232792560$.

[classes.py](classes.py) instead constructs every up-set on at most five points by nested faces. For each sufficiently small nonempty up-set it keeps its minimal members and tries all subsets of its other members. It tests union closure and finds each largest subset by taking an explicit union. The counts agree through dimension five. It also verifies the strict one-third estimate by integer powers, the general binary inequality for ranks through $2n+2$ in these dimensions, and the examples through dimension 18. [Output](classes-check.txt).

[class_cost.cpp](class_cost.cpp) evaluates the three recurrences through 16,384 rows by integer arithmetic over **134,225,910 splits**. Taking both increments improves on the class increment alone at 6,681 row counts. Its [table](class-cost.txt) records every entry from 5 to 1,024 and then powers of two. The last two columns are the least minimizing sizes of the lower face. The Python code checks the first 1,020 entries of the table, trying all relevant ranks and using the [earlier table](rounded.txt) for the comparison column. These numerical results use the written recurrence with the two formalized increments. They are separate from the Lean proof of the dimension-free theorems.

## Minimum shadow

[Proof](minimum.md) · [中文证明](minimum-zh.md) · [Lean conclusion](../formal/Frankl/ShadowCriterion.lean)

The 61 added declarations checked in `Audit.lean` cover the following steps.

* [FractionalEntry](../formal/Frankl/FractionalEntry.lean) uses the earlier formal directed cut and class transfer lemmas with rational rates. [ShadowEntry](../formal/Frankl/ShadowEntry.lean) derives both rates of (5). [MinimumColumn](../formal/Frankl/MinimumColumn.lean) checks that choosing a minimum in (2) supplies the needed projected bounds.
* [OmissionCost](../formal/Frankl/OmissionCost.lean) proves (3) for the indicated expansion constants and positive integer $q$, the only values of $q$ needed here. [ShadowBudget](../formal/Frankl/ShadowBudget.lean) derives (6), including the quadratic comparison and the transitions between the four ranges. [ShadowScores](../formal/Frankl/ShadowScores.lean) carries out the simultaneous induction (7).
* [DenseShadow](../formal/Frankl/DenseShadow.lean) checks all logarithm bounds by integer or rational powers and uses concavity. [SparseCharge](../formal/Frankl/SparseCharge.lean) checks the real-variable estimate (9). [SparseShadow](../formal/Frankl/SparseShadow.lean) proves the stronger sparse increment (8) and the unrounded result for families without the empty set.
* [ShadowCriterion](../formal/Frankl/ShadowCriterion.lean) proves preservation under deletion of the empty set, excludes ties and applies [the internal condition](../formal/Frankl/InsideDensity.lean). The Lean conclusions `Frankl.MinimumShadow.abundant` and `abundant_integer` require only union closure and a nonempty member in addition to the displayed size hypothesis. The denominator in the conclusion is the original row count. Neither the finite enumeration nor any numerical certificate is required for this theorem.

From the root run

```sh
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined \
  -fno-sanitize-recover=all average/minimum.cpp -o "$d/minimum"
"$d/minimum" > "$d/results"
diff -u average/minimum.txt "$d/results"
python3 -IBS average/minimum.py > "$d/recheck"
diff -u average/minimum-check.txt "$d/recheck"
diff -u <(head -7 "$d/results") <(head -7 "$d/recheck")
```

These commands use Bash and an x86 CPU with POPCNT. One may omit `-mpopcnt`. The [C++ enumeration](minimum.cpp) visits all nonempty labelled union-closed families of nonempty rows satisfying (2), including those with unused coordinates. A row of size one or two would violate (2) on itself. Rows are considered in descending binary order. Each union required upon insertion is already decided, and failure of (2) persists on adding rows. For each nonzero least shadow the program checks the projection count, (3) for $0\le d\le5$ and the applicable expansion constants, (5) when applicable and (6). Here $h\le10$, so 2520 clears the class denominators. It checks the five scores and integer conclusion for the full family. The [output](minimum.txt) at six points records 18,081,127 families and 20,235,462 choices of a least shadow. As a count check, putting back the optional empty set and the family consisting of that set alone gives 36,162,255 as in [the earlier enumeration](cone.txt).

The [Python check](minimum.py) on up to five points takes combinations of sets, tests closure directly, computes classes by intersection and uses exact fractions. The [counts](minimum-check.txt) agree through five points. It separately checks the six margins and the representative row counts by integer arithmetic. The last column in the two enumerations is a diagnostic for the stronger gap 2. The [nine-point construction](minimum.md#6-a-limit-of-the-internal-condition) violates that stronger inequality, as verified by checking all 511 nonempty subgrounds, every union and the integer power comparison. The [limiting construction](#increasing-families) is now formalized. A family passing (2) need not be a counterexample to Frankl's conjecture.

## Truncation and integer scores

[English proof](truncation.md) · [中文证明](truncation-zh.md) · [Full theorem](../formal/Frankl/FullCriterion.lean) · [Exact arithmetic](truncation.txt)

The proof of the $71/47$ criterion adds 105 declarations to the audit. Its final statements require union closure, a nonempty member and the displayed mean or integer condition. They have no dimension or family-size cutoff.

1. [CutWeights](../formal/Frankl/CutWeights.lean), [CutTransfer](../formal/Frankl/CutTransfer.lean), [CutEntry](../formal/Frankl/CutEntry.lean) and [CutCost](../formal/Frankl/CutCost.lean) combine the truncated edge inequality, increasing events and integration of the capped levels. The coefficient on each class omission term is nonnegative before the binary bound is applied. The transfer is summed at each destination before making the comparison.
2. [CutChord](../formal/Frankl/CutChord.lean) and [CutMix](../formal/Frankl/CutMix.lean) reduce all class sizes to eight dyadic endpoints. [CutTables](../formal/Frankl/CutTables.lean) proves the inequalities for four mixtures of eight available truncations using rational arithmetic and the three affine bounds on $\gamma$. [CutBudget](../formal/Frankl/CutBudget.lean) derives (7). [CutDense](../formal/Frankl/CutDense.lean) uses four logarithm chords.
3. [RealExpansion](../formal/Frankl/RealExpansion.lean) covers real expansion rates and the $13/5$ rate through density $5/26$. [CutCharge](../formal/Frankl/CutCharge.lean) and [CutInduction](../formal/Frankl/CutInduction.lean) prove the sparse increment. [CutCriterion](../formal/Frankl/CutCriterion.lean) excludes ties by divisibility, proves the criterion with the mean over nonempty rows, and supplies the power comparison used for all rows.
4. [IntegerScores](../formal/Frankl/IntegerScores.lean) retains the floors in (8) and allows the empty row from dimension zero. [RoundedScores](../formal/Frankl/RoundedScores.lean) verifies the induction from dimension eight. [InitialRows](../formal/Frankl/InitialRows.lean) and [CompleteRows](../formal/Frankl/CompleteRows.lean) handle small dimensions, tiny lower faces and the complete induction. [FullCriterion](../formal/Frankl/FullCriterion.lean) gives `Frankl.CountAll.abundant`, `abundant_integer`, `augmented` and `augmented_integer`. The last two take the augmented row count in the hypothesis. Every conclusion refers to the original family. No result on 731 rows, precomputed enumeration or external proof certificate enters these theorems.

Run the commands in [Minimum shadow](#minimum-shadow) and also

```sh
python3 -IBS average/truncation.py | diff -u average/truncation.txt -
```

The [Python program](truncation.py) independently checks 128 exact margins, the unbounded tail slope, a deliberately invalid weight vector, the integer recursion through dimension eight, the secant margins, spare room in the sparse case and representative integer thresholds. It also compares the weights, minimum margins and row-count tables in both languages against the exact values. The [C++ program](minimum.cpp) retains the earlier counts. It now verifies the new class costs separately at all eight truncations in the applicable range, the five improved bounds and the integer criterion for every enumerated family with nonempty rows. It checks the augmented bound when the enlarged count is at least five. The six-point run uses $64\cdot2520$ times the entry-rate denominator to clear denominators. This independent run covers the same 18,081,127 labelled families as before. It tests a finite range. The formal argument addresses arbitrary finite sets.

## Increasing families

[English proof](minimum.md#7-exact-infimum-for-increasing-families) · [中文证明](minimum-zh.md#7-递增族的精确下确界) · [Output](barrier.txt)

There are 23 further statements in the audit. The equivalence in [ShadowLift](../formal/Frankl/ShadowLift.lean) applies to arbitrary families on nonempty finite grounds. [ShadowProduct](../formal/Frankl/ShadowProduct.lean) checks the half bound for each coordinate, strict density below one third, the extension by one coordinate and both the size and weight recursions. [ShadowBarrier](../formal/Frankl/ShadowBarrier.lean) gives the error estimate and witnesses above every fixed row count. The theorem `Frankl.Avoidance.limit` computes the infimum over increasing families satisfying the internal condition. It uses no finite enumeration. These examples have abundant elements.

Run

```sh
python3 -IBS average/barrier.py | diff -u average/barrier.txt -
```

The [program](barrier.py) enumerates every family, including the empty family, on each labelled ground of size one through four. A direct check computes the union of rows contained in each possible set. Membership of a point in this union determines its upper shadow. The recursive check counts supersets directly on the two faces and tries every admissible deletion. It checks that no two admissible deletions lead to different answers. On four points 44 of 65,536 families pass and 11 of the passing families are nonempty and increasing. The program checks nine increasing examples through twelve points by testing all one-coordinate extensions, one chosen point on each nonempty subground, both count formulas, the strict lower bound, and the error estimate for $t\ge4$. All comparisons use integers.

## Level sets and parity

[English proof](levels.md) · [中文证明](levels-zh.md) · [Lean conclusion](../formal/Frankl/MeanCriterion.lean) · [Exact arithmetic](levels.txt)

The $8/5$ proof adds 111 audited statements across 20 files. In `Frankl.LevelGap`, `abundant` and `augmented` give the two mean criteria, with `abundant_integer` and `augmented_integer` their integer versions. Each concludes that some element occurs in at least half the original rows. These statements assume union closure, a nonempty row and the applicable test. They require no finite enumeration, external numerical certificate, conjectural estimate or 731-row lower bound.

1. [LevelSegments](../formal/Frankl/LevelSegments.lean) integrates affine bounds over a height interval. [LevelCrossing](../formal/Frankl/LevelCrossing.lean) gives the alternatives at reciprocal heights. [HeightPayment](../formal/Frankl/HeightPayment.lean) and [LayerPrice](../formal/Frankl/LayerPrice.lean) retain the capped variation in the transfer inequality and apply the two boundary estimates on disjoint intervals.
2. [PriceInterpolation](../formal/Frankl/PriceInterpolation.lean) and [LayerMix](../formal/Frankl/LayerMix.lean) justify the nine class sizes, including 3 separately, and the unbounded tail. [LayerTwo](../formal/Frankl/LayerTwo.lean), [LayerOne](../formal/Frankl/LayerOne.lean), [LayerZero](../formal/Frankl/LayerZero.lean) and [LayerExtra](../formal/Frankl/LayerExtra.lean) prove 117 comparisons in 13 mixtures. The proof works symbolically with affine bounds on entry rates. [SmallLevel](../formal/Frankl/SmallLevel.lean), [LayerCases](../formal/Frankl/LayerCases.lean) and [LayerCaps](../formal/Frankl/LayerCaps.lean) cover the smaller shadows, select a mixture and prove the uniform estimates.
3. [EvenLimits](../formal/Frankl/EvenLimits.lean), [LevelTable](../formal/Frankl/LevelTable.lean) and [MeanEnvelope](../formal/Frankl/MeanEnvelope.lean) check the rounded recursion, base cases and dense range. [MiddleWidth](../formal/Frankl/MiddleWidth.lean) and [LevelIncrement](../formal/Frankl/LevelIncrement.lean) prove the increment at reciprocal density at least 16. [LevelInduction](../formal/Frankl/LevelInduction.lean) closes the induction. [MeanCriterion](../formal/Frankl/MeanCriterion.lean) excludes equality and applies the internal row lemma.

Run the [minimum shadow commands](#minimum-shadow) and

```sh
python3 -IBS average/levels.py | diff -u average/levels.txt -
```

The [Python program](levels.py) uses rational arithmetic and bit counts. It tests each of nine class sizes at four vertices for each of eleven mixtures and at a single vertex for each of the remaining two. The 414 margins include zero. It also checks all 5,888 combinations through class size 128, verifies the slope bound at infinity, and detects two deliberately invalid modifications. It recomputes the recurrence with parity, the logarithm comparisons by powers, the upper and lower bounds at the interval endpoints and the examples. It compares all 30 data rows of each article with those calculations.

The extended [C++ enumeration](minimum.cpp) checks the integer criterion with each row count of at least five and the low-dimensional inequalities. For each nonzero minimum shadow it verifies the improved upper-face scores. Where $7h\ge N$ in the notation of the proof, it computes the boundary of every prefix of the classes ordered by size, taking equal sizes together. It checks (4) directly at zero and at the reciprocals of $1,2,3,4,8,16,32,64$. The [counts](minimum.txt) include 20,235,462 choices of a minimum on six points across 18,081,127 labelled nonempty families of nonempty rows satisfying the internal condition. These finite checks supplement the arbitrary-dimensional proof.

## Average size preprint

The [15-page preprint](../docs/frankl-average-v1.pdf) ([TeX](../docs/frankl-average-v1.tex)) cites [revision b9f114a6](https://github.com/shenhuang343/frankl/tree/b9f114a64c9e790c19724d04522aef0ea55107f3b2d584a020aedac24547c4bf). Its Theorems 1 and 2 are covered by [Level sets and parity](#level-sets-and-parity), Theorem 3 by [Increasing families](#increasing-families). The [table comparison](check_preprint.py) reads the TeX and compares the four tables, the example for row 2C at class size 3, and the two integer thresholds with the rational program. It does not check the prose.

From the repository root use

```sh
set -e
python3 -IBS average/check_preprint.py
d=$(mktemp -d)
p=frankl-average-v1
cp "docs/$p.tex" "$d"
export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
(
  cd "$d"
  for i in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
      -file-line-error "$p.tex" > build.log
  done
)
cmp "$d/$p.pdf" "docs/$p.pdf"
```

Byte comparison depends on the TeX engine, packages and fonts. The archived PDF has SHA-256 `a353ab3b4eb35ba294e6228ed5a9a846b10e566d15548dce515a39e1a29b0d80`.

## Largest increasing subfamily

[English](inside.md) · [中文](inside-zh.md) · [Bound](../formal/Frankl/InsideBound.lean) · [Supremum](../formal/Frankl/InsideSharp.lean)

The 42 statements in `Frankl.FullRows` cover the following steps.

* [FullRows](../formal/Frankl/FullRows.lean) recovers a row from an immediate missing superset, identifies both faces of the increasing part and proves the product lower bound. [InsideBound](../formal/Frankl/InsideBound.lean) proves both integer bounds in all dimensions at least three.
* [FreeDirection](../formal/Frankl/FreeDirection.lean) proves preservation of the internal test without the empty row. [FreshBlock](../formal/Frankl/FreshBlock.lean) builds the two faces and counts their overlap. [InsideSharp](../formal/Frankl/InsideSharp.lean) uses integer bounds on the iteration to prove that the supremum is $7/15$ above any fixed row cutoff. The prose uses closed forms for the same iteration. The Lean statement uses natural numbers as labels for the examples. Condition (1) in Lean quantifies over all finite grounds, equivalently over all subgrounds of the support since an unused point has empty shadow.
* [SixInternal](../formal/Frankl/SixInternal.lean) proves closure, the internal condition, the counts, existence of an abundant element and the exact mean gap of the six-row family. This gives an upper limit for an induction with these assumptions starting at five rows.

In addition to the [minimum shadow commands](#minimum-shadow), run

```sh
python3 -IBS average/inside.py | diff -u average/inside.txt -
```

[Python](inside.py) independently enumerates the families in dimensions three through five including those containing the empty row, and tests all 21,870 splits, including nonminimal ones. It checks both global counts, the overlap and injection identities, the minima of total size at five through nine rows on five points and 256 instances of the exact recurrence. It constructs the families explicitly when the cube has at most 1,024 points. The [C++ search](minimum.cpp) verifies both integer bounds for nonempty families of nonempty rows through six points after adjoining the empty row. This stronger check covers the original count too, since that row does not belong to the increasing part. These finite computations are separate from the formal proof.

## The six-row minimum

[Proof](sharp.md) · [中文](sharp-zh.md) · [Exact transcript](check_mean.txt) · [Exhaustive transcript](all_faces.txt)

The result for arbitrary dimension combines a mathematical proof of the local reduction, finite rational certificates and a Lean proof from five explicitly stated inequalities. Run from the repository root with Python 3.10+ and a C++20 compiler.

```sh
set -eo pipefail
python3 -IBS average/check_mean.py | diff -u average/check_mean.txt -
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all average/all_faces.cpp -o "$d/faces"
"$d/faces" | diff -u average/all_faces.txt -
```

**What each check establishes**

* [check_mean.py](check_mean.py) runs two existing, separate implementations of the grid comparison on 556 leaves. There are 75 new leaves in [four certificates](faces/) and 481 in [the reused table P](../layers/sections/P.json). The inputs to the comparison are [equations (6) and (7)](../layers/README.md#4-the-score-and-five-certificates). [verify.py](../layers/verify.py) uses forward maxima with outward integer rounding at scale $10^{13}$, testing the reward through 2048. [exact.py](../layers/exact.py) uses exact rationals, a backwards maximum and a tail starting beyond 4096. It computes the boundary minorant by a separate formula and counts the ones by binary periods. They share the witness trees and the mathematical reduction. The script also checks logarithmic comparisons by powers, all margins in the finite tables, the four total-size examples and the first three block examples.
* [all_faces.cpp](all_faces.cpp) is an independent finite check directly on the definition of [FaceRule](../formal/Frankl/MeanFaces.lean). For each possible up-set $H$ of size at most one third of the cube the minimal rows and their nonempty unions are forced in $B$. Every remaining subset of $H$ is considered. The up-sets are grown from the empty family by adding one point whose proper supersets are already present. This reaches every up-set. Permutations reduce each layer to representatives, weighting counts by the actual number of distinct images. For a given $B$ the largest possible $A$ consists of all $X$ with $X\cup Y\in B$ for every $Y\in B$. Forbidding the equality $X\cup Y=Z$ deletes the interval $[Z\setminus Y,Z]$. Containment of $B$ in this largest $A$ is equivalent to union closure of $B$. Condition (5) is easiest at the largest $A$. One test therefore suffices for all lower faces. In dimension six there are 42,471,811 labelled union-closed choices for $B$ with the shadow cap, of which 36,790,928 admit a lower face. Counts include the empty choice. The columns `q` and `r` measure twice the unnormalized scores at $3/2$ and $5/2$, respectively. The stronger observed sign of `q` fails in dimension eight.
* The 74 audited statements in `Frankl.SharpMean` include the unconditional [small-count bounds](../formal/Frankl/SixRows.lean) and the [classification](../formal/Frankl/SixUnique.lean) of all six-row families of weight 18 under the internal condition. [MeanFaces](../formal/Frankl/MeanFaces.lean) defines `FaceRule` and derives the two dense scores under it. [MeanKnots](../formal/Frankl/MeanKnots.lean), [MeanSlope](../formal/Frankl/MeanSlope.lean) and [MeanIncrement](../formal/Frankl/MeanIncrement.lean) prove the logarithmic estimates, endpoint comparisons and increment bounds. [MeanInduction](../formal/Frankl/MeanInduction.lean) includes the extra cost after six rows. [MeanTest](../formal/Frankl/MeanTest.lean) gives both forms of the criterion and [MeanMinimum](../formal/Frankl/MeanMinimum.lean) identifies the minimum over families on finite types, subject to `FaceRule`.

**Scope.** The complete implication from the local estimates is formal. The implication to `FaceRule` from the delayed transfer argument and the 556 leaves is established in the text with executable checks, outside the Lean kernel. The checks on cubes through dimension six are supplementary. The [earlier $8/5$ theorem](../formal/Frankl/MeanCriterion.lean) has no external certificate input.

## Seven quarters

[Proof](quarter.md) · [中文](quarter-zh.md) · [Small counts and equality cases](triples.md) · [Lean theorem](../formal/Frankl/QuarterTest.lean)

Run the commands for [the six-row minimum](#the-six-row-minimum) and then the following from the repository root.

```sh
set -eo pipefail
for f in projected projected_exact check_specs check_quarter
do
  python3 -IBS "average/$f.py" | diff -u "average/$f.txt" -
done
```

* [projected.py](projected.py) and [projected_exact.py](projected_exact.py) independently check 1,150 more certificate leaves, for 1,706 in total when the earlier five estimates are included. The tables [list the witnesses](projection/) and the two runs report the worst bounds from [outward rounding](projected.txt) and [rational arithmetic](projected_exact.txt). The lower and upper limits on $z_1$ are included in the grid. The scripts use separate formula implementations as described above. [check_specs.py](check_specs.py) compares the 19 statements in the two versions of the table, the hypotheses in the Lean structure and the JSON headers. It also counts the actual leaves. [all_faces.cpp](all_faces.cpp) now checks all 24 inequalities directly through dimension six, using the definition of the increasing part for each upper face.
* [check_quarter.py](check_quarter.py) checks the margins, the four-height calculation and the small cases by exact arithmetic. For the equality classification it visits all $\binom{10}{3}2^5=3840$ candidates left by the proof, checking union closure and the internal condition directly on each of the 31 nonempty subgrounds as needed. It compares the outcome to the graph rule, then canonicalizes by all 120 permutations. The [transcript](check_quarter.txt) gives the 810 labelled successes in 13 orbits. The stress test on class sizes through 4096 supplements the all-size proof.
* The 112 audited statements in `Frankl.QuarterMean` include [the projection inequality and the precise assumptions](../formal/Frankl/ProjectedCaps.lean), [the dense induction](../formal/Frankl/QuarterInduct.lean), [the four-height gain](../formal/Frankl/QuarterCuts.lean), [the ten-row cutoff](../formal/Frankl/QuarterBound.lean) and [both counting conventions](../formal/Frankl/QuarterTest.lean). [QuarterMinima](../formal/Frankl/QuarterMinima.lean) gives the exact minima assuming the local estimates. [TripleLimit](../formal/Frankl/TripleLimit.lean) and [TripleSlack](../formal/Frankl/TripleSlack.lean) give the triple bound, $w\ge4m-6$, its equality characterization for $m\ge5$ and $w\ge4m-5$ for $m\ge10$, with no certificate assumptions.

**Scope.** The [rule](../formal/Frankl/ProjectedCaps.lean) contains precisely the earlier five and the additional nineteen inequalities. Its derivation via the delayed transfer argument and the grid checks is outside the Lean kernel. The graph description and orbit enumeration after the formal equality characterization are also separate. The certificate checks and low-dimensional enumeration do not constitute independent human peer review.

## Sharp densities

[Sharp constants](profile.md) · [中文](profile-zh.md) · [Extension to one fifth](endpoint.md) · [中文](endpoint-zh.md) · [Lean theorem](../formal/Frankl/DyadicDensity.lean)

From the repository root, run the [earlier direct test of upper faces](#the-six-row-minimum) and the following.

```sh
set -eo pipefail
for f in check_endpoints check_models
do
  python3 -IBS "average/$f.py" | diff -u "average/$f.txt" -
done
```

* [check_models.py](check_models.py) generates the two faces from bit masks. It records the largest subrow at every cube point by the subset union transform. Each nonzero value must belong to the family. This is equivalent to union closure, since the union of two rows is itself a cube point at which that union must be the largest subrow. It also checks closure directly by pairs through twelve points. For the internal condition it records the shadows in deletion order. It additionally tests all 255 nonempty subgrounds on eight points. Ten examples, six at exact target density, run through twenty points. The program compares their totals with a separate formula using bit periods, verifies the loss bounds for the filled parameters through $t=120$ and checks the unfilled count formulas through $t=4096$ for the stated arithmetic inequalities. The [decimal values](check_models.txt) illustrate convergence.
* [check_endpoints.py](check_endpoints.py) compares the two tables with [SmallFirst](../formal/Frankl/DenseEdge.lean), [Plan](../formal/Frankl/DenseScores.lean) and the [certificate headers](endpoints/). It replays both projected checks above on 370 leaves across eight estimates and verifies the logarithmic and small-case comparisons by powers. See [the exact transcript](check_endpoints.txt). The [direct upper face test](all_faces.cpp) includes these inequalities through dimension six.
* The 116 audited statements in `Frankl.DenseLimit` include [the singleton class identity](../formal/Frankl/SingletonLevel.lean), [the analytic part of the score estimate](../formal/Frankl/TenthScore.lean), the [unfilled counts](../formal/Frankl/DenseExample.lean), [filling](../formal/Frankl/FillUpper.lean), [nested segments](../formal/Frankl/NestedModels.lean), [exact densities](../formal/Frankl/DenseFill.lean), [errors](../formal/Frankl/DenseProfile.lean) and [the sharp constants](../formal/Frankl/DyadicDensity.lean). The Lean construction permits arbitrary appropriate fillings. The executable check chooses a particular binary segment.

**Scope.** The infinite sequence in `DenseLimit.sharp` and `DenseLimit.optimal` needs no external score assumptions. The wider result in `DenseLimit.fifth_infimum` has eight explicit assumptions. [DenseRange](../formal/Frankl/DenseRange.lean) derives the lines in dimensions at least seven, [DenseSix](../formal/Frankl/DenseSix.lean) handles six points, and [DensePower](../formal/Frankl/DensePower.lean) finishes the proof given those inputs. The derivation of the eight assumptions from the delayed transfer estimate and certificate tables remains outside Lean.

## Limiting densities

[Proof](spectrum.md) · [中文](spectrum-zh.md) · [Formal equivalence](../formal/Frankl/FourLimits.lean) · [Formal infima](../formal/Frankl/PlateauValues.lean) · [Direct checks](check_spectrum.txt)

The 43 additional statements under `Frankl.SharpGap` include the two alternatives for the binary edge boundary, the upper face estimates, the two quantitative losses and the infima on the indicated intervals. `Approaches x` in [FourLimits](../formal/Frankl/FourLimits.lean) requires approximation to within every positive tolerance and above every prescribed minimum row count. As $R_4<2/3$ for $s\ge6$, its one-sided condition on $R_4$ is equivalent to convergence along a sequence. `classification` proves the equivalence in both directions. These proofs have no external hypotheses on scores or numerical tables.

From the repository root with Python 3.10 or later, run

```sh
python3 -IBS average/check_spectrum.py | diff -u average/check_spectrum.txt -
```

The direct check forms all 699,061 cardinality and dimension pairs through dimension 20 with density at most one third. It sums bit counts, verifies the recurrence above density one quarter, and checks both alternatives as a disjunction at each of eleven indices. It also checks the constants in the logarithmic comparison, generates ten finite examples, and checks the losses for the first 101 intervals on each. These computations are supplementary tests only.

The proof of `first_plateau` replaces the estimate `SmallFirst` for the interval of minimum densities from $10/37$ through $5/16$. The earlier [proof down to one fifth](endpoint.md) retains eight explicit hypotheses in its statement. In particular, a formal proof of the first interval alone does not certify all the lower densities.

## Nine fifths

[Proof](signed.md) · [中文](signed-zh.md) · [Lean theorem](../formal/Frankl/NineFifths.lean) · [Arithmetic transcript](check_signs.txt)

Run the checks under [Seven quarters](#seven-quarters), including the commands they reference, and then run the following from the repository root.

```sh
set -eo pipefail
python3 -IBS average/check_signs.py | diff -u average/check_signs.txt -
```

* [check_signs.py](check_signs.py) checks 26 further estimates using both [outward rounding](projected.py) and [exact fractions](projected_exact.py) on the same [1,031 leaves](increments/). Together with the 24 earlier estimates, there are 2,737 leaves. Both programs depend on the mathematical argument in [the delayed transfer proof](../layers/README.md#4-the-score-and-five-certificates).
* The script compares the hypotheses and intervals in the two expositions with [RateGrid](../formal/Frankl/RateGrid.lean) and [WindowValues](../formal/Frankl/WindowValues.lean). It checks the interval endpoints, the five-height calculation and the integer examples with rational arithmetic and integer powers. [all_faces.cpp](all_faces.cpp) also checks the 26 additional estimates directly through dimension six. The counts in [all_faces.txt](all_faces.txt) are unchanged.
* The 101 statements under `Frankl.SignedGap` include the [fibre inequality](../formal/Frankl/FibreBias.lean), [short cases](../formal/Frankl/MissingRows.lean), [final two steps](../formal/Frankl/StopWindow.lean), [three sparse regions](../formal/Frankl/OutsideRate.lean), [fifteen cells](../formal/Frankl/RateCells.lean), [twelve increments](../formal/Frankl/AllRates.lean) and [both conventions](../formal/Frankl/NineFifths.lean). All numerical comparisons after the local estimates are part of the Lean proof. The twenty-six new hypotheses restrict the shadow density only.

**Scope.** The implication from the fifty local estimates is formalized. Their derivation and certificate checks remain outside Lean. The exhaustive checks in low dimensions supplement the general argument. The research draft has not undergone independent human peer review.

## Eleven sixths

[Proof](adjacent.md) · [中文](adjacent-zh.md) · [Lean theorem](../formal/Frankl/ElevenSixths.lean) · [Arithmetic transcript](check_pairs.txt)

Run the checks under [Nine fifths](#nine-fifths), then run the following from the repository root.

```sh
set -eo pipefail
python3 -IBS average/check_pairs.py | diff -u average/check_pairs.txt -
```

[check_pairs.py](check_pairs.py) compares the four tables in both expositions and the corresponding Lean parameters. It bounds logarithms with rational arithmetic, solves the linear systems for positive multipliers, checks each combination and verifies the grid cover. It also checks the small cases and the total size thresholds.

The 145 statements in `Frankl.AdjacentGap` include [the short-count argument](../formal/Frankl/ShortColumns.lean), [the incidence inequality](../formal/Frankl/PairedRows.lean), [eight windows](../formal/Frankl/PairWindows.lean), [the increments](../formal/Frankl/PairRates.lean), [supporting planes](../formal/Frankl/SlicePlanes.lean), [22 linear proofs](../formal/Frankl/PairCases.lean), [coverage](../formal/Frankl/PairCover.lean) and [both counting conventions](../formal/Frankl/ElevenSixths.lean). The larger counterexample row bounds are unnecessary for this argument.

**Scope.** The Lean theorems use `Frankl.SignedGap.Inputs`, the same 50 local estimates as the 9/5 proof. Their derivation and the checks on 2,737 leaves are external. The new arithmetic and coverage arguments are in Lean. The research draft has not undergone independent human peer review.

## Refinement

[Exact mean gap](refinement.md) · [中文](refinement-zh.md) · [Quantitative stability and limiting densities](concentration.md) · [中文](concentration-zh.md)

Run the checks under [Eleven sixths](#eleven-sixths) and [Sharp densities](#sharp-densities), including the earlier estimates they use. Then run the following from the repository root.

```sh
set -eo pipefail
python3 -IBS average/check_refinement.py | diff -u average/check_refinement.txt -
python3 -IBS average/check_concentration.py | diff -u average/check_concentration.txt -
```

The 78 statements in `Frankl.SmallBlocks` include [the transfers for every class size](../formal/Frankl/ClassRefinement.lean) and [the exact level interpretation](../formal/Frankl/BlockLevels.lean), both unconditional. [BlockCharts](../formal/Frankl/BlockCharts.lean) takes 50 bounds from `SignedGap.Inputs`, the seven in `DenseLimit.Plan` and 33 in `SmallBlocks.Charts`. The remaining estimate P11 from the density proof follows in Lean by `DenseLimit.from_quarter`. [SharpGlobal](../formal/Frankl/SharpGlobal.lean) proves the strict bound and the infimum for each fixed minimum count, under those hypotheses. The nine-row example and the approaching families are proved without the bounds.

[check_refinement.py](check_refinement.py) compares the entries in the two languages with all 33 Lean hypotheses, the [certificate headers](refinement/) and the new [direct small-face tests](all_faces.cpp). In the latter, classes are counted using the incidence patterns of the rows contained in each cube point. The script also checks 2,000 additional leaves in two ways, first with outward rounding on the grid and then with an independent rational implementation. It reports [both upper bounds](check_refinement.txt) for each estimate. The new constraint on the second level is included in both calculations. The first propagates its lower endpoint to later levels immediately. The second imposes it only on level two and uses monotonicity. The 90 local inequalities account for $2737+332+2000=5069$ certificate leaves. The derivation of the certificate tests and their verification are external to Lean. The tests of all eligible faces through six dimensions provide a separate finite cross-check.

The three supporting lines have a [Lean proof](../formal/Frankl/BlockAssembly.lean) with seventeen cases. The independent rational calculation in `check_refinement.py` uses 474 boxes. The [middle line](../formal/Frankl/BlockLine40.lean) has a stronger alternative used in the stability analysis.

The 44 statements in `Frankl.MeanStability` use the same hypotheses for necessity. [MeanConcentration](../formal/Frankl/MeanConcentration.lean) proves the finite error bound. [DefectSpectrum](../formal/Frankl/DefectSpectrum.lean) and [MeanModels](../formal/Frankl/MeanModels.lean) give the classification, including constructions with no unused columns. The constructions satisfy the one-sided approximation condition without any of the 90 inputs. [check_concentration.py](check_concentration.py) uses exact powers and rational arithmetic for the [endpoint and small-count comparisons](check_concentration.txt). It checks the effect of 64 successive top-row additions for each of six starting sizes and constructs all the rows in the two smaller starting cases.

## Fifteen eighths

[Proof](weighted.md) · [中文](weighted-zh.md) · [Lean statements](../formal/Frankl/FifteenEighths.lean)

Run the checks for [the exact internal gap](#refinement) and its prerequisites. From the repository root run

```sh
set -eo pipefail
python3 -IBS average/check_weighted.py | diff -u average/check_weighted.txt -
```

Use the same command with `--verbose` after the script name and omit the pipe to print the multipliers for all 88 regions. The standard-library script checks the numeric tables against both texts, recovers all coefficients of 53 planes and 43 affine trace bounds, compares them and the region endpoints with Lean, and walks the [split tree](weighted.json). The rational linear systems are solved from scratch. It checks the sign of each multiplier and each row of the resulting vector identity, including the five contradictions. No solver is needed to check the certificates.

The 270 selected statements in `Frankl.WeightedGap` cover the deletion path, elementary entropy estimates, five density intervals for each of ten face ratios, and both choices of reference columns. The explicit case proofs use [the linear estimates](../formal/Frankl/TraceLines.lean), [the region bounds](../formal/Frankl/TraceRegion.lean), [the cover](../formal/Frankl/TraceCover.lean) and [the final comparison](../formal/Frankl/WeightedRoot.lean). The same 90 local estimates and 5,069 leaves as in [Refinement](#refinement) remain external. The manuscript has not undergone independent human peer review.
