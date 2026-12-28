# Research guide to Frankl’s union-closed sets conjecture

[Overview](README.md) · [中文研究索引](README.zh.md) · [Technical note](https://shenhuang343.github.io/frankl/Frankl-union-closed-sets.pdf) · [Verification](#reproduction) · [Citation](README.md#citation)

## Scope and dependencies

These research drafts give partial results on Frankl’s union-closed sets conjecture. They have not undergone human peer review. The [geometric audit](audit/density-zh.md) gives written proofs of the steps taken from Long v2, with [selected lemmas verified in Lean](formal/README.md). The finite-size argument uses Dumitru v2, Propositions 2.2 and 2.3. The [entropy audit](audit/entropy-zh.md) traces the proof through Shao–Zhou v1 and includes [new numerical checkers](audit/entropy/README.md). Dumitru’s Lean project retains an explicit `EntropyInputs` hypothesis. The [1590 separately checked statements](formal/README.md) cover the quantitative binary entropy bound, the two reductions from pointwise tests to bounds for column distances, selected lemmas and the full finite signal, shared-threshold and representative count theorems. The other proofs still include written arguments.

## Counterexample size and ground sets

The [19-page draft](docs/frankl-projections-v1.pdf) ([TeX](docs/frankl-projections-v1.tex)) presents the rank estimate in Section 2, the size and degree bounds in Sections 3–4 and the stronger projection bounds in Sections 5–6. The commands in Section 7 use [this revision](https://github.com/shenhuang343/frankl/tree/7eae5bef290ca57fe8a057e341245ee8175aaf35fe9df0231cfe422629d2de79). To build this PDF with pdfLaTeX, run the following in a temporary directory with the TeX file.

```sh
export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
for i in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error frankl-projections-v1.tex || exit 1
done
```

- The [two-base theorem](rows/cover.md) applies to every number of complete edges. It bounds the original degree of any other column missed by two selected bases. The [Lean proof](formal/Frankl/TwoBases.lean) includes the score estimate and the equality case.
- [Three-mark completion](rows/three-marks.md) lowers the exterior degree gap from six to four by allowing a second addition at a larger base. The [Lean proof](formal/Frankl/ThreeMarks.lean) includes the projected fourth-degree bound with the seven-row tie.
- The [edge signature argument](rows/signatures.md) treats a projected maximum that shares no generator with the removed point. It uses shattering and several disjoint deletion lists, giving seven edges and four through each specified other tight point in the exactly-three case. The [Lean proof from minimality](formal/Frankl/MinimumProjection.lean) is independent of the row-count certificates.
- The [five-edge result](rows/bottom.md) forces eight common points, plus a pair of high-degree columns with identical restrictions to the lower face. The [formal statements](formal/Frankl/FiveBottom.lean) record the structural assumptions and local inputs explicitly. See also [two-mark completion](formal/Frankl/TwoMarks.lean) and [reproduction](rows/verification.md#five-complete-edges).
- The [matching theorem](rows/matching.md) gives a combinatorial consequence of the shadow test. Each requested label can specify its own face. A missing coordinate can be sent to a new incidence only if the requested coordinate forces the assigned one within the destination row. See the [Lean proof](formal/Frankl/LabelExtension.lean), [one unit per uncovered hole](formal/Frankl/RankDefect.lean) and [independent count](rows/verification.md#labelled-matchings).
- The [shorter proof from 653 to 701](rows/bridge.md) uses one interval on fifteen columns and no separate analysis at six or seven edges. Its [checks](rows/verification.md#one-interval-on-fifteen-columns) need only orders through nine bases.
- [Two deleted columns](rows/double.md) cost at least seventeen rows on sixteen columns in a globally minimal counterexample. The proof uses the 701-member bound and counts two projections over the same exterior. See the [two enumerations](rows/verification.md#two-deleted-columns).
- The [701-member argument](rows/ten.md) avoids the fifteen-point exclusion and gives third-largest degree at least 350. A [bound on every rank tail](rows/boolean.md) controls the number of fibres in a stopped projection. Two enumerations give [fifteen complete edges per direction](rows/orders.md) on fifteen columns under global minimality. Ten suffice for the size bound.
- The [685-member argument](rows/seventh.md) avoids the fifteen-point exclusion. It proves [seven complete edges per direction](rows/stopped.md) on fifteen columns under global minimality, then uses seven free positions and [10,128 suffix checks](rows/seventh-suffix.txt). The third-largest degree is at least 342.
- A [653-member lower bound without a fifteen-point exclusion](rows/fifteen.md) revisits the total entropy bound after individual ceilings decrease. This argument excludes sizes through 651 on fifteen columns and does not address larger sizes on that ground. See the [Hexagon 2612.10096v1](https://hexagonmath.org/2612.10096v1) preprint.
- An [alternative proof through fourteen points](rows/fourteen.md) uses 120 patterns on the last six columns and excludes all 216 remaining odd sizes by entropy. It also gives size ceilings of 2,545 for odd and 2,532 for even strict counterexamples on sixteen points, counting the empty row.
- The [conditional 701-member bound](rows/lift.md) raises the third-largest degree to 350. It increases the sampling weight of the empty row and uses contributions from other positions to bound one conditional entropy at a time. See the [rational audit](rows/lift-audit.txt) and [verification guide](rows/verification.md#extension-to-701).
- The [conditional 685-member bound](rows/eighth.md) rules out 16 more odd sizes and gives third-largest degree at least 342. It uses the probability of an all-zero prefix to choose between seven and eight free positions. See the [triple](rows/eighth-exact.txt) and [suffix](rows/eighth-suffix.txt) transcripts.
- The [conditional 653-member bound](rows/weighted.md) excludes the next six odd sizes and gives third-largest degree at least 326. See the [arithmetic and scope](rows/verification.md) and the [separate counts for internal restrictions](free/trace.md).
- An [alternative proof through thirteen points](rows/small.md) uses four density tables, the column estimate and five free positions. It removes the earlier small-ground input through thirteen, including the historical case trees. The conditional fifteen-point exclusion still has outside inputs.
- The [conditional 641-member lower bound](rows/range.md) now starts with the fourteen-point theorem. It proves the 601-member bound before using the conditional fifteen-point exclusion. See the [checker](rows/range.cjs) and [upstream audit](rows/upstream.md).

## Entropy and local restrictions

- The [nested pair calculation](free/pairs.md) gives a free seven among twelve through 750 rows, a free seven among thirteen through 2,478, a free eight among fourteen through 800 and a free nine among sixteen through 1,168. [Two exact calculations](free/verification.md#nested-pairs-in-exterior-fibres) use probabilities and expected pair counts. [Lean](formal/Frankl/ExternalPairs.lean) covers the underlying deletion counts, extensions and scoring.

- The [polynomial projection theorem](free/polynomial.md) bounds the number of distinct traces of nonzero rows on each transversal. Its [parity and residue consequences](formal/Frankl/RankPolynomial.lean) give [internal row counts](free/residues.md) on 12, 13 and 14 columns, with no cap on family size.
- The [seven- and eleven-column theorem](free/seven.md) gives a free five in every seven columns and a free six in every eleven, without a size restriction. Two programs check the seven-point covering and charge data. The implication from seven to eleven is proved in [Lean](formal/Frankl/Eleven.lean).

- The [binary entropy remainder](rows/golden.md) gives a two-variable correction and encloses its best coefficient for the stated form within $10^{-18}$. The [Lean proof](formal/Frankl/GoldenPair.lean) includes the equality cases of the Chase–Lovett inequality and the averaged estimate.
- [Free sets through 2,084 rows](free/balance.md) extends the earlier free half. Every 16 columns contain a free nine through 1,128 rows and every 18 contain a free ten through 1,754. The [large-order result](formal/Frankl/Transversal.lean) through 2,814 rows applies on at least 21 columns. The [integer and rational replays](free/verification.md#free-sets-through-2084-rows) cover the small orders.
- [Free sets through 900 rows](free/README.md) shows that in any strict counterexample of this size every choice of columns contains a subset of at least half its size containing no nonempty member. Every 18 columns contain a free ten. Through 770 rows every 16 contain a free nine. The proof includes its own local exclusions and [two rank computations](free/verification.md).

## Dense families and partition algebras

- The [two-downset estimate](envelope/lines.md) proves the large-parameter bound and nine rational section bounds directly from finite intersection-closed families in Lean.
- [Density and rigidity](envelope/README.md) proves a strict majority at augmented cube density at least $127947/3200000<1/25$, with partition algebras as the only exception. It includes increasing positive weights. See the [Hexagon 2612.10095v1](https://hexagonmath.org/2612.10095v1) preprint. The [1/17 note](density/README.md), [1/18 note](boundary/README.md), [1/19 note](layers/README.md), [1/20 note](joint/README.md), [1/21 note](flexible/README.md), [1/22 note](paired/README.md), [1/23 note](multiple/README.md) and [1/24 note](projection/README.md) give earlier stages of the argument. A [separate small-dimension proof](small/README.md) couples the later sections via a minimal nonempty row.

## Frequency and column bounds

- [A finite-size frequency bound](finite/README.md) adds $40420/(347071\ln N)$ to Dumitru’s constant, capped at $1/2$. It uses up to five coordinates and a submodular score for the cross-unions.
- [Near collisions and the size-to-column ratio](collision/README.md) gives a baseline near $6.224668907$ with a limiting correction coefficient above $22.2925$ in any growing sequence of strict counterexamples. The argument uses a [label extension](collision/labels.md), [unmarked returns](collision/returns.md) and a [clipped entropy inequality](collision/clipped.md). There is no explicit size cutoff.
- [Intrinsic rates and partial deletion](intrinsic/README.md) gives a conditional asymptotic rate at the unknown infimum $c<1/2$, a fractional Hamming bound and a stronger count for some strict counterexamples. It includes a [sharp variance correction](intrinsic/variance.md) for two or three independent factors in the specified ranges. The proof does not invoke Dumitru's numerical inequalities.
- [An explicit bound from one hidden omission](hidden/README.md) gives $p^*>\alpha+.26\ln(.6L+.4)/L$ for $L=\ln N$ and $\alpha=701604297/1735355000$. It uses a [hidden-label entropy comparison](hidden/labels.md), a sharp three-column estimate and [seven checked trees](hidden/verification.md). The [tail proof](hidden/calculation.md#4-unbounded-interval) corrects an earlier sign error below the baseline without changing the bound.
- [Finite bounds on the number of columns](dozen/README.md) proves $m>1+R D_0$ for a strict counterexample with $m$ rows, where $D_0$ dominates the distinct nonzero column count. The coefficients are 12 through 4,096 rows, 11 through 10,000 and 10 through 32,768. The [pair comparison](dozen/pair.md) is verified in Lean. The proof uses no previous size bound or numerical input from Dumitru or Shao–Zhou.
- [A column bound at every size](columns/README.md) gives $m>1+(1+1/(1-2p))D_0$ at $p=\alpha+.262\ln(1+L^2/(2L+40))/L$. It uses the hidden-label comparison, the [three moment bounds](formal/Frankl/Moments.lean) and a [discount for almost full rows](columns/tail.md). For a million rows it gives at most 123,225 distinct nonzero columns.
- [A size bound from maximal columns](blocks/README.md) gives $\log_2 m\le\kappa b^2+b\log_2 6$ for $b$ distinct maximal columns under a half cap, with $\kappa=1-h_2(1/4)$. The [asymptotic coefficient](blocks/forecast.md) is at most $\kappa/4<.047180469$. The proof also covers arbitrary partitions of the ground under the analogous block cap.

## Couplings, signals and common thresholds

- [Four-point uniform couplings](coupling/README.md) gives an entropy comparison simultaneously for all retained orders, with an explicit allowance for nonclosed supports. The [finite transfer](coupling/transfer.md) gives $\log_2 K+D_{\rm KL}>\eta^2\log_2 m/32$ for approximating the uniform row of a counterexample of maximum frequency $1/2-\eta$ by $K$ products of uniform factors on at most four points under the stated partition condition. Run `bash coupling/verify.sh` to replay both enumerations.

- [A frequency bound from short signals](signals/README.md) obtains $0.42024650111937058-o(1)$ when $I(X;B)=o(\ln N)$ and the signal makes each point either absent or at least half frequent. The [pointwise comparison](signals/scalar.md) attains Jiang's endpoint. [SignalFamily](formal/Frankl/SignalFamily.lean) proves the finite results from union closure in Lean, including an unconditional bound of $0.38288525996679779$ that is weaker than the resampling bounds.

- [Common thresholds](common/README.md) give $\log_2 k+D_{\mathrm{KL}}(p\Vert Q)\ge(1/h(1/2-\eta)-1)\log_2 N$ for the stated model when $p^*\le1/2-\eta$. Without a model assumption, a [count below the maximal columns](common/columns.md) gives $n-b\ge(\log_2 N-b)^2/[(1-h(1/4))b]$ for $\log_2 N>b$ and $p^*\le1/2$. [Lean and test coverage](common/verification.md).

## Reproduction

Run the [50 Python commands in the bilingual verification list](README.zh.md#reproduction) with Python 3.10 or newer. They use only the standard library and require no network access. They verify the finite certificates. The second verifier for the all-size bound needs GMP. Additional C++20 checks cover the eight-bit first-section lists and all nonempty intersection-closed families through dimension five. The analytic arguments and dependence on earlier work are explained in each note.
