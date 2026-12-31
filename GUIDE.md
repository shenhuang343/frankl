# Research guide to Frankl’s union-closed sets conjecture

[Overview](README.md) · [中文研究索引](README.zh.md) · [Technical note](https://shenhuang343.github.io/frankl/Frankl-union-closed-sets.pdf) · [Verification](#reproduction) · [Citation](README.md#citation)

## Scope and dependencies

These research drafts give partial results on Frankl’s union-closed sets conjecture. They have not undergone human peer review. The [geometric audit](audit/density-zh.md) gives written proofs of the steps taken from Long v2, with [selected lemmas verified in Lean](formal/README.md). The finite-size argument uses Dumitru v2, Propositions 2.2 and 2.3. The [entropy audit](audit/entropy-zh.md) traces the proof through Shao–Zhou v1 and includes [new numerical checkers](audit/entropy/README.md). Dumitru’s Lean project retains an explicit `EntropyInputs` hypothesis. The [7885 separately checked statements](formal/README.md) cover the quantitative binary entropy bound, the two reductions from pointwise tests to bounds for column distances, selected lemmas and the full finite signal, shared-threshold and representative count theorems. The other proofs still include written arguments.

## Frankl-completeness

The [12-page flow draft](docs/frankl-flow-v1.pdf) ([TeX](docs/frankl-flow-v1.tex)) proves the criterion for general prescriptions, gives the finite bounds, and explains a seven-point example. The twelve-point bound uses the connected triple classification. [Table checks and rebuilding](fc/verification.md#flow-preprint)

[The face criterion](fc/README.md) applies to arbitrary prescribed sets. At fixed nonnegative weights it replaces the stable tests in Poonen's criterion by $n$ flow problems. The [formal proof](formal/Frankl/FaceNetwork.lean) includes necessity of common weights for all extensions and the exact equivalence with flows. [Algorithms and examples](fc/algorithm.md) · [Scope and reproduction](fc/verification.md) · [中文证明](fc/proof-zh.md)

[Internal density at 31/128](fc/thirty-one.md). Five or more marks suffice for this test. The [strict majority gap](formal/Frankl/ThirtyOneGap.lean) covers $[31/128,1/4)$ for the extension's own internal rows. See [exact verification](fc/verification.md#density-at-31128).

[Exact threshold above a pair](fc/pair-optimum.md) and [all extremal projections](fc/pair-models.md). The largest failure count is $\lfloor L2^{n-2}\rfloor$ with $L=0.8447440417156256\ldots$. From seven marks the description is unique. [Counts through eleven](fc/pair-finite.md) · [Twelve to seventeen](fc/pair-second.md) · [Lean](formal/Frankl/PairAll.lean) · [Independent checks](fc/verification.md#the-exact-fixed-pair-threshold)

[The fixed-pair limits](fc/pair-limit.md) prove convergence for the maximum failure fraction and give explicit failures in every dimension from five marks. [The 433/512 criterion](fc/pair-433.md) gives matching counts through twelve. [Lean](formal/Frankl/PairLargest.lean) · [Checks](fc/verification.md#the-fixed-pair-limits) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1)

[The 217/256 bound](fc/pair-density.md) lowers the sufficient density over two specified marks, giving sharp integer thresholds through ten. [Lean](formal/Frankl/PairDensity.lean) · [Checks](fc/verification.md#the-217256-bound)

[Density on a face over a pair](fc/pair-face.md) suffices at $55/64$ in all dimensions. The corresponding integer threshold is sharp through eight marks. [Lean](formal/Frankl/PairFiftyFive.lean) · [Checks](fc/verification.md#density-over-a-pair)

[A non-FC family on seven marks](fc/seven-density.md) has at most 28 sets. The maximizer is unique up to relabelling. The proof combines a [Lean witness](formal/Frankl/SevenObstruction.lean) with an exhaustive [C++ search](fc/check_seven_density.cpp) outside Lean. [Strict majority and examples](fc/check_seven_traces.py) · [Reproduction](fc/verification.md#seven-column-maximum) · [Hexagon 2612.12142v1](https://hexagonmath.org/2612.12142v1)

Suppose a union-closed family contains [two triples sharing two points](fc/overlap.md). For each of the four points, count the sets that omit it and subtract the number that contain it. If all four differences are at least $k\ge1$, the family has at least $82+55k$ sets. [Blok's question](fc/overlap-size.md) has exact minima 201, 153 and 137 on ten, eleven and twelve points. The [exterior minimum](fc/overlap-exterior.md) recovers Frankl at each size. [Lean theorem](formal/Frankl/NearFrontier.lean) · [Checks](fc/verification.md#two-overlapping-triples) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1)

[The inclusive endpoint](fc/endpoint.md) completes the analytic proof at one quarter from five marks. Removing all free marks leaves a [list of four forms](formal/Frankl/QuarterShapes.lean) whenever every marked column has frequency at most one half. [Product](formal/Frankl/QuarterProduct.lean) · [Checks](fc/verification.md#inclusive-endpoint) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1)

[The quarter threshold](fc/quarter.md) gives a sharp dimension-independent strict bound. With two to four marks the conclusion can fail at equality. [Free coordinates](formal/Frankl/FourthFree.lean) · [Small counterexamples](formal/Frankl/FourthSharp.lean) · [Exact check](fc/check_quarter.py)

[Using three-column counts](fc/census.md) lowers the sufficient internal density to $39/148$ and extends the classification when every marked column occurs at most half the time. [55 identities](fc/triple-identities.md) · [Lean](formal/Frankl/TripleEquality.lean)

[The minimum size and all equality cases](fc/ninefold.md) for the least positive bias on one endpoint use a four-column counting argument and an explicit six-column construction. [Lean](formal/Frankl/FreshMinimum.lean) · [Classification](formal/Frankl/RayRigidity.lean)

[Simultaneous ties](fc/neutral.md) and [the exact list of universal multipliers](fc/multipliers.md) extend the strict majority criterion to integer targets. [Lean](formal/Frankl/UniversalCriterion.lean) · [Examples](fc/multiplier_examples.py)

[Prescribing every marked count relative to half](fc/bias.md) characterizes non-FC systems through exact common-parity vectors and gives a quadratic bound on the total number of columns for the all-minus-one target. [Lean](formal/Frankl/NearColumns.lean) · [Code](fc/bias.py) · [Two examples](fc/signed_seven.py) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1)

[Strict majority with prescribed internal rows](fc/atoms.md) is equivalent to failure of short-row deletion or completeness of the residual family. [Lean](formal/Frankl/PatternCriterion.lean) · [Finite examples](fc/check_atoms.txt)

[Internal density $11/40$](fc/sections.md) suffices for completeness on at least two columns. It also improves the strict majority interval to $[11/40,1/2)$ for the actual extension. [Lean](formal/Frankl/SectionEquality.lean) · [Identity table](fc/section-identities.md)

[Piecewise column weights](fc/prices.md) lower the sufficient internal density to $5/18$. The [equality cases](fc/equality.md) give strict majority in the interval $[5/18,1/2)$ for the internal density of the extension. [Lean](formal/Frankl/MarkedGap.lean) · [Exact identities](fc/identities.md)

[Internal density](fc/density.md) gives a sufficient condition $17/60$ for FC, with a second test involving just single columns and pairs. [Lean theorem](formal/Frankl/UnionDensity.lean) · [Large examples](formal/Frankl/SevenObstruction.lean) · [Small-ground counts](fc/verification.md#internal-density)

[Two finite programs](fc/bracket.md) enclose the threshold. The proof connects copies of dense tables by shifting one incidence around a cycle. [Lean upper bound](formal/Frankl/FloorMinimum.lean) · [Exact checks](fc/verification.md#two-finite-programs)

[Relative margins](fc/relative.md) give an explicit grid size for every error. The proof uses a [directed covering lemma](fc/relative.md#2-a-directed-covering-lemma-with-sharp-radius) with an optimal worst-case radius. [Lean theorem](formal/Frankl/UniformGrid.lean) · [Checks](fc/verification.md#relative-margins)

[One price function](fc/shares.md) permits independent weights on each row. The [Hexagon 2612.10849v1](https://hexagonmath.org/2612.10849v1) preprint covers the scalar formula and computability. The sharper grid estimate and upper program above are separate results. See [the two minimum statements](fc/verification.md#independent-weights) and [a four-step path at denominator 61](fc/shares.md#6-all-triple-grids). [Generate an LP](fc/share_program.py)

[Computing the threshold](fc/computable.md) uses bounded positive integer weights to approximate the average degree supremum at any uniformity. Start with the [four exact values for triples](fc/computable.md#7-triple-systems-as-an-exact-test) for a small example. [Program](fc/weight_program.py) · [Lean estimate](formal/Frankl/MeanInterval.lean)

[Short choices on quadruples](fc/quad.md) let the degree calculation use a subset of each edge. The [Lean interval](formal/Frankl/NewSmall.lean) contains the threshold between $496/219$ and $41582595066/18359860091$. There are also [integer checks](fc/check_quads.txt) at $k=5,6,8$.

[The exact supremum in Lean](formal/Frankl/ExactAverage.lean) takes the lower construction all the way from integer counts to connected linear systems and non-FC approximants. [Short proof](fc/lift.md) · [Scope](fc/verification.md#sharpness-in-lean)

[Sharp average degrees](fc/central.md) gives an exact class starting with seven-element sets. It includes explicit counts at the smallest possible size and a stability theorem. See the [Hexagon 2612.10848v1](https://hexagonmath.org/2612.10848v1) preprint. [Lean sufficient condition](formal/Frankl/CentralArithmetic.lean) · [Check an actual system on 9,068 points](fc/check_seven.py) · [Scope](fc/verification.md#exact-averages)

[The second correction to the average degree bound](fc/second.md) gives relative error $O(2^{-k})$ in the simple formula for $U-\tau_k$ and absolute error $O(k^2/32^k)$ in the full threshold. [Uniform estimate in Lean](formal/Frankl/RateControl.lean) · [Scope](fc/verification.md#second-correction)

[The integer correction to the average degree bound](fc/integer.md) brings the sufficient average to within $O(1/(k8^k))$ of the supremum for non-FC linear systems. The size of the first correction oscillates with $k$. [Strict improvement in Lean](formal/Frankl/DegreeCorrection.lean) · [Scope](fc/verification.md#integer-correction)

[The average degree of a non-FC linear system](fc/threshold.md) has an improved upper bound at every uniformity $k\ge4$. For quadruples the sufficient average is $34/15$. [Mixed sizes in Lean](formal/Frankl/RayleighPrice.lean) · [Uniform bound](formal/Frankl/OptimalShift.lean) · [Scope](fc/verification.md#average-degree)

[Twelve new points on triple systems](fc/triples.md) suffice for every number of non-FC components. [Formal construction](formal/Frankl/TwelvePoints.lean) · [Classification check and scope](fc/verification.md#triple-extensions)

[Finite extensions for every non-FC system](fc/witness.md) need at most $n^2+1$ points including the original $n$. [Formal proof](formal/Frankl/SmallWitness.lean) · [Constructor](fc/extension.py) · [Checks and scope](fc/verification.md#finite-extensions) · [中文](fc/witness-zh.md)

[Strict counterexamples to both restricted tests](fc/degree.md) attain the smallest possible maximum degree. They use two degree values even when the incidence graph is required to have arbitrarily large girth. [Lean theorem with local counts](formal/Frankl/MixedCounts.lean) · [Computations and scope](fc/verification.md#degree-counterexamples) · [中文](fc/degree-zh.md)

[Minimal FC systems at every rank from four onward](fc/critical.md) use two adjacent degrees and allow arbitrary incidence girth. The [Hexagon 2612.10850v1](https://hexagonmath.org/2612.10850v1) preprint covers both the minimal systems and the strict counterexamples above. [Classification at equality](formal/Frankl/TightCriterion.lean) · [Constructing the examples](fc/critical.py) · [Checks and scope](fc/verification.md#minimal-systems) · [中文](fc/critical-zh.md)

[The degree threshold and small subfamilies](fc/sparse.md) give regular FC systems in which every subfamily up to a fixed fraction of the size fails the restricted inequalities. The [formal argument](formal/Frankl/RegularThreshold.lean) takes a finite expansion condition as input. The existence proof uses a random construction. Also see the [local solver and independent checker](fc/components.md) · [Verification](fc/verification.md#sparse-systems) · [中文](fc/sparse-zh.md)

[Uniform counterexamples](fc/uniform.md) separate this criterion from the two restricted tests of Morris and Vaughan. Six quadruples on seven points suffice. The [Lean proof for Morris](formal/Frankl/UniformFailure.lean) covers every uniformity from four onward. The simultaneous equality solution for higher uniformities uses a [written matrix argument](fc/uniform.md#4-simultaneous-strict-solutions-for-the-equalities). [Exact data and enumeration](fc/verification.md#uniform-generators) · [中文](fc/uniform-zh.md)

## Counterexample size and ground sets

The [19-page draft](docs/frankl-projections-v1.pdf) ([TeX](docs/frankl-projections-v1.tex)) presents the rank estimate in Section 2, the size and degree bounds in Sections 3–4 and the stronger projection bounds in Sections 5–6. The commands in Section 7 use [this revision](https://github.com/shenhuang343/frankl/tree/7eae5bef290ca57fe8a057e341245ee8175aaf35fe9df0231cfe422629d2de79). To build this PDF with pdfLaTeX, run the following in a temporary directory with the TeX file.

```sh
export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
for i in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error frankl-projections-v1.tex || exit 1
done
```

The [15-page average size draft](docs/frankl-average-v1.pdf) ([TeX](docs/frankl-average-v1.tex)) gives a self-contained proof of the $8/5$ criterion and an exact infimum for increasing families. [Rebuild and compare the tables](average/verification.md#average-size-preprint).

- [The largest increasing subfamily](average/inside.md) relates both faces in a split. Its weighted count has sharp constant $7/15$. A six-row example limits the mean bound under the internal condition. [Lean supremum](formal/Frankl/InsideSharp.lean)
- [The 15/8 mean criterion](average/weighted.md) uses column frequencies at two sets of reference columns along a common deletion order. [Lean theorem](formal/Frankl/FifteenEighths.lean) · [Exact arithmetic](average/check_weighted.py) · [Scope](average/verification.md#fifteen-eighths) · [Hexagon 2612.11168v1](https://hexagonmath.org/2612.11168v1)

- [The exact gap under the internal condition](average/refinement.md) holds at every density from ten rows onward. The [stability theorem](average/concentration.md) also determines every possible limiting density at the infimum. [Lean proof](formal/Frankl/SharpGlobal.lean) · [Scope of the 90 local estimates](average/verification.md#refinement) · [Hexagon 2612.11167v1](https://hexagonmath.org/2612.11167v1)

- [The 11/6 mean criterion](average/adjacent.md) couples consecutive counts of internal rows. [Lean proof](formal/Frankl/ElevenSixths.lean) · [Twenty-two linear calculations](average/check_pairs.txt) · [Verification](average/verification.md#eleven-sixths)

- [The 9/5 mean criterion](average/signed.md) uses the signs of column biases to bound the count on every subground. [Lean implication](formal/Frankl/NineFifths.lean) · [Fifty estimates and separate checks](average/verification.md#nine-fifths)

- [The limiting densities and sharp intervals](average/spectrum.md) classify all limiting densities at equality in the fourth bound and remove a local assumption for minimum densities from $10/37$ to $5/16$. [Lean proof](formal/Frankl/FourLimits.lean) · [Checks](average/verification.md#limiting-densities)

- [Sharp constants at dyadic densities](average/profile.md) gives the infimum above Reimer's bound under the internal condition. [Lean theorem](formal/Frankl/DyadicDensity.lean) · [Extension to one fifth](average/endpoint.md) · [Separate certificate checks](average/verification.md#sharp-densities)

- [The 7/4 mean size criterion](average/quarter.md) uses the overlap of the two increasing subfamilies across a split. [Three-element rows and equality cases](average/triples.md) · [Lean reduction](formal/Frankl/QuarterTest.lean) · [24 estimates and validation](average/verification.md#seven-quarters)

- [Six rows and the 1.71 criterion](average/sharp.md) determine the exact minimum gap at cutoff five under the internal condition. [Lean reduction](formal/Frankl/MeanTest.lean) · [Five local estimates and their checks](average/verification.md#the-six-row-minimum)

- [Level sets and parity](average/levels.md) give the $8/5$ criterion for the whole family or after adjoining the empty set. [Lean theorem](formal/Frankl/MeanCriterion.lean) · [Independent checks](average/verification.md#level-sets-and-parity).
- [Truncation and integer scores](average/truncation.md) give the $71/47$ criterion with the mean taken over the whole family. One may also add the empty set first. [Lean proof](formal/Frankl/FullCriterion.lean) · [Verification](average/verification.md#truncation-and-integer-scores).
- [Minimum shadow](average/minimum.md) gives the additive constant $7/5$ when the mean counts only nonempty rows. The [Lean theorem](formal/Frankl/ShadowCriterion.lean) tests half the original family. [Scope](average/verification.md#minimum-shadow).
- [Generator classes](average/classes.md) raise the unrestricted additive constant to $2\log_2(3/2)$ and determine the sharp gap under an up-closure density condition. [Lean theorem](formal/Frankl/ClassCriterion.lean) · [Infimum](formal/Frankl/ThirdSharp.lean).
- The [53/48 gap](average/lines.md) gives a sufficient threshold $\tfrac12\log_2 m+\tfrac{53}{48}+\tfrac{5}{4m}$ and two linear tests at each scale. The [Lean theorem](formal/Frankl/BinaryAverage.lean) includes the endpoint. The [formal comparison](formal/Frankl/SharpSplit.lean) shows that the constant is optimal for the convex recurrence specified there.
- The [gap above one](average/cone.md) proves abundance through mean $\tfrac12\log_2 m+\tfrac32\log_2 3-\tfrac43+(11-6\log_2 3)/m$. It uses an [internal induction](formal/Frankl/PeelColumn.lean), with [real and integer criteria](formal/Frankl/LargeGap.lean). The [integer recursion](average/rounded.txt) has a separate [written proof and two checks](average/verification.md#cone-gap).
- The [one-fifth gap](average/gap.md) proves abundance when the mean set size is less than $\tfrac12\log_2 m+\tfrac15$. The [Lean theorem](formal/Frankl/NearAverage.lean) covers the full implication without a size cap or numerical certificates. [Tests](average/verification.md#one-fifth-gap) include an independent computation of the integer cutoffs.
- [Ellis's dyadic subcube problem](stability/README.md) comes from the same stability question about distance to a cube. It proves the formula in [Conjecture 11](https://arxiv.org/pdf/1310.8179#page=17), including existence of a minimizer in each case. The [statement audit](stability/verification.md) relates the original notation to [the Lean theorem](formal/Frankl/DyadicWitness.lean). See the [Hexagon 2612.10844v1](https://hexagonmath.org/2612.10844v1) preprint.
- [Relative average size](average/README.md) gives the mean size in a union-closed family preserved under unions with another family. The [Lean proof](formal/Frankl/RelativeSize.lean) includes Reimer's theorem. An [application](average/README.md#4-two-applications) bounds the sum of the sizes of fifteen edge bases from below by 102 in a global minimum.
- The [731-member argument](rows/band.md) lifts projected edges to disjoint pairs on sixteen columns. It also uses middle-position entropy on fifteen columns and retains the divergence after pricing internal rows on larger grounds. The third-largest degree is at least 365. See the [Hexagon 2612.10847v1](https://hexagonmath.org/2612.10847v1) preprint, [reproduction guide](rows/verification.md#extension-to-731), [pair lifting](formal/Frankl/LiftEdges.lean) and [divergence lemmas](formal/Frankl/RetainedLoss.lean).
- [Six free among ten](free/six_in_ten.md) holds through 1,094 members. The [two calculations](free/verification.md#six-among-ten) also check the internal bounds in the nine-column alternative.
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
