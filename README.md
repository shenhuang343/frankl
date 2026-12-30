# Frankl's union-closed sets conjecture

[中文全文 · 并封闭集猜想（并闭集猜想）](README.zh.md) · [Project page](https://shenhuang343.github.io/frankl/) · [Technical note (24-page PDF)](https://shenhuang343.github.io/frankl/Frankl-union-closed-sets.pdf) · [One-page summary](https://shenhuang343.github.io/frankl/Frankl-Shenhao-Huang.pdf) · [Reproduction](#reproduction) · [Cite](#citation)

**[Hexagon preprints](#hexagon-preprints)** · [15/8 mean size criterion](https://hexagonmath.org/2612.11168v1) · [Sharp internal bound and stability](https://hexagonmath.org/2612.11167v1) · [731-set bound](https://hexagonmath.org/2612.10847) · [Ellis’s Conjecture 11](https://hexagonmath.org/2612.10844) · [Exact average degrees](https://hexagonmath.org/2612.10848) · [Computing the threshold](https://hexagonmath.org/2612.10849) · [Minimal Frankl-complete systems](https://hexagonmath.org/2612.10850)

**Earlier preprints** · [Density threshold](https://hexagonmath.org/2612.10095) · [653-set bound](https://hexagonmath.org/2612.10096) · [Chase–Lovett remainder](https://hexagonmath.org/2612.10038)

**Shenhao Huang with Codex** · [ORCID 0009-0009-0442-9959](https://orcid.org/0009-0009-0442-9959) · Research drafts, December 2026 · [DOI 10.5281/zenodo.25703331](https://doi.org/10.5281/zenodo.25703331)

If a finite family of finite sets is closed under unions and has nonempty union, must some element belong to at least half its sets? An element meeting this threshold is called an *abundant element*. **The general conjecture remains open.** These AI-assisted drafts in extremal set theory have not undergone independent human peer review.

## Find a result by question

| Research question | Papers and proofs |
| --- | --- |
| How small could a counterexample be? | The proposed lower bound goes from [653 sets](https://shenhuang343.github.io/frankl/counterexample.html) through [701](https://shenhuang343.github.io/frankl/frankl-projections.html) to [731](https://shenhuang343.github.io/frankl/frankl-731.html). For the size of the ground set, see the [14-point argument](rows/fourteen.md). |
| When is an abundant element guaranteed? | The [density threshold below 4%](https://shenhuang343.github.io/frankl/density.html) concerns the number of sets. The [15/8 criterion above Reimer’s bound](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html) concerns their average size. |
| How can one recognize Frankl-complete families (FC families)? | Start with [Poonen’s criterion and a flow test](https://shenhuang343.github.io/frankl/frankl-flow.html). For linear hypergraphs, see [sharp average degrees](https://shenhuang343.github.io/frankl/fc-exact-average.html), [a threshold algorithm](https://shenhuang343.github.io/frankl/fc-computable.html) and [minimal FC families](https://shenhuang343.github.io/frankl/fc-minimal.html). |
| How stable is the edge isoperimetric inequality on the discrete cube? | The [hypercube isoperimetry paper](https://shenhuang343.github.io/frankl/ellis-stability.html) relates excess edge boundary to distance from a subcube and treats Ellis’s Conjecture 11. |
| What does the entropy method give? | Compare the [Chase–Lovett remainder](https://shenhuang343.github.io/frankl/entropy-remainder.html), [what is formalized in Lean](https://shenhuang343.github.io/frankl/entropy.html) and [lower bounds on element frequency](signals/README.md). |

## Research notes

**[A flow criterion and finite witnesses for Frankl-completeness](https://shenhuang343.github.io/frankl/frankl-flow.html)** · [12-page research draft](docs/frankl-flow-v1.pdf) · [TeX source](docs/frankl-flow-v1.tex) · [Proofs and code at the cited revision](https://github.com/shenhuang343/frankl/tree/015caef9fbef80fe93170ea751bf0346d97194d76c3f5e2019fd632631970c64) · [Reproduction](fc/verification.md#flow-preprint)

**[A network criterion for Frankl-completeness](fc/README.md)** reduces arbitrary prescribed sets on $n$ marks to a linear program with $O(n^2 2^n)$ variables and constraints. The fixed-weight version preserves each feasible vector. [Lean equivalences](formal/Frankl/FaceNetwork.lean) · [中文证明](fc/proof-zh.md) · [Exact solver and certificates](fc/algorithm.md) · [Checks](fc/verification.md)

**[Failure fractions above a pair](fc/pair-limit.md)**. Each dimension from five marks admits a failure at exactly $\lfloor L2^{n-2}\rfloor$ rows above two fixed marks, with $L=0.8447440417156256\ldots$. [A sufficient fraction of 433/512](fc/pair-433.md) gives a matching count through twelve marks. The normalized maximal failure has a limit in $[L,433/512]$. [Lean](formal/Frankl/PairLargest.lean) · [Checks](fc/verification.md#the-fixed-pair-limits) · [中文](fc/pair-limit-zh.md)

**[217/256 suffices over a fixed pair](fc/pair-density.md)**. The least sufficient counts of internal unions on that face are **109 on nine marks** and **217 on ten**. A single weight vector works for all increasing tests. [Lean](formal/Frankl/PairDensity.lean) · [Flow checks](fc/check_pair_density.py) · [中文](fc/pair-density-zh.md)

**[A face over a pair](fc/pair-face.md)**. If at least **55/64** of the possible internal rows containing two fixed marks occur as unions, some mark reaches half in every union-closed extension. In eight columns the sharp count is **55**. [Lean](formal/Frankl/PairFiftyFive.lean) · [Integer checks](fc/check_pair_face.py) · [中文](fc/pair-face-zh.md)

**[The exact seven-column maximum](fc/seven-density.md)**. A non-FC family on seven marks has at most **28 rows** and there is one maximizer up to permutations. At this size exactly seven internal families can avoid a strict majority, allowing ties. [Integer checker](fc/check_seven_density.cpp) · [Witnesses](fc/check_seven_traces.py) · [中文](fc/seven-density-zh.md). The upper enumeration is outside Lean.

**[Blok's two triples and a sharp row bound](fc/overlap-size.md)**. For a union-closed family with just two three-sets $abc,abd$ and all four marks below half, the minimum numbers of rows on at most 10, 11 and 12 points are **201, 153 and 137**. Nine points are impossible. [Finite correction and all minimizers](fc/overlap.md) · [Exact relation to Frankl on the exterior](fc/overlap-exterior.md) · [Lean](formal/Frankl/NearFrontier.lean) · [中文](fc/overlap-size-zh.md)

**[The inclusive endpoint and a complete list of dense internal families](fc/endpoint.md)**. One quarter suffices from **five marks** onward, now with analytic proofs in Lean for both small dimensions. Without a strict majority, removing the free coordinates leaves at most four marks and four possible forms. [中文](fc/endpoint-zh.md) · [Threshold](formal/Frankl/SharpQuarter.lean) · [Classification](formal/Frankl/QuarterProduct.lean)

**[The quarter threshold for Frankl-completeness](fc/quarter.md)**. More than a quarter of the marked cube in internal unions suffices on at least two marks. With seven or more marks equality suffices too. For an extension's own internal rows, density strictly between one quarter and one half forces a strict majority. [中文](fc/quarter-zh.md) · [Lean](formal/Frankl/FourthDensity.lean) · [Exact arithmetic](fc/check_quarter.py)

**[Internal density 39/148 forces Frankl-completeness](fc/census.md)**. On any set of at least two marks, count the prescribed unions supported on those marks, including the empty union. At least 39/148 of the marked cube suffices to force a mark at half or more in every extension. If the extension's own internal density is in $[39/148,1/2)$, a mark has a strict majority. [Lean](formal/Frankl/TripleDensity.lean) · [Rational identities](fc/triple-identities.md)

**[The sharp ninefold bound and all equality cases](fc/ninefold.md)**. Fix all unions of $s$ singletons and $p\ge2$ disjoint pairs as the exact internal rows. For the least positive bias on one paired column, with all other marks tied, the minimum size is nine times the internal size. Two new columns are necessary and sufficient. [Lean bounds](formal/Frankl/FreshMinimum.lean) · [Lean rigidity](formal/Frankl/RayRigidity.lean) · [Examples](fc/check_ninefold.txt)

**[Simultaneous ties](fc/neutral.md) and [all universal bias multipliers](fc/multipliers.md)**. With the internal rows fixed, an extension where every marked column is at most half exists exactly when one exists with every marked column at half. For $n\ge1$ the sharp uniform multiplier for all admissible integer targets across these families is $2^{n-1}$. [Lean classification](formal/Frankl/UniversalCriterion.lean) · [Calculator](fc/multipliers.py) · [Explicit examples](fc/multiplier_examples.txt)

**[Prescribing the exact difference from half](fc/bias.md)**. A union-closed family fails FC precisely when every integer vector of common parity can be realized as the differences between counts of rows containing and missing each marked column. The internal rows stay fixed. For $n\ge13$ a total of $n^2+1$ columns suffices for all marked differences to equal $-1$. [Lean equivalence](formal/Frankl/ExactBias.lean) · [Construction](fc/bias.py) · [Two 17-column examples](fc/signed_seven.txt)

**[When a specified internal family forces a strict majority](fc/atoms.md)**. A deletion condition and one FC test decide whether an extension can keep every marked column at or below half while retaining exactly the prescribed internal rows. Whenever possible, at most $n^2+3$ new columns suffice. [Lean equivalence](formal/Frankl/PatternCriterion.lean) · [5,100 small families](fc/check_atoms.txt)

**[Internal density 11/40 forces FC](fc/sections.md)**. The bound applies to any marked cube of dimension at least two. For the actual internal density of an extension, $[11/40,1/2)$ forces a strict majority. [44 identities](fc/section-identities.md) · [Lean classification](formal/Frankl/SectionEquality.lean)

**[Marked density 5/18 and the equality cases](fc/prices.md)**. If unions of the prescribed rows fill at least $5/18$ of a marked cube of dimension at least two, every extension has an abundant marked column. If no mark is a strict majority, the extension has internal density $1$ or $1/2$. Its internal rows form a full cube, omit one column, or have precisely one pair constrained to occur together. [Classification](fc/equality.md) · [18 identities](fc/identities.md) · [Lean](formal/Frankl/MarkedGap.lean)

**[Frankl-completeness at internal density 17/60](fc/density.md)**. If the unions of prescribed rows fill at least $17/60$ of a cube on two or more marked columns, every union-closed extension has an abundant column among those marks. There are non-FC systems of $27\cdot 2^k+1$ rows on $7+k$ columns. [Lean theorem](formal/Frankl/UnionDensity.lean) · [Examples](formal/Frankl/SevenObstruction.lean) · [Small dimensions](fc/verification.md#internal-density)

**[Two finite programs bound the threshold](fc/bracket.md)**. The programs have a common limit. They first agree on triples at denominator 61 and always agree from 87 on. [Lean upper bound](formal/Frankl/FloorMinimum.lean) · [Exact checks](fc/verification.md#two-finite-programs)

**[Smaller linear programs for a given error](fc/relative.md)**. The average degree threshold for linear systems of fixed uniformity $k$ can be computed to error $\varepsilon$ with at most $\exp(O_k(1/\varepsilon))$ variables and constraints. [Lean theorem](formal/Frankl/UniformGrid.lean) · [Checks](fc/verification.md#relative-margins)

**[One price function characterizes the threshold](fc/shares.md)**. A nonnegative superadditive function on the unit interval suffices to test all rows. A finite LP with $M$ variables converges to the same minimum as $M$ grows. [Lean minimum](formal/Frankl/ScalarPrice.lean) · [Finite LP](formal/Frankl/FinitePrices.lean) · [Checks](fc/verification.md#independent-weights)

**[The average degree threshold is computable for every $k\ge3$](fc/computable.md)**. The proof gives a finite rational linear program with a prescribed absolute error. The worst-case size is exponential in $a\log a$ at fixed $k$, with $a$ proportional to the reciprocal error. [Lean bounds](formal/Frankl/MeanInterval.lean) · [Generate a program](fc/weight_program.py) · [Verification scope](fc/verification.md#computing-the-threshold) · [Preprint and citation](https://shenhuang343.github.io/frankl/fc-computable.html)

**[Linear quadruples](fc/quad.md)** are Frankl-complete when $419n\le740m$. A non-FC system on 219 points places the threshold in an interval of width below $0.00002431$. [Lean interval](formal/Frankl/NewSmall.lean) · [Four, five, six and eight](fc/check_quads.txt) · [Verification scope](fc/verification.md#small-uniformities)

**[A Lean proof of the exact supremum](formal/Frankl/ExactAverage.lean)** covers all $k\ge7$ with $\binom{k}{2}\mid 2^{k-1}-1$, including $\tau_7=95025/9068$ and $\tau_{19}=1053461539790709/72335739415$. [Direct construction](fc/lift.md) · [中文](fc/lift-zh.md) · [Scope](fc/verification.md#sharpness-in-lean)

**[Sharp average degrees for linear systems](fc/central.md)** include $\tau_7=95025/9068$ and an exact formula whenever $k\ge7$ and $\binom{k}{2}\mid 2^{k-1}-1$. There are connected minimal FC examples at every permitted size. [Lean upper bound](formal/Frankl/CentralArithmetic.lean) · [All 13,575 seven-element sets](fc/seven_uniform.txt) · [Independent check](fc/check_seven.py) · [中文](fc/central-zh.md) · [Scope](fc/verification.md#exact-averages) · [Preprint and citation](https://shenhuang343.github.io/frankl/fc-exact-average.html)

**[A second correction for linear systems](fc/second.md)** gives a sufficient average within $O(k^2/32^k)$ of the threshold. At every $k\ge5$ the sufficient average strictly improves on the first integer correction. [Lean proof of sufficiency](formal/Frankl/SecondBound.lean) · [Conditional lower bound](formal/Frankl/BalancedEnergy.lean) · [中文](fc/second-zh.md) · [Checks](fc/verification.md#second-correction)

**[The average degree threshold for linear systems](fc/integer.md)** is determined to within $O(1/(k8^k))$. The leading correction to the previous bound has an explicit variance formula. At $k=8$ the certified interval has width below $10^{-8}$. [Lean upper bound](formal/Frankl/OptimalPlan.lean) · [Finite examples](fc/integer_lifts.txt) · [中文](fc/integer-zh.md) · [Checks](fc/verification.md#integer-correction)

**[Average degree in linear systems](fc/threshold.md)** suffices at $34/15$ for quadruples and at an improved threshold for every $k\ge5$. The gap to the construction is $O(k^2 4^{-k})$. [Lean criterion](formal/Frankl/RayleighPrice.lean) · [Upper bound](formal/Frankl/OptimalShift.lean) · [中文](fc/threshold-zh.md) · [Checks](fc/verification.md#average-degree)

**[Twelve extra points for triple systems](fc/triples.md)** suffice to witness failure of FC, independently of the number of triples. [Lean proof for all disjoint unions of the seven types](formal/Frankl/TwelvePoints.lean) · [Classification and checks](fc/verification.md#triple-extensions) · [中文](fc/triples-zh.md)

**[Finite extensions witnessing non-FC](fc/witness.md)** always fit on $n^2+1$ points in total for $n$ marks. The sharper estimate uses tags of equal size. [Lean proof](formal/Frankl/SmallWitness.lean) · [17-point example](fc/seventeen.py) · [Verification](fc/verification.md#finite-extensions) · [中文](fc/witness-zh.md)

**[Strict counterexamples at the smallest possible maximum degree](fc/degree.md)** pass both restricted tests at every uniformity $k\ge4$. They can be linear and $k$-partite with arbitrarily large incidence girth. [Lean result given local counts](formal/Frankl/MixedCounts.lean) · [中文证明](fc/degree-zh.md) · [Examples and scope](fc/verification.md#degree-counterexamples)

**[Arbitrarily large minimal FC systems](fc/critical.md)** exist at each fixed uniformity from four onward, with the optimal maximum degree, linearity, partiteness and arbitrarily large incidence girth. [Classification at equality](formal/Frankl/TightCriterion.lean) · [Lean minimality from the local counts](formal/Frankl/TwoDegrees.lean) · [中文证明](fc/critical-zh.md) · [Verification](fc/verification.md#minimal-systems) · [Preprint and citation](https://shenhuang343.github.io/frankl/fc-minimal.html)

**[Complete systems with no small complete subfamily](fc/sparse.md)** exist for every fixed uniformity $k\ge4$, even among linear systems of the smallest possible maximum degree. [Lean obstruction](formal/Frankl/RegularThreshold.lean) · [中文证明](fc/sparse-zh.md) · [Checks and scope](fc/verification.md#sparse-systems) · [Smaller networks by link components](fc/components.md)

**[Morris's and Vaughan's restricted tests fail for every uniformity from four onward](fc/uniform.md)**. Six quadruples on seven points suffice. [All ranks for Morris in Lean](formal/Frankl/UniformFailure.lean) · [Both tests at rank four](formal/Frankl/Vaughan.lean) · [中文证明](fc/uniform-zh.md) · [Checks and scope](fc/verification.md#uniform-generators)

**[Rank tails, projections and a 701-set bound for Frankl’s conjecture](https://shenhuang343.github.io/frankl/frankl-projections.html)** · [19-page research draft](docs/frankl-projections-v1.pdf) · [TeX source](docs/frankl-projections-v1.tex) · [Code and certificates at the cited revision](https://github.com/shenhuang343/frankl/tree/7eae5bef290ca57fe8a057e341245ee8175aaf35fe9df0231cfe422629d2de79)

**[The 15/8 mean size criterion](average/weighted.md)**. If $w/m\le\tfrac12\log_2m+15/8$, a union-closed family containing a nonempty set has an element in at least half the sets. At 731 sets strict failure would require total size at least 4,848, or 4,856 without the empty set. [Lean proof](formal/Frankl/FifteenEighths.lean) · [Verification of the 90 supporting estimates](average/verification.md#fifteen-eighths) · [Preprint and citation](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html)

**[The exact internal mean gap](average/refinement.md)**. Under the internal shadow condition the infimum of $w/m-\tfrac12\log_2m$ for ten or more rows is $14/15+\tfrac12\log_2(16/5)$ at unrestricted density. The [stability theorem](average/concentration.md) locates almost all rows of a near minimizer on a subground at density approaching $5/16$. [Lean](formal/Frankl/MeanConcentration.lean) · [90 external bounds and verification](average/verification.md#refinement) · [Preprint and citation](https://shenhuang343.github.io/frankl/frankl-internal-mean.html)

**[The 11/6 mean size criterion](average/adjacent.md)**. If a union-closed family with a nonempty row has $w/m\le\tfrac12\log_2 m+11/6$, some element occurs in at least half the rows. The required total size at 731 rows rises to 4,818, or 4,825 when the empty set is missing. [Lean proof](formal/Frankl/ElevenSixths.lean) · [The same 50 local estimates](average/verification.md#eleven-sixths)

**[A mean size criterion at 9/5](average/signed.md)**. If a union-closed family containing a nonempty set has mean size at most $\tfrac12\log_2 m+9/5$, some element appears at least half the time. A 731-set counterexample would require total size at least 4,794, or 4,801 if it omits the empty set. The [Lean proof](formal/Frankl/NineFifths.lean) assumes [50 local inequalities checked separately](average/verification.md#nine-fifths).

**[Possible limiting densities](average/spectrum.md)**. When the fourth bound approaches equality and row counts tend to infinity, the only possible limiting densities under the internal condition are $(1-4^{-k-2})/3$ for $k\ge0$ and $1/3$. All occur. The same proof gives [intervals of sharp mean size constants](formal/Frankl/PlateauValues.lean), including all minimum densities from $10/37$ to $5/16$. [Lean classification](formal/Frankl/FourLimits.lean) · [Checks](average/verification.md#limiting-densities)

**[Sharp mean size bounds at a sequence of densities](average/profile.md)**. Under the internal condition, the exact infimum of the gap above Reimer's bound at density $5/16$ is $14/15+\tfrac12\log_2(16/5)$. [The infinite sequence of sharp constants](formal/Frankl/DyadicDensity.lean) has a Lean proof without certificate hypotheses. [Extending the first value to density at least one fifth](average/endpoint.md) uses [eight certified estimates](average/verification.md#sharp-densities).

**[A mean size criterion at 7/4](average/quarter.md)**. A family with a nonempty row has an abundant element when its mean size is at most $\tfrac12\log_2 m+7/4$. At $m=731$ a strict failure needs total size at least 4,757, or 4,764 if the empty set is missing. The [Lean reduction](formal/Frankl/QuarterTest.lean) assumes [24 certified local estimates](average/verification.md#seven-quarters). The [triple count and equality conditions](average/triples.md) have an independent Lean proof.

**[A mean size criterion at 1.71](average/sharp.md)** and an exact minimum at six rows under the internal condition. The induction in Lean assumes five local estimates verified by 556 rational certificate leaves. [中文证明](average/sharp-zh.md) · [Scope](average/verification.md#the-six-row-minimum) · [Equality cases in Lean](formal/Frankl/SixUnique.lean)

**[An additive gap of 8/5 above Reimer's bound](https://shenhuang343.github.io/frankl/frankl-average.html)** gives a low-average case of Frankl's conjecture in every dimension. One may add the empty set before computing the mean. [15-page draft](docs/frankl-average-v1.pdf) · [TeX](docs/frankl-average-v1.tex) · [English proof](average/levels.md) · [Lean proof](formal/Frankl/MeanCriterion.lean) · [中文证明](average/levels-zh.md) · [Verification](average/verification.md#level-sets-and-parity) · [Earlier 71/47 result](average/truncation.md)

**[Lifting pairs and retaining divergence](rows/band.md)** extends the counterexample bound to **731 sets**. [Numerical checks](rows/verification.md#extension-to-731) · [中文证明](rows/band-zh.md) · [Preprint and citation](https://shenhuang343.github.io/frankl/frankl-731.html)

**[Ellis's dyadic subcube problem](stability/README.md)** arose in the average-size argument. We prove the formula in [Conjecture 11](https://arxiv.org/pdf/1310.8179#page=17) for every positive index. [Lean minimum](formal/Frankl/DyadicWitness.lean) · [中文证明](stability/proof-zh.md) · [Preprint and citation](https://shenhuang343.github.io/frankl/ellis-stability.html)

## English guide

| Research question | Result in the drafts | How to check it |
| --- | --- | --- |
| [How dense is dense enough?](https://shenhuang343.github.io/frankl/density.html) | At augmented cube density **at least 0.0399834375** (just below 4%), some element has a strict majority, except in a partition algebra. | [17-page preprint](https://shenhuang343.github.io/frankl/frankl-density-v1.pdf) · [Proof](envelope/README.md) · [Certificate tables](envelope/tables/) |
| [What happens on 14 points?](rows/fourteen.md) | An alternative proof covers up to **14 distinct nonzero incidence columns**, even if several elements have the same column. | [Six-column patterns](rows/six.json) · [Two enumerations](rows/fourteen.md#reproduction) |
| [What if the mean is near Reimer's lower bound?](average/levels.md) | If $m$ rows have mean size at most $\tfrac12\log_2 m+\tfrac85$ and some row is nonempty, an element occurs in at least half of all rows. | [Lean proof](formal/Frankl/MeanCriterion.lean) · [Checks](average/verification.md#level-sets-and-parity) · [Sharp count of rows with all supersets](average/inside.md) |
| [How close is a nearly extremal set to a subcube?](stability/README.md) | The sharp linear coefficient for arbitrary subcube sizes is $3\log_2 3-4$. At power-of-two sizes Ellis's function satisfies $f(2^{-j})=j/2^j$ for every $j\ge1$. | [Formal proof](formal/Frankl/DyadicWitness.lean) · [Statement audit](stability/verification.md) |
| [How large are rows preserved by unions?](average/README.md) | If $P$ is nonempty and union-closed, and union with each row of nonempty $Q$ preserves $P$, the average size in $P$ is at least $\log_2\lvert Q\rvert-\tfrac12\log_2\lvert P\rvert$. | [Lean proof](formal/Frankl/RelativeSize.lean) · [Fibre applications](formal/Frankl/RelativeRows.lean) · [Checks](average/verification.md) |
| [Which columns must two bases cover?](rows/cover.md) | In every direction of a global minimum, two proper bases cover all other columns within **one** of the degree cap and have **two** distinct common proper subrows that are bases. | [Lean proof and weighted bounds](formal/Frankl/TwoBases.lean) · [Checks](rows/verification.md#two-covering-bases) |
| [How far below half can the fourth degree be?](rows/three-marks.md) | If three marked degrees are at most half and all other degrees are at least **four below half**, completion gives a strict failure using at most **seven extra rows**. Assumes at least ten rows including the empty row. | [Lean proof](formal/Frankl/ThreeMarks.lean) · [Second addition](formal/Frankl/LaterTrace.lean) · [Checks](rows/verification.md#three-mark-completion) |
| [What if exactly three columns are tight?](rows/signatures.md) | In a global minimum, each of those directions has at least **seven complete edges**, including at least **four** through either other tight point. A general bound uses the pairs shattered by the edge signatures. | [Main Lean statements](formal/Frankl/MinimumProjection.lean) · [Combinatorial proof](formal/Frankl/SignatureBands.lean) · [Checks](rows/verification.md#edge-signatures) |
| [What does a five-edge direction force?](rows/bottom.md) | The five bases have at least **eight common points**. A column of maximum degree and a second within one of it agree on every row omitting this direction. | [Product bound](formal/Frankl/RareBlock.lean) · [Bottom size](formal/Frankl/FiveBottom.lean) · [Pair](formal/Frankl/SidePair.lean) · [Checks](rows/verification.md#five-complete-edges) |
| [Which missing incidences can be matched?](rows/matching.md) | A **one-third shadow test** on a separate face for each requested label yields an injection into larger rows, fixing every existing edge. Each uncovered hole costs at most one unit in the rank bound. | [Lean proof](formal/Frankl/LabelExtension.lean) · [Rank bound](formal/Frankl/RankDefect.lean) · [Checks](rows/verification.md#labelled-matchings) |
| [How small could a counterexample be?](https://shenhuang343.github.io/frankl/frankl-731.html) | **At least 731 sets** with three distinct nonzero columns of degree at least **365**. The proof avoids the full 15-point exclusion. | [731 proof](rows/band.md) · [Reproduction](rows/verification.md#extension-to-731) · [From 653 to 701](rows/bridge.md) · [701 proof](rows/ten.md) · [Rank inequality](rows/boolean.md) · [Fifteen edges](rows/orders.md) · [653 preprint](https://shenhuang343.github.io/frankl/frankl-653-v1.pdf) |
| [How many rows merge after deleting two columns?](rows/double.md) | **At least 17 rows** in a globally minimal counterexample with sixteen columns. If the first deletion costs 5, 6 or 7 rows, the second costs at least 12, 11 or 11 respectively. | [Two orders](rows/double.md#3-two-capacities-for-the-same-exterior) · [Reproduction](rows/verification.md#two-deleted-columns) |
| [Which columns can be kept free?](free/seven.md) | In any counterexample, **every seven columns contain a free five and every eleven contain a free six**, with no bound on the family size. A free set contains no nonempty member. | [Integer certificates](free/verification.md#seven-and-eleven-points) · [Proof from seven to eleven](formal/Frankl/Eleven.lean) |
| [How many columns can be kept free at once?](free/balance.md) | Through **2,084 sets**, every selection has a free subset containing at least half its columns. For selections of at least 21 columns the bound extends to 2,814 sets. | [Two calculations](free/verification.md#free-sets-through-2084-rows) · [Large selections in Lean](formal/Frankl/Transversal.lean) |
| [When can we keep more than half?](free/pairs.md) | Every ten columns contain [a free six through **1,094** sets](free/six_in_ten.md). Every twelve columns contain a free seven through **750** sets. The corresponding ranges for seven of thirteen, eight of fourteen and nine of sixteen extend to **2,478**, **800** and **1,168** sets. | [Pair certificates](free/verification.md#nested-pairs-in-exterior-fibres) · [Deletion and scoring in Lean](formal/Frankl/ExternalPairs.lean) |
| [What can low-degree polynomials detect?](free/polynomial.md) | On a union-closed family containing the empty set, the nonzero rows of a degree-$d$ polynomial nonzero at the empty set have at least $2^{t-d}$ distinct traces on any transversal of a family with transversal number $t$. | [Lean proof](formal/Frankl/TracePolynomial.lean) · [Row counts](free/residues.md) · [Two calculations](free/verification.md#trace-polynomials-and-residues) |
| [How much slack is there in the Chase–Lovett binary entropy inequality?](https://shenhuang343.github.io/frankl/entropy.html) | The optimal coefficient for a specified remainder lies in an interval of width **10⁻¹⁸**. The inequality and the enclosure have Lean proofs. | [Derivation](rows/golden.md) · [Lean 4](formal/Frankl/GoldenPair.lean) · [Rational checker](rows/check_golden.py) |

The [full research guide](GUIDE.md) also covers [finite-size frequencies](hidden/README.md), [column bounds](columns/README.md), [free subsets](free/README.md), [couplings](coupling/README.md) and [common thresholds](common/README.md).

## Connections to earlier work

- **Dense union-closed families.** [Balla, Bollobás and Eccles](https://doi.org/10.1016/j.jcta.2012.10.005) proved the conjecture at density at least 2/3. [Karpas](https://arxiv.org/abs/1708.01434) lowered the sufficient density below one half. The [two-downset argument](envelope/lines.md) builds on [Aguilera](https://hexagonmath.org/2612.08211v1) and [Long's 3/50 bound](https://hexagonmath.org/2612.08301v2). Here density counts the empty set once, adjoining it if missing, and divides by 2ⁿ for a union of size *n*. The majority is measured in the original family.
- **Minimal counterexample.** [Roberts and Simpson](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf) relate family size to the minimum ground set size. [Vučković and Živković](https://ipsitransactions.org/journals/papers/tir/2017jan/p9.pdf) proved the case of at most 12 elements. [Long's 601-set paper](https://hexagonmath.org/2612.01184v10) also addresses 15 points. On 15 columns, the [separate argument for 653](rows/fifteen.md) finishes by excluding the 26 remaining odd sizes from 601 to 651. The [next interval](rows/seventh.md) covers the sixteen odd sizes from 653 to 683 using [seven edges in each direction](rows/stopped.md) and [seven free columns among twelve](free/pairs.md). The [intersection order of the edge bases](rows/orders.md) then gives fifteen edges per direction under global minimality on fifteen columns. Just ten suffice to [exclude sizes 685 through 699](rows/ten.md), giving third-largest degree at least 350. The [projection argument](https://shenhuang343.github.io/frankl/frankl-731.html) then covers odd sizes from 701 through 729. It leaves larger fifteen-column cases open.
- **Frankl-completeness.** [Poonen’s weight criterion](https://doi.org/10.1016/0097-3165(92)90068-6) with [his correction](https://math.mit.edu/~poonen/papers/errata.pdf#page=2) characterizes when every union-closed extension has an abundant element on the original support. [Pulaj’s cutting planes](https://arxiv.org/abs/1702.05947v2) and the [network formulation](https://shenhuang343.github.io/frankl/frankl-flow.html) approach this decision problem through linear programming. Failure of FC still allows an abundant element outside that support.
- **Entropy method.** [Gilmer](https://arxiv.org/abs/2211.09055) compares the Shannon entropy of a random set with that of a union. The [quantitative inequality](rows/golden.md) refines [Chase and Lovett, Corollary 3.2](https://arxiv.org/abs/2211.11689). On the diagonal it strengthens [Boppana's binary entropy inequality](https://arxiv.org/abs/2301.09664). The size calculation uses only the original inequality.

**Follow-up preprint.** [A sharp remainder for the Chase–Lovett binary entropy inequality](https://shenhuang343.github.io/frankl/entropy-remainder.html) identifies the unique nondegenerate diagonal contact and gives a 10⁻²² interval for the optimal coefficient. These additional results have a written proof and a [rational certificate](docs/check_contact.py). They have not been formalized in Lean or independently peer reviewed.

## Lean 4 and Mathlib

The [audit](formal/Audit.lean) lists 6946 statements. The [recorded kernel comparison](formal/kernels.json) reports six successful checks and only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The project sources use no `sorry` or `native_decide`.

| Lean declaration | Scope |
| --- | --- |
| [`Frankl.LevelGap.augmented`](formal/Frankl/MeanCriterion.lean) | The $8/5$ mean size criterion after adjoining the empty set. The conclusion uses the original row count. |
| [`Frankl.CountAll.augmented`](formal/Frankl/FullCriterion.lean) | The $71/47$ mean size criterion, with the option of adding the empty set before testing. |
| [`Frankl.MinimumShadow.abundant`](formal/Frankl/ShadowCriterion.lean) | The $7/5$ criterion, also available as an [integer test](average/minimum.md). |
| [`Frankl.ClassAverage.abundant`](formal/Frankl/ClassCriterion.lean) | The dimension-free criterion using generator classes. |
| [`Frankl.ClassAverage.sharp`](formal/Frankl/ThirdSharp.lean) | The infimum of the additive gap when the up-closure occupies at most one third of the cube. |
| [`Frankl.BinaryGap.abundant`](formal/Frankl/BinaryAverage.lean) | The low-average case with a 53/48 gap, without a size cutoff. |
| [`Frankl.EdgeStability.dyadic_minimum`](formal/Frankl/DyadicWitness.lean) | The minimum for the distance constraint in Ellis's Conjecture 11. |
| [`Frankl.Golden.pair_bound`](formal/Frankl/GoldenPair.lean#L50-L54) and [`best_interval`](formal/Frankl/GoldenPair.lean#L121-L126) | Two-variable remainder and the supremum of its admissible coefficients, using natural logarithms. |
| [`Frankl.SignalFamily.frequency`](formal/Frankl/SignalFamily.lean#L173-L178) | Some element has frequency above 0.38288525996679779 in a finite union-closed family of at least two sets. |
| [`Frankl.SignalFamily.label_frequency`](formal/Frankl/SignalFamily.lean#L180-L184) | For a [label](signals/README.md) with entropy o(log N) on N uniformly sampled sets, if each element is absent or at least half frequent in each cell, the frequency bound is 0.42024650111937058 − o(1). |
| [`Frankl.RankBoundary.boolean`](formal/Frankl/RankBoundary.lean) | The mean size above each rank is at least the Boolean mean under the explicit boundary test. |
| [`Frankl.Eleven.six_free`](formal/Frankl/Eleven.lean) | The seven-column assertion implies the eleven-column assertion. Two separate programs check the seven-column data. |
| [`Frankl.CommonCount.count`](formal/Frankl/CommonCount.lean#L74) | A [column count](common/columns.md) under explicit covering and frequency hypotheses. |

**Verification limits.** Lean covers selected steps of the density, 14-point and counterexample arguments. The full proofs also use written deductions and computational certificates. See the [formalization guide](formal/README.md), [density audit](audit/density-zh.md) and [entropy input audit](audit/entropy/README.md).

## Reproduction

From the repository root, try these independent checks with Python 3.10 or newer. They use only the standard library.

```sh
python3 rows/check_golden.py
python3 -IBS envelope/verify.py --totals
python3 -IBS rows/six.py
```

These check the tangent certificate, density totals and six-column patterns, respectively. Compare the final totals in the [density log](envelope/verify.txt) and the [six-column log](rows/six.txt). For full checks see the [density tables](envelope/README.md#5-verification), [size verification guide](rows/verification.md), [full command list](README.zh.md#reproduction) and [Lean build and replay instructions](formal/README.md).

## Citation

Huang, S. (2026). *Partial results on Frankl's union-closed sets conjecture* (Version snapshot-2026-12-28) [Technical note]. Zenodo. [10.5281/zenodo.25703331](https://doi.org/10.5281/zenodo.25703331)

[BibTeX](docs/Frankl-Zenodo.bib) · [RIS](docs/Frankl-Zenodo.ris) · [CITATION.cff](CITATION.cff) · [Archived release](https://github.com/shenhuang343/frankl/releases/tag/snapshot-2026-12-28) · [All versions DOI](https://doi.org/10.5281/zenodo.25703330)

For a specific result, include its section, assumptions and revision. Press `y` on a GitHub file page, then copy the permanent URL.

### Hexagon preprints

These preprints are by Shenhao Huang. Each title links to the abstract and verification notes. Cite the version that supports the result you use.

| Preprint | Hexagon | Files | Cite |
| --- | --- | --- | --- |
| [A 15/8 mean size criterion for Frankl's union-closed sets conjecture](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html) | [2612.11168v1](https://hexagonmath.org/2612.11168v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-mean-15-8-v1.pdf) · [TeX](docs/frankl-mean-15-8-v1.tex) | [BibTeX](docs/frankl-mean-15-8-v1.bib) · [RIS](docs/frankl-mean-15-8-v1.ris) |
| [Sharp mean size under an internal shadow condition for union-closed families](https://shenhuang343.github.io/frankl/frankl-internal-mean.html) | [2612.11167v1](https://hexagonmath.org/2612.11167v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-internal-mean-v1.pdf) · [TeX](docs/frankl-internal-mean-v1.tex) | [BibTeX](docs/frankl-internal-mean-v1.bib) · [RIS](docs/frankl-internal-mean-v1.ris) |
| [Projection lifts and a 731-set bound for Frankl's conjecture](https://shenhuang343.github.io/frankl/frankl-731.html) | [2612.10847v1](https://hexagonmath.org/2612.10847v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-731-v1.pdf) · [TeX](docs/frankl-731-v1.tex) | [BibTeX](docs/frankl-731-v1.bib) · [RIS](docs/frankl-731-v1.ris) |
| [Sharp edge stability on the discrete cube and Ellis's Conjecture 11](https://shenhuang343.github.io/frankl/ellis-stability.html) | [2612.10844v1](https://hexagonmath.org/2612.10844v1) | [PDF](https://shenhuang343.github.io/frankl/ellis-stability-v1.pdf) · [TeX](docs/ellis-stability-v1.tex) | [BibTeX](docs/ellis-stability-v1.bib) · [RIS](docs/ellis-stability-v1.ris) |
| [Sharp average degrees for Frankl-completeness of linear set systems](https://shenhuang343.github.io/frankl/fc-exact-average.html) | [2612.10848v1](https://hexagonmath.org/2612.10848v1) | [PDF](https://shenhuang343.github.io/frankl/fc-exact-average-v1.pdf) · [TeX](docs/fc-exact-average-v1.tex) | [BibTeX](docs/fc-exact-average-v1.bib) · [RIS](docs/fc-exact-average-v1.ris) |
| [Computing the Frankl-completeness threshold for linear set systems](https://shenhuang343.github.io/frankl/fc-computable.html) | [2612.10849v1](https://hexagonmath.org/2612.10849v1) | [PDF](https://shenhuang343.github.io/frankl/fc-computable-v1.pdf) · [TeX](docs/fc-computable-v1.tex) | [BibTeX](docs/fc-computable-v1.bib) · [RIS](docs/fc-computable-v1.ris) |
| [Minimal Frankl-complete systems at the least possible maximum degree](https://shenhuang343.github.io/frankl/fc-minimal.html) | [2612.10850v1](https://hexagonmath.org/2612.10850v1) | [PDF](https://shenhuang343.github.io/frankl/fc-minimal-v1.pdf) · [TeX](docs/fc-minimal-v1.tex) | [BibTeX](docs/fc-minimal-v1.bib) · [RIS](docs/fc-minimal-v1.ris) |
| [A density threshold below 4% for Frankl's union-closed sets conjecture](https://shenhuang343.github.io/frankl/density.html) | [2612.10095v1](https://hexagonmath.org/2612.10095v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-density-v1.pdf) · [TeX](docs/frankl-density-v1.tex) | [BibTeX](docs/frankl-density-v1.bib) · [RIS](docs/frankl-density-v1.ris) |
| [Counterexamples to Frankl's union-closed sets conjecture need at least 653 sets](https://shenhuang343.github.io/frankl/counterexample.html) | [2612.10096v1](https://hexagonmath.org/2612.10096v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-653-v1.pdf) · [TeX](docs/frankl-653-v1.tex) | [BibTeX](docs/frankl-653-v1.bib) · [RIS](docs/frankl-653-v1.ris) |
| [A sharp remainder for the Chase–Lovett binary entropy inequality](https://shenhuang343.github.io/frankl/entropy-remainder.html) | [2612.10038v1](https://hexagonmath.org/2612.10038v1) | [PDF](https://shenhuang343.github.io/frankl/entropy-remainder-v1.pdf) · [TeX](docs/entropy-remainder-v1.tex) | [BibTeX](docs/entropy-remainder-v1.bib) · [RIS](docs/entropy-remainder-v1.ris) |
