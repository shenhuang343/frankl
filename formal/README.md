# Formal checks of selected lemmas

Lean 4.37.1, Mathlib v4.37.1. See the [density audit](../audit/density-zh.md) and the [entropy audit](../audit/entropy-zh.md) for the connection with the two arguments.

```sh
cd formal
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Frankl
```

The [recorded output](check.txt) gives the theorem types, axiom reports and kernel replay. None of these files import an earlier paper’s formalization. The modules use finite sets, natural numbers and the reals in Mathlib.

| Module | What the checked statements cover |
|---|---|
| [Profile](Frankl/Profile.lean) | Binary edge numbers, the two-face inequality and the gap at a power of two |
| [Loss](Frankl/Loss.lean) | The arithmetic needed when a set is split along a coordinate |
| [Faces](Frankl/Faces.lean) | The two faces of an actual downset, outgoing edges and the two shortfall counts |
| [Geometry](Frankl/Geometry.lean) | The edge bound including interior points, and a missing coordinate at equality |
| [Shortfall](Frankl/Shortfall.lean) | The arbitrary-order refinement of cube isoperimetry from [Lemma 1](../boundary/README.md), including orders exceeding the dimension |
| [Reserve](Frankl/Reserve.lean) | The disjoint partition of edges and the deduction for a finite family of nested levels with explicit pointwise caps. Covers the accounting in (6) with even a separate order allowed per level |
| [Cut](Frankl/Cut.lean) | The incoming-edge bound on arbitrary subsets of a rising support, from size-wise tests |
| [Arrows](Frankl/Arrows.lean) | Existence and uniqueness of the closure, and injections between generator classes |
| [Transfer](Frankl/Transfer.lean) | The grouped payment at one destination, for all real truncation parameters |
| [Delayed](Frankl/Delayed.lean) | The adjusted decreasing factor and comparison for all arrows at one destination, including the two-source case in [the delayed estimate](../layers/README.md) |
| [Allocation](Frankl/Allocation.lean) | Layer-by-layer compensation, bounds on shares, the finite telescoping identity and the formula for the remaining drop |
| [Credit](Frankl/Credit.lean) | The extra deduction from a weighted sign, including all incoming classes at an arbitrary destination in [the joint estimate](../joint/README.md) |
| [Fibre](Frankl/Fibre.lean) | The total number of omissions in an arbitrary subset of directions in a generator class |
| [Prefix](Frankl/Prefix.lean) | Sizes of lifted events, inclusion for nonconsecutive prefixes and the characterization of an omitted coordinate in an ideal |
| [Flexible](Frankl/Flexible.lean) | The general layer split, arbitrary groups of incoming classes for both local tests, a marked direction, and the uniform tail comparison from [the 1/21 estimate](../flexible/README.md) |
| [Atoms](Frankl/Atoms.lean) | Separation in first-section ideals, existence of singletons and pairing of generators when there is a unique singleton |
| [Pairing](Frankl/Pairing.lean) | Paired and incoming generators, the exact balance of their counts, and the marked-coordinate deduction in the [1/22 estimate](../paired/README.md) |
| [Facets](Frankl/Facets.lean) | Restoring all but one coordinate forces a one-step source or uses space in the root class |
| [Grouping](Frankl/Grouping.lean) | Payment by all sources together, including signed residuals, from the endpoint conditions in (7) of the [1/22 estimate](../paired/README.md) |
| [Harris](Frankl/Harris.lean) | The cumulative bound on omissions in a fixed direction using Harris–Kleitman |
| [ExitRule](Frankl/ExitRule.lean) | The induction on two faces for any functions satisfying the exit inequalities through a given order |
| [Slice](Frankl/Slice.lean) | Finite level decompositions of nonnegative real functions, integration of arbitrary signed scores, the weighted entrance inequality for rational rates and the full-support equality condition |
| [Multiple](Frankl/Multiple.lean) | Partition into destinations, sources and exits, with aggregate credit and rate increases for any finite set of marks under the stated local tests |
| [Projection](Frankl/Projection.lean) | Projection of a generator class into a later section under intersection cuts, and Harris–Kleitman lower bounds for cumulative and singleton classes under the stated downset hypotheses |
| [Tent](Frankl/Tent.lean) | Eleven integer boundary inequalities including the lines near density 1/4, and the quadratic bound on binary digit sums |
| [Envelope](Frankl/Envelope.lean) | From an intersection-closed family and bounds on two downsets to a score bound, including the large-parameter estimate for all real parameters at least 3 |
| [SectionCaps](Frankl/SectionCaps.lean) | [Nine rational consequences](../envelope/lines.md) of the score bound, proved for arbitrary finite families satisfying the displayed hypotheses |
| [First](Frankl/First.lean) | A column with minimum shadow has a singleton row in a separated intersection-closed family if the column occurs |
| [Cone](Frankl/Cone.lean) | Equal columns above a prefix with a minimal nonempty tail, and exclusions in later sections used [on nine points](../small/README.md) |
| [Information](Frankl/Information.lean) | Finite log-sum with zeros, variational bound, posterior samples, both marginals and the entropy bound for any finite mark channel with positive overlap |
| [Finite](Frankl/Finite.lean) | The four-union score on a lattice, including arbitrary weights with the stated marginal and common join. The thinning algebra and the final two constants given the entropy and mask inequalities |
| [Stabilize](Frankl/Stabilize.lean) | Compression with no loss of columns or growth in the degree cap, the resulting star structure and all deletion counts in [§6](../collision/README.md) |
| [Collision](Frankl/Collision.lean) | Label and projection budgets, moment identities, a quadratic mass bound, the posterior entropy calculation given the stated bounds, a crossing inequality and the final constants |
| [Clipped](Frankl/Clipped.lean) | Quadratic interpolation, the price breakpoint and the transfer from the smallest absence probability in [the clipped entropy lemma](../collision/clipped.md) |
| [Intrinsic](Frankl/Intrinsic.lean) | Existence and first variation of omission weights, equal supported frequencies, maximal columns and the deletion block, the fractional square identity, the triple polynomial, pair clipping and finite interval reductions in [the intrinsic argument](../intrinsic/README.md) |
| [Hidden](Frankl/Hidden.lean) | Hidden information and entropy cancellation given the core and tail estimates, two visible switches, the input budget, cubic expectations and the variance calculation |
| [Distances](Frankl/Distances.lean) | The three-distance bound by pair removal, its verification for binary columns, and the resulting second moment of the union of two independent rows |
| [Majorant](Frankl/Majorant.lean) | The full exponential comparison with the cubic polynomial, including the negative interval and the constant continuation past the vertex in [the finite-size proof](../hidden/calculation.md) |
| [Support](Frankl/Support.lean) | The two bounds on the number of columns of a separated union-closed family with minimal maximum frequency below one half |
| [Tilt](Frankl/Tilt.lean) | Minimizers for four tilts, first variations, maximality of the support, normalizer bounds and the marked block in [the finite column estimate](../dozen/README.md) |
| [Dozen](Frankl/Dozen.lean) | Arbitrary powers of missing mass, the diameter and fractional marking reductions, algebra of the entropy test and the frequency interpolation error |
| [PairSign](Frankl/PairSign.lean) | Odds ratio comparison and the cleared polynomial for the mixed derivative over the entire specified domain |
| [PairCurve](Frankl/PairCurve.lean) | The two-bit mutual information gain, derivatives and signs, convexity, monotonicity and the [transfer from a single certified tangent](../dozen/pair.md), including the singular endpoint |
| [Branches](Frankl/Branches.lean) | Both signs of the entropy multiplier, a counterexample to the earlier one-denominator inequality, the logarithmic tangent and a tail exclusion given the two margins |
| [Wide](Frankl/Wide.lean) | Three-column estimate on $[.34,.4]$, including the cubic test, diameter induction and its application to equal-frequency binary columns |
| [Moments](Frankl/Moments.lean) | Uncentered union moment, covering the three choices in [the all-size column proof](../columns/README.md) |
| [Window](Frankl/Window.lean) | Marked normalization estimates and frequency relaxation for all positive integral powers |
| [MarkScore](Frankl/MarkScore.lean) | Entropy accounting given the cost bounds, endpoint selection, quadratic submodularity and penalty estimates |
| [Discount](Frankl/Discount.lean) | The cubic comparison near marked rows, the pointwise penalty, the sum over fractional marks and the variance cancellation in [the tail](../columns/tail.md) |
| [BlockTrace](Frankl/BlockTrace.lean) | The centered second moment, entropy of a split, output cost and an identity for lifting singular directions in the [block estimate](../blocks/README.md) |
| [BlockKernel](Frankl/BlockKernel.lean) | Construction of the weighted projection and the second moment for supports with an affine spanning list, including dependent columns |
| [BlockRate](Frankl/BlockRate.lean) | Transfer from omission mean one half, the summed loss and the finite rank bound given the entropy and cost inputs |
| [BlockLift](Frankl/BlockLift.lean) | Prediction error after restriction, counting small singular values given their product and the estimates for the [asymptotic trace](../blocks/forecast.md) |
| [CouplingCost](Frankl/CouplingCost.lean) | Cell corrections, a uniform bound on the centered output score, and weighted Cauchy for the cost of changing a marginal |
| [CouplingVariation](Frankl/CouplingVariation.lean) | A rational divergence inequality, finite Pinsker, and centering under a conditional mixture |
| [CouplingGain](Frankl/CouplingGain.lean) | Entropy gain of a new output, including the unequal-history cost calculation with the stated inputs |
| [CouplingRate](Frankl/CouplingRate.lean) | Same-label accounting and the [four-point product obstruction](../coupling/transfer.md) given the aggregate information budgets |
| [SignalGram](Frankl/SignalGram.lean) | The logarithmic series and a Gram representation of the independent entropy defect |
| [SignalSign](Frankl/SignalSign.lean) | A 310-coefficient polynomial identity and positivity in the required quadrant |
| [SignalFifth](Frankl/SignalFifth.lean) | Pullback from the polynomial to the strict fifth-derivative sign |
| [SignalRolle](Frankl/SignalRolle.lean) | Hermite comparison by repeated Rolle, with no derivative required at the right endpoint |
| [SignalChain](Frankl/SignalChain.lean) | Five derivatives of both functions and continuity of the first derivative at zero |
| [SignalDiagonal](Frankl/SignalDiagonal.lean) | Global diagonal comparison and strict inequality off the stationary point in the interior |
| [SignalRoot](Frankl/SignalRoot.lean) | Existence and enclosures of the sharp parameters, including the stated decimal bounds |
| [SignalLog](Frankl/SignalLog.lean) | Two inequalities for log binary entropy and the sign needed for the mixed derivative |
| [SignalKernel](Frankl/SignalKernel.lean) | Product lower bound for the sign kernel on the entire closed square |
| [SignalSharp](Frankl/SignalSharp.lean) | Both pointwise estimates, legal probabilities, averaging the signs and the endpoint obstruction |
| [SignalMean](Frankl/SignalMean.lean) | Independent and conditional product measures, marked omissions and the variance term |
| [SignalSplit](Frankl/SignalSplit.lean) | Finite partition refinement, single-row marginals and the entropy chain rule |
| [SignalCap](Frankl/SignalCap.lean) | Union support witnesses and expected log cardinality after a split |
| [SignalHistory](Frankl/SignalHistory.lean) | Updating the common signs, preserving marginals and charging the dependent union |
| [SignalTree](Frankl/SignalTree.lean) | Joint induction over all remaining coordinates for arbitrary finite input and output laws |
| [SignalFamily](Frankl/SignalFamily.lean) | The [frequency theorem](../signals/README.md) from actual finite union-closed families, including a conditional bound for labelled rows and a numerical unconditional consequence |
| [CommonBinary](Frankl/CommonBinary.lean) | Binary entropy in bits, a tangent estimate and the product bound for the shared threshold |
| [CommonSlope](Frankl/CommonSlope.lean) | The tangent comparison up to omission probability five eighths |
| [CommonMean](Frankl/CommonMean.lean) | Averaging marks and forecasts, completing the square and rescaling the error |
| [CommonThreshold](Frankl/CommonThreshold.lean) | Realization by finite probability spaces, transition rules and output sizes |
| [CommonTree](Frankl/CommonTree.lean) | Induction over all remaining columns with arbitrary static marks |
| [CommonKL](Frankl/CommonKL.lean) | Binary relative entropy and transfer to a joint reference model |
| [CommonBudget](Frankl/CommonBudget.lean) | Input and output size bounds including information recoverable from an output |
| [CommonFamily](Frankl/CommonFamily.lean) | The [forecast cost and exact endpoint](../common/README.md) for a finite closed family |
| [CommonMixture](Frankl/CommonMixture.lean) | Posterior laws, model support and the approximate and exact mixture bounds |
| [CommonBlocks](Frankl/CommonBlocks.lean) | The entropy square term for a family with chosen representative columns |
| [CommonParabola](Frankl/CommonParabola.lean) | A quadratic interpolation bound for the independent union entropy defect |
| [CommonCoarse](Frankl/CommonCoarse.lean) | Log-sum for coarser prefixes and the forecast of a union bit |
| [CommonLoss](Frankl/CommonLoss.lean) | Entropy loss for a finite list of tests separating the supports of both laws |
| [CommonCount](Frankl/CommonCount.lean) | The [explicit finite column count](../common/columns.md) with a frequency cap |
| [TriangleMean](Frankl/TriangleMean.lean) | Three draws with replacement, cyclic averaging and adjacent products |
| [TriangleFrame](Frankl/TriangleFrame.lean) | Gram representation with a constant coordinate and projected products |
| [TriangleCondition](Frankl/TriangleCondition.lean) | Conditional Cauchy bound at fixed endpoints |
| [TrianglePrice](Frankl/TrianglePrice.lean) | Splitting the signed expression into positive and negative parts |
| [TriangleWedge](Frankl/TriangleWedge.lean) | Upper bounds on the Gram correction in both distance ranges |
| [TriangleOrder](Frankl/TriangleOrder.lean) | Monotonicity up to a common trial value and the short-diameter case |
| [TriangleSort](Frankl/TriangleSort.lean) | Reduction to ordered lengths including ties and repeated indices |
| [TriangleAverage](Frankl/TriangleAverage.lean) | Average of the signed comparison under the original law |
| [TriangleSigned](Frankl/TriangleSigned.lean) | Quadratic conclusion and extension of the mean-distance range |
| [TriangleDiameter](Frankl/TriangleDiameter.lean) | Direct proof by simultaneous deletion at the endpoints of a diameter |
| [TriangleSupport](Frankl/TriangleSupport.lean) | Small-support comparison for equifrequent binary columns |
| [TriangleBits](Frankl/TriangleBits.lean) | Weighted comparison for equifrequent binary columns |

The 32 statements associated with [the 685-member stage](../rows/eighth.md) include the exact square law for the all-zero event in [ZeroEvent](Frankl/ZeroEvent.lean), the family-level divergence bound for an internal restriction in [ZeroTrace](Frankl/ZeroTrace.lean) and the extreme distance and prefix estimates in [ZeroPrefix](Frankl/ZeroPrefix.lean). Their inputs include the internal count, three numerical log bounds and the row bounds. The interval calculations, choice of prefix, full row argument and final size exclusion are outside Lean.

The 34 statements associated with [the 653-member stage](../rows/weighted.md) include the finite distribution proof of the weighted entropy bound in [WeightedBit](Frankl/WeightedBit.lean), assuming the diagonal comparison. [PrefixReserve](Frankl/PrefixReserve.lean) checks the prefix adjustment and weight accounting. [BasePattern](Frankl/BasePattern.lean) proves the exact count of exterior patterns at any complete edge and a lower bound on the size of its base. The numerical coefficient tests and the complete argument for 653 remain outside Lean.

The 21 additional statements on [small dimensions](../rows/small.md) include [RowPower](Frankl/RowPower.lean), a proof of the power test for binary missing indicators. It centers the vectors, retains two terms of the Gram expansion and uses the projection of dimension one less than the column count. [SmallColumns](Frankl/SmallColumns.lean) verifies the two size reductions given their arithmetic hypotheses. The bounds on sections, the column estimate and the row exclusions are separate inputs.

The 36 [binary entropy statements](../rows/golden.md) include the seven-derivative interpolation argument in [SevenRolle](Frankl/SevenRolle.lean), the sign in [GoldenCurve](Frankl/GoldenCurve.lean), the log and coefficient bounds in [GoldenLogs](Frankl/GoldenLogs.lean) and [GoldenRemainder](Frankl/GoldenRemainder.lean), and the two-variable inequality, supremum enclosure, equality cases and averaged version in [GoldenPair](Frankl/GoldenPair.lean).

The 60 statements in the Triangle modules verify the [two reductions](../rows/triples-zh.md) to inequalities on at most three columns. The Lean inputs are pointwise tests on distances and a budget. The interpretation in terms of a three-bit entropy gain, the interval computations and the rest of the size argument are outside this verification.

The translation from a grouped sum to the variation of a function, the greedy order, the closing induction and the certificate computations are outside this formalization. In the earlier resampling results, the entropy arguments about conditioning on prefixes, the analytic lower estimates of Dumitru and Shao–Zhou, and the conversion of the numerical witnesses into theorems remain outside the formalization. The hidden-label resampling argument, the limiting order law, covariance arguments, analytic variance lemma and scalar enclosure code are also outside Lean. The earlier block rank arguments also use written proofs for entropy, spectral decomposition and limits. The four-point enumerations, history-dependent coupling constructions, product consistency and derivation of the aggregate budgets are outside Lean. The separate [signal proof](../signals/verification.md) includes the analytic estimates and the full finite induction from closure. The [threshold verification](../common/verification.md) describes the additional finite theorems and separates the asymptotic counting argument. The general conjecture remains open.

The 36 additional statements for the [701-member argument](../rows/lift.md) are in [EmptyTilt](Frankl/EmptyTilt.lean) and [SuffixFeedback](Frankl/SuffixFeedback.lean). They cover the adjusted mass, entropy, moments, sign of the correction, the dimension and price steps, and the deduction of one entropy ceiling when a common bound applies to every subset. The zero-event input bound and theorems in [ZeroEvent](Frankl/ZeroEvent.lean) and [ZeroTrace](Frankl/ZeroTrace.lean) now allow an arbitrary empty numerator. The simultaneous output estimate, suffix computation, earlier mathematical inputs and full conditional size bound require separate verification.

The 23 additional statements for the [fourteen-point proof](../rows/fourteen.md) are in [LocalWeights](Frankl/LocalWeights.lean) and [SixTail](Frankl/SixTail.lean). The first module treats actual finite union-closed families. It proves stability of the groups with common outside part, the signed sum over columns, sufficiency of negative-row generators and the formula for adjoining one generator. The second proves the full-row implication for a minimum upper shadow, change of scale, deficit, parity and size arithmetic given the bounds on the two parts. The local searches, density programs, entropy arguments and complete theorem are outside this check.

The ten statements in [FeedbackEntropy](Frankl/FeedbackEntropy.lean) cover the [fixed fifteen-column interval](../rows/fifteen.md). Under joint and local hypotheses they check the budget for one cell, retained bounds under iteration, the use of updated total entropy and the combination of the numerical ranges. The actual numerical exclusions, joint lower bounds and their application to all candidate families need separate verification.

The 31 statements in [ExternalPairs](Frankl/ExternalPairs.lean) concern the [four free-set bounds](../free/pairs.md). They prove the size bound for an exterior fibre, the support and transversal implications of deletion, the nested-pair survival count, size and rank estimates for extensions, and a contradiction from given scores with the four arithmetic gaps. The full probability systems and their 14 multiplier certificates are checked outside Lean.

The 43 statements in [SignedSupport](Frankl/SignedSupport.lean), [TracePolynomial](Frankl/TracePolynomial.lean), [TraceTransform](Frankl/TraceTransform.lean), [TraceAffine](Frankl/TraceAffine.lean) and [RankPolynomial](Frankl/RankPolynomial.lean) concern [polynomials on union-closed families](../free/polynomial.md). They use products of absence indicators to define degree. **patterns** proves the support bound on any transversal. **polynomial_degree** controls the degree of the signed transform on a minimum transversal. **push_rank** and **parity_trace** give the rank formula and a witness of the specified parity over each pattern. **avoid_values** and **even_rows** count rows with restricted sizes. The elementary conversion of ordinary polynomials into the absence basis appears in the written proof. The five-point enumeration and the [internal row calculations](../free/residues.md) run outside Lean.

The 30 statements in [Transversal](Frankl/Transversal.lean) and [WitnessChains](Frankl/WitnessChains.lean) concern [free sets through 2,084 rows](../free/balance.md). **Transversal.half_after_twenty** proves the free half on any ground of at least 21 points for union-closed families of size at most 2,814 with no nonempty row smaller than three. **Transversal.half_of_odd** reduces the rest to odd orders through 19. The extension results include the transversal bound, recovery of both choices in a witness union, its size and the monotone shift bounds. The numerical inequalities for small orders, including their aggregation over deletion states and the multiplier sums, are checked outside Lean.

The 42 statements in [MissingRow](Frankl/MissingRow.lean), [EightFaces](Frankl/EightFaces.lean), [RankLoss](Frankl/RankLoss.lean) and [Eleven](Frankl/Eleven.lean) concern the [seven- and eleven-point theorem](../free/seven.md). They prove missing-point and budget lemmas, the equality case for missing six-sets, nested double counts and the signed sum over ranks. In particular, **Eleven.six_free** proves the eleven-point assertion for actual finite union-closed families assuming the seven-point assertion on that ground. The proof of the seven-point input still requires checking the local restrictions, cover enumeration, sign conditions and numerical inequalities outside Lean.

The 72 statements for the [seven-edge argument](../rows/stopped.md) are in [WeakBias](Frankl/WeakBias.lean), [SixEdges](Frankl/SixEdges.lean), [ForkBases](Frankl/ForkBases.lean), [StopScore](Frankl/StopScore.lean), [StopTail](Frankl/StopTail.lean) and [StoppedFibre](Frankl/StoppedFibre.lean). They cover projection multiplicities and surviving biases, exact losses and a further row deletion, opposite bases, their size and incidence bounds, signed scores in any order, and the arithmetic for a stopped suffix. The stable fibre inequality follows from the weighted estimate at an empty prefix. The weighted estimate now follows from **RankMatching.weight_test**. The sorting dichotomy, numerical section bounds and some incidence and intersection counts are hypotheses where needed. The [685-member conclusion](../rows/seventh.md) also uses the free-set calculations and entropy estimates outside these modules.

The 48 further statements in [TraceMasks](Frankl/TraceMasks.lean), [RankBoundary](Frankl/RankBoundary.lean), [UpperRanks](Frankl/UpperRanks.lean) and [FibreBudget](Frankl/FibreBudget.lean) cover the representative columns, mask counts, exit directions, rank and Boolean tail comparisons, and the linear comparison for every family size from 685 onwards. The geometric test used by these modules is now a theorem in **StopRanks**. The numerical prefix and intersection-order calculations, the completeness of the search and the rest of the [701-member proof](../rows/ten.md) still require the written arguments or separate programs.

The 46 additional statements for [two deleted columns](../rows/double.md) are in [DoubleProjection](Frankl/DoubleProjection.lean), [SingletonLift](Frankl/SingletonLift.lean) and [DoubleBudget](Frankl/DoubleBudget.lean). They cover the collision count from squares, the restriction to one singleton, the group and degree sums and the implications of the finite exclusion table. The order enumerations, individual price estimates and numerical exclusion table are inputs to the corresponding arguments outside Lean.

The eight statements in [EarlyProjection](Frankl/EarlyProjection.lean) check the improved contribution of groups without the empty trace, the resulting sum, the contradiction for all sizes starting at 653 given the initial and slope comparisons, the short stops and the final case split of the [single-interval proof](../rows/bridge.md). The shadow test is proved separately. The prefix comparisons and computer searches still need their own checks.

The next 72 statements give the [rank theorem](../rows/boolean.md) from the upper shadows. [StopProfile](Frankl/StopProfile.lean) supplies the two-thirds boundary constant and the weighted entering-edge inequality. [ClassWeights](Frankl/ClassWeights.lean), [ExitFlow](Frankl/ExitFlow.lean) and [BoundarySum](Frankl/BoundarySum.lean) normalise the classes and retain the exits when summing the transfers. [StopEvents](Frankl/StopEvents.lean) identifies the increasing events on opposite faces. [StopRanks](Frankl/StopRanks.lean) proves **boundary**, **exit_sum**, **compare** and **missing**. No boundary test is left as a hypothesis of these four results. [RankMatching](Frankl/RankMatching.lean) proves the equivalence with an incidence matching via the finite Hall theorem in Mathlib. [WeightedMatch](Frankl/WeightedMatch.lean), [WeightedRanks](Frankl/WeightedRanks.lean) and [DirectMatch](Frankl/DirectMatch.lean) cover arbitrary row scores, increasing weights, the integer weight test and fixing the one-step extensions.

The 57 further statements for the [labelled matching](../rows/matching.md) restrict generator weights separately for each requested coordinate. See [MarkedWeight](Frankl/MarkedWeight.lean), [MarkedEntry](Frankl/MarkedEntry.lean) and [MarkedArrow](Frankl/MarkedArrow.lean). The transfer charges only positions reached by a selected label. [LabelledMatch](Frankl/LabelledMatch.lean) imposes the additional local implication and [LocalLabels](Frankl/LocalLabels.lean) restricts each active label to its own face. **Labelled.assign** in [LabelExtension](Frankl/LabelExtension.lean) includes all requested one-step extensions. **RankDefect.tail_bound** in [RankDefect](Frankl/RankDefect.lean) allows one unit of excess for every missing request in the chosen tail. The examples and program counts are separate from these proofs.

The 63 statements on [five complete edges](../rows/bottom.md) include the general [product bound](Frankl/RareBlock.lean) using the Mathlib four functions theorem and the [balanced deletion](Frankl/JointRow.lean) below a minimal joint row. [FiveBottom.eight](Frankl/FiveBottom.lean) proves the eight-point bound assuming the five-base diagram, projected degree cap, minimality, the numerical lower bounds and the seven-point internal cap. [TwoMarks.two](Frankl/TwoMarks.lean) proves the special case of Long's completion theorem needed here. [SidePair.pair](Frankl/SidePair.lean) proves agreement on the entire lower face with an extra point of degree at least $D-1$, given the two marked columns, their degrees, the bases, minimality and the stated empty-row and singleton conditions. The last two deductions on generators and the second route using every witness union are in the written proof only.

The 90 further statements for the [signature argument](../rows/signatures.md) cover the proof from the explicit minimality assumptions in [MinimumProjection.Global](Frankl/MinimumProjection.lean). The ground is represented by the point type. Minimum size is expressed by Frankl's conclusion for every smaller union-closed family of at least two rows, and the second minimality assumption covers the same size with at least one unused point. The file proves positivity of each directional edge count, the variable deletion argument yielding five edges, and the bounds in `top_effect` and `triple`. They use [EdgeSignature](Frankl/EdgeSignature.lean), [ShatteredPairs](Frankl/ShatteredPairs.lean), [DeletionLists](Frankl/DeletionLists.lean) and [SignatureBands](Frankl/SignatureBands.lean). The normalization to `Global` and the independent small examples are separate. No numerical row-count or density hypothesis is used in these results.

The 60 statements for [three-mark completion](../rows/three-marks.md) prove the full result from union closure, the empty row, at least ten rows, and the stated degree inequalities. [TraceReduction](Frankl/TraceReduction.lean) includes singleton removal, one and two marks, and the final arithmetic. [BareThree](Frankl/BareThree.lean) covers two rounds of generator deletions. [LaterTrace](Frankl/LaterTrace.lean) supplies the second addition at a possibly larger exterior base. [TraceAccounting](Frankl/TraceAccounting.lean) and [PairCuts](Frankl/PairCuts.lean) handle the 64 masks, including the persistence of the selected generators. [ThreeMarks.complete](Frankl/ThreeMarks.lean) gives strict failure with at most seven extra rows. In the same file, `on_smaller_ground` and `projected` include a change of point type for the same-size case. The numerical example through 692 rows depends separately on the written 701-row proof and certificates.

The 19 statements for [two covering bases](../rows/cover.md) start with the same `MinimumProjection.Global` hypotheses. [TwoBases.cover](Frankl/TwoBases.lean) includes both proper common subrows and the loss of two compared with the selected projected maximum. The same file proves the two individual strict comparisons, the equality case, the count after removing a possible coincidence, and both weighted estimates in `weighted` and `four_rows`. The local examples are separate.

The 27 statements for the [731-member argument](../rows/band.md) include [LiftEdges](Frankl/LiftEdges.lean) on true edges, diagonal pairs, distinct lifts, selection and coincidences. [RetainedLoss](Frankl/RetainedLoss.lean) proves the internal-row estimate with a changed reference, the divergence merge and supporting forms, the parallel-pair estimate, and two arithmetic steps for the middle positions. The random ordering and the numerical checks are separate. The whole size bound has not been formalized.

The 49 statements for the [relative average size bound](../average/README.md) start with [UnionImage](Frankl/UnionImage.lean) and [Rising](Frankl/Rising.lean). [RelativeSize](Frankl/RelativeSize.lean) proves the real and integer inequalities, including the case of Reimer's theorem. [RelativeRows](Frankl/RelativeRows.lean) applies these results to edges and fibres. The equality criterion and part of the [ordering application](../average/verification.md) use written arguments.

The 48 statements for the [one-fifth gap](../average/gap.md) include the complete low-average theorem [AverageGap.abundant](Frankl/NearAverage.lean) and the stronger internal-density implication [AverageGap.sparse_gap](Frankl/NearAverage.lean). [Verification details](../average/verification.md#one-fifth-gap) list the seven modules and the separate tests.

The 103 statements on [subcube stability](../stability/README.md) culminate in [EdgeStability.dyadic_minimum and ellis_eleven](Frankl/DyadicWitness.lean). [Statement audit and finite checks](../stability/verification.md) describe the full proof of the infimum formula for positive indices, the sharp linear coefficient and the treatment of arbitrary orientations.

A further 58 statements cover the [gap above one](../average/cone.md) and the power-of-two version of internal sparsity. The [main file](Frankl/LargeGap.lean) derives abundance directly from closure, a nonempty member and the displayed bound on the mean. It also gives an integer criterion and a form with the empty set adjoined. The [scope and test record](../average/verification.md#cone-gap) distinguishes these results from the supplemental table of integer recurrences.

The 46 statements for the [53/48 gap](../average/lines.md) include the [induction over internal rows](Frankl/BinaryGrowth.lean), [real and integer criteria](Frankl/BinaryAverage.lean), and the two linear tests. See the [verification record](../average/verification.md#two-lines) for the scope of the proofs and supplementary comparisons.

## Separate kernel checks

The [kernel report](kernels.json) covers 4492 audited statements together with their dependencies. The Lean default and paranoid checkers, lean4lean, nanoda, con-leche and con-ron accepted the export. The reports for `Frankl.SmallColumns.dyadic_caps`, `Frankl.EarlyProjection.usual`, `Frankl.RepeatedBlocks.multiply_bound` and `Frankl.DenseLimit.margin` list only `propext`. The proof `Frankl.FourLevels.input124` uses no axioms. The proof `Frankl.FiniteThreshold.next_injective` lists `propext` and `Quot.sound`. The other 4486 list `propext`, `Classical.choice` and `Quot.sound`. The uncompressed NDJSON export used for this run has SHA-256 `0d024ee5cc166f4e39c1475fc0a568734ed2ceed9c9a729a84bd26e41944ee09`. Build and resolution show as skipped in the JSON because the kernel comparison operates on a completed export. The ordinary build and Lean replay run before it.

On Linux with bubblewrap and user namespaces, run `bash replay.sh` from `formal/`. On a minimal host where mounting `/run/user` fails, the [wrapper](sandbox.py) provides an empty temporary parent for just that mount.

```sh
COMPARATOR_BWRAP="$PWD/sandbox.py" bash replay.sh
```

Another 22 statements give the [two rate bounds](Frankl/LimitRates.lean) and the [greatest convex rate for the specified cost](Frankl/SharpSplit.lean). The [test](Frankl/SplitLimit.lean) allows the rank to depend on both face sizes. See the [hypotheses](../average/verification.md#limits-of-the-recurrence).

The [generator argument](../average/classes.md) adds 57 statements, including the [low-average criterion](Frankl/ClassCriterion.lean), the [sharp infimum under an up-closure condition](Frankl/ThirdSharp.lean) and an [integer increment](Frankl/ClassLines.lean). See the [scope of verification](../average/verification.md#generator-classes).

The [minimum-shadow proof](../average/minimum.md) adds 61 statements. [ShadowCriterion](Frankl/ShadowCriterion.lean) proves the $7/5$ bound with the mean taken over nonempty rows and the majority threshold over the original family. [Verification and finite checks](../average/verification.md#minimum-shadow).

The [truncation proof](../average/truncation.md) adds 105 statements. [FullCriterion](Frankl/FullCriterion.lean) gives the $71/47$ criterion for the original and augmented row counts. [CutCriterion](Frankl/CutCriterion.lean) gives the version with the mean over nonempty members. [Verification scope](../average/verification.md#truncation-and-integer-scores).

The [recursive deletion test](Frankl/ShadowLift.lean) and [product construction](Frankl/ShadowProduct.lean) lead to the [exact infimum for increasing families](Frankl/ShadowBarrier.lean). These 23 statements include the construction above every fixed size threshold. [Scope and independent checks](../average/verification.md#increasing-families).

The [15/8 mean size test](../average/weighted.md) adds 270 statements in `Frankl.WeightedGap`. [TraceSteps](Frankl/TraceSteps.lean) carries all eligible estimates on one deletion path. [FifthGrid](Frankl/FifthGrid.lean) proves the four weighted rates from the previous 50 estimates. [ThreeFaces](Frankl/ThreeFaces.lean) uses `SmallBlocks.Data` for the stronger internal bound. [TraceCover](Frankl/TraceCover.lean) checks all 88 linear regions. [FifteenEighths](Frankl/FifteenEighths.lean) proves both counting conventions, integer versions and the bounds at 731. The [90 local inputs](../average/verification.md#refinement) are supported by external certificates.

[The exact internal gap](../average/refinement.md) adds 78 statements in `Frankl.SmallBlocks`. [ClassRefinement](Frankl/ClassRefinement.lean) transfers every class-size threshold. [BlockCharts](Frankl/BlockCharts.lean) bundles the 90 local assumptions. [SharpGlobal](Frankl/SharpGlobal.lean) gives the direct and integer forms, infimum, nonattainment and the nine-row obstruction. The [stability result](../average/concentration.md) adds 44 statements in `Frankl.MeanStability`. [MeanConcentration](Frankl/MeanConcentration.lean) locates a large subfamily near density $5/16$. [DefectSpectrum](Frankl/DefectSpectrum.lean) and [MeanModels](Frankl/MeanModels.lean) classify all limiting densities. The construction direction uses no local assumptions. See [verification](../average/verification.md#refinement) for the 5,069 external certificate leaves.

The [11/6 criterion](../average/adjacent.md) adds 145 statements. [ShortColumns](Frankl/ShortColumns.lean) proves the required row count reduction, [PairedRows](Frankl/PairedRows.lean) gives the two-count inequality, [PairCover](Frankl/PairCover.lean) handles the 22 boxes and [ElevenSixths](Frankl/ElevenSixths.lean) includes both integer forms. It uses the same 50 local estimates as the 9/5 proof. [Verification scope](../average/verification.md#eleven-sixths).

The [9/5 criterion](../average/signed.md) adds 101 statements. [FibreBias](Frankl/FibreBias.lean) bounds internal row counts, [FiveCuts](Frankl/FiveCuts.lean) handles a sparse range, and [AllRates](Frankl/AllRates.lean) proves all twelve increments from [Inputs](Frankl/RateGrid.lean). [NineFifths](Frankl/NineFifths.lean) gives the criterion in both conventions. The 24 earlier and 26 additional score estimates in the inputs have [separate checks](../average/verification.md#nine-fifths).

The [classification of limiting densities](../average/spectrum.md) adds 43 statements. [ThirdCorners](Frankl/ThirdCorners.lean) treats all consecutive binary thirds. [GapSpectrum](Frankl/GapSpectrum.lean) and [FirstCorner](Frankl/FirstCorner.lean) give the losses at intermediate densities. [FourLimits](Frankl/FourLimits.lean) proves both directions of the classification and [PlateauValues](Frankl/PlateauValues.lean) computes the infima on a sequence of intervals. None of these arguments has an external score hypothesis.

The [sharp density bounds](../average/profile.md) add 116 statements. [DyadicDensity](Frankl/DyadicDensity.lean) gives strict lower bounds and matching infima with both exact density and minimum density, including arbitrarily large examples. [FillUpper](Frankl/FillUpper.lean) accounts for the added rows. These results have no external score assumptions. For [the extension to one fifth](../average/endpoint.md), [DensePower](Frankl/DensePower.lean) uses [Inputs](Frankl/DenseScores.lean), which includes [SmallFirst](Frankl/DenseEdge.lean) and seven other estimates with [separate checks](../average/verification.md#sharp-densities).

The [7/4 criterion](../average/quarter.md) adds 112 statements. [QuarterTest](Frankl/QuarterTest.lean) and the lower bounds in [QuarterMinima](Frankl/QuarterMinima.lean) assume [Rule](Frankl/ProjectedCaps.lean), consisting of five earlier and nineteen additional local estimates. These have [separate certificate checks](../average/verification.md#seven-quarters). [TripleLimit](Frankl/TripleLimit.lean) and [TripleSlack](Frankl/TripleSlack.lean) give the triple count, linear bound and characterization of equality without those assumptions.

The [six-row minimum and 1.71 criterion](../average/sharp.md) add 74 statements. [MeanTest](Frankl/MeanTest.lean) and [MeanMinimum](Frankl/MeanMinimum.lean) assume the five local estimates in [FaceRule](Frankl/MeanFaces.lean), checked by separate rational certificates. [SixUnique](Frankl/SixUnique.lean) classifies the weight-18 examples at six rows without these estimates. [Verification scope](../average/verification.md#the-six-row-minimum).

The [level set argument](../average/levels.md) adds 111 statements. [MeanCriterion](Frankl/MeanCriterion.lean) gives the $8/5$ result with both original and augmented row counts, each in mean and integer forms. [Scope and independent checks](../average/verification.md#level-sets-and-parity).

[FullRows](Frankl/FullRows.lean) through [SixInternal](Frankl/SixInternal.lean) add 42 statements on the [largest increasing subfamily](../average/inside.md). [InsideSharp](Frankl/InsideSharp.lean) gives the exact supremum with an arbitrary lower cutoff on the number of rows. [Scope and checks](../average/verification.md#largest-increasing-subfamily).

The [face criterion](../fc/README.md) adds 82 statements. [FaceNetwork](Frankl/FaceNetwork.lean) gives the fixed-weight and existence equivalences for arbitrary prescribed sets. [CompleteTest](Frankl/CompleteTest.lean) also supplies the characterization using one negative test per marked point. [Scope and independent checks](../fc/verification.md).

The [floor price program](../fc/bracket.md) adds 14 statements. [FloorPrice](Frankl/FloorPrice.lean) extends floor prices to superadditive functions. [FloorMinimum](Frankl/FloorMinimum.lean) proves attainment and the bound on the original threshold. The convergence estimate for the two programs together is written separately. [Verification scope](../fc/verification.md#two-finite-programs)

The [relative margin argument](../fc/relative.md) adds 37 statements. [DistanceLayers](Frankl/DistanceLayers.lean) bounds the two radii and [UniformGrid](Frankl/UniformGrid.lean) gives the finite minimum and its uniform error. [Verification scope](../fc/verification.md#relative-margins)

The [single price function](../fc/shares.md) adds 112 statements. [IndependentMean](Frankl/IndependentMean.lean) removes the consistency condition on weights. [GridValue](Frankl/GridValue.lean) proves convergence with a uniform error estimate. [ScalarPrice](Frankl/ScalarPrice.lean) proves the minimum formula and [FinitePrices](Frankl/FinitePrices.lean) covers the finite LP. [Verification scope](../fc/verification.md#independent-weights)

The [algorithm for all uniformities](../fc/computable.md) adds 97 statements. [MeanInterval](Frankl/MeanInterval.lean) proves the two-sided error estimate and arbitrary precision for the supremum over tables with bounded integer weights. The equivalence to a finite LP and the exact values for triples have [separate proofs and checks](../fc/verification.md#computing-the-threshold).

The [four-uniform interval and three further bounds](../fc/quad.md) add 39 statements. [NewSmall](Frankl/NewSmall.lean) includes the two-sided bound for quadruples, with the lower bound proved from [124 rows](Frankl/QuadData.lean). [Scope](../fc/verification.md#small-uniformities)

The [direct construction](../fc/lift.md) adds 67 statements. [ExactAverage](Frankl/ExactAverage.lean) proves the least upper bound from the divisibility hypothesis, including the realizations, their single-edge deletions and the two evaluations for seven- and nineteen-element sets. [Detailed scope](../fc/verification.md#sharpness-in-lean)

The [sharp average degree results](../fc/central.md) add 62 statements. [CentralArithmetic](Frankl/CentralArithmetic.lean) proves sufficiency at the stated threshold for every admissible uniformity, [CentralTable](Frankl/CentralTable.lean) proves the incidence and eigenvector identities, and [CentralEntries](Frankl/CentralEntries.lean) proves integrality and positivity. The construction and stability arguments at this revision are described in the [scope notes](../fc/verification.md#exact-averages).

The [second correction](../fc/second.md) adds 75 statements. [SecondBound](Frankl/SecondBound.lean) proves the family of sufficient averages, [RateControl](Frankl/RateControl.lean) gives an explicit uniform error on that side, and [BalancedEnergy](Frankl/BalancedEnergy.lean) proves the exact energy and an obstruction conditional on the slot counts, moment bound, cuts and projection. The [verification record](../fc/verification.md#second-correction) separates these statements from the written allocation and asymptotic argument.

The [integer correction](../fc/integer.md) adds 78 statements. [OptimalPlan](Frankl/OptimalPlan.lean) and [DegreeCorrection](Frankl/DegreeCorrection.lean) prove a sufficient average strictly below the earlier one for every $k\ge5$. [SpectralError](Frankl/SpectralError.lean), [IncidenceCover](Frankl/IncidenceCover.lean) and [ExpansionGap](Frankl/ExpansionGap.lean) give deterministic criteria used for the lower bound. The matching and asymptotic arguments are [written proofs with separate finite examples](../fc/verification.md#integer-correction).

The [average degree results](../fc/threshold.md) add 104 statements. [RayleighPrice](Frankl/RayleighPrice.lean) proves the quadratic criterion. [DegreeShift](Frankl/DegreeShift.lean) gives the bound for quadruples and [OptimalShift](Frankl/OptimalShift.lean) optimizes the parameter at larger ranks. [DegreeWindow](Frankl/DegreeWindow.lean) controls the remaining interval. The [verification record](../fc/verification.md#average-degree) describes the proofs of the local counts and the separate graph constructions.

The [twelve-point theorem for triples](../fc/triples.md) adds 113 statements. [TwelvePoints](Frankl/TwelvePoints.lean) gives the construction on any number of disjoint copies of seven explicit triple patterns, including relabellings and unused marks. Lean checks the balance tables from the generators. The [component classification and separate computation](../fc/verification.md#triple-extensions) use Python.

The [finite extension bound](../fc/witness.md) adds 56 statements. [SmallWitness](Frankl/SmallWitness.lean) bounds the size of the ambient set needed to disprove FC. [LeastCopies](Frankl/LeastCopies.lean) proves order independence for fixed tests. The refinement using link sizes and the specific 17-point extension are covered by the [written arguments and separate checks](../fc/verification.md#finite-extensions).

The [restricted tests at optimal degree](../fc/degree.md) add 50 statements. [LinearMorris](Frankl/LinearMorris.lean) gives the linear-system scores and normalization. [MixedCounts](Frankl/MixedCounts.lean) proves the joint conclusion with strict budget slack from either set of incidence counts. [Exact formal scope and four examples](../fc/verification.md#degree-counterexamples).

The [minimal systems](../fc/critical.md) add 38 statements. [TightCriterion](Frankl/TightCriterion.lean) gives the full classification given a positive vector at equality. [TwoDegrees](Frankl/TwoDegrees.lean) proves minimality from explicit local counts. [Formal scope, written construction and examples](../fc/verification.md#minimal-systems).

The [sparse systems](../fc/sparse.md) and [component networks](../fc/components.md) add 84 statements. [BlockMinimum](Frankl/BlockMinimum.lean) proves the exact split. [LinearBound](Frankl/LinearBound.lean) recovers Long's criterion on linear systems and proves necessity more generally. [RegularThreshold](Frankl/RegularThreshold.lean) proves the regular threshold and the obstruction to small complete subsystems under a finite expansion hypothesis. [Written existence proof and program checks](../fc/verification.md#sparse-systems).

The [uniform examples](../fc/uniform.md) add 59 statements. [Vaughan](Frankl/Vaughan.lean) proves the seven-point example for both tests. [UniformFailure](Frankl/UniformFailure.lean) proves the Morris counterexample at each uniformity from four onward. [Further written arguments and finite checks](../fc/verification.md#uniform-generators).
