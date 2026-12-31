# Scope and reproduction of the face criterion

**AI research draft without independent human peer review.** [Proof](README.md) · [中文](proof-zh.md) · [Algorithms](algorithm.md) · [Lean replay](../formal/README.md)

## Flow preprint

The [12-page draft](../docs/frankl-flow-v1.pdf) and [TeX source](../docs/frankl-flow-v1.tex) point to [revision 015caef9](https://github.com/shenhuang343/frankl/tree/015caef9fbef80fe93170ea751bf0346d97194d76c3f5e2019fd632631970c64). Its count of 2824 statements refers to the project audit at that revision. The independent [table check](check_flow_preprint.py) reads the TeX file in this revision. It verifies the introduction's 49-row construction and recomputes the face matrices, scores, numbers of copies and seven balances in Section 7. For Section 9 it computes local counts directly from the displayed triples. It checks the long rotation bounds, the maximum synchronous costs, the paired rotations and the numerical budgets. It does not parse or validate the mathematical prose.

Run from the repository root. The PDF build uses pdfTeX 1.40.26 and TeX Live 2025/dev/Debian with the source date fixed. With other distributions the bytes may differ.

```sh
set -eo pipefail
python3 -IBS fc/check_flow_preprint.py
p=frankl-flow-v1
d=$(mktemp -d)
cp "docs/$p.tex" "$d"
(
  cd "$d"
  export SOURCE_DATE_EPOCH=1798416000 FORCE_SOURCE_DATE=1
  for i in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error "$p.tex"
  done
)
cmp "$d/$p.pdf" "docs/$p.pdf"
sha256sum "docs/$p.pdf"
```

The SHA-256 digest of the PDF is `c2c467db73ffee77fbf11f2a8b293693adf19ca77fee43500a3798746af5ca5c`. See [finite extensions](#finite-extensions) for the direct reconstruction of all 42,201 rows and [triple extensions](#triple-extensions) for the separate classification check.

## Formal statements

The twelve modules below add 82 audited statements. The main theorems are about arbitrary finite sets of marks $V$ and prescribed rows $P\subseteq2^V$. A test is allowed to be empty. The support may include unused marks. Neither $P$ nor an extension has to contain the empty set. The equivalences concerning existence of weights assume $V$ is nonempty and use an infinite type for labels to allow arbitrarily many new points. Every individual extension is finite.

| Step | Lean declarations and source |
| --- | --- |
| Directed cut compression and integration | [DirectionCuts](../formal/Frankl/DirectionCuts.lean), `extend`, `integrate` |
| Directional scores and cube boundaries | [DirectionalBalance](../formal/Frankl/DirectionalBalance.lean), `cost_eq`, `adjustment` |
| Transfer with the retained term in (2) | [FaceTransfer](../formal/Frankl/FaceTransfer.lean), `retained` |
| Tests with a full face and fixed-weight equivalence | [OneFace](../formal/Frankl/OneFace.lean), `reduction`, and [FaceExtensions](../formal/Frankl/FaceExtensions.lean), `extension_faces` |
| Existence of weights or strict witnesses in every direction | [SingleTests](../formal/Frankl/SingleTests.lean), `best`, and [FaceAlternative](../formal/Frankl/FaceAlternative.lean), `alternative` |
| Extension construction and characterization of FC | [TagLift](../formal/Frankl/TagLift.lean), `tag`, and [CompleteTest](../formal/Frankl/CompleteTest.lean), `iff_certificate`, `iff_negative` |
| Feasible flows and incoming cuts with real capacities | [Intake](../formal/Frankl/Intake.lean), `cut_bound`, and [DeficitEnergy](../formal/Frankl/DeficitEnergy.lean), `feasible` |
| Final equivalences for fixed weights and FC | [FaceNetwork](../formal/Frankl/FaceNetwork.lean), `Frankl.SingleFace.network_fixed` and `Frankl.SingleFace.network_complete` |

The proof uses previously checked generator lemmas in this repository. In Lean the networks have harmless loops and their flow functions are restricted by the finite sets of arcs used in the formulas. Counting the variables, algorithmic complexity, the rational search, the integer certificate formats and all program executions below are outside the formal proofs. The general Frankl conjecture remains open.

## Finite checks

* [exhaust.cpp](exhaust.cpp) independently computes the signs for all stable tests and for tests with a full lower face. It uses a union table and a subset transform. For $n=4$ there are 4,960 union-closed families, of which 77 have at least one full lower face. For every one of the 65,536 prescriptions and all $6^4$ vectors with coordinates in $\{0,\ldots,5\}$, the two violation flags agree. Of 84,934,656 comparisons, 36,963,896 have a negative witness on both sides. [Output for $1\le n\le4$](exhaust.txt).
* [validate_flows.py](validate_flows.py) compares `Face.cut` with direct minimization over all increasing subevents. It generates every possible increasing event in each dimension from zero through four and all capacity and demand vectors in $\{0,1,2,3\}^n$. The largest case runs 172,032 flow problems, using 7,581 nested pairs of events. It checks a minimum score and maximal cardinality on failure, and capacities and net inflow on success. [Output](flows.txt).
* [cases.py](cases.py) runs the [solver](solve.py) and [independent integer checker](verify.py) on all 276 prescriptions for $1\le n\le3$. It checks the [two fixtures](examples), including [Pulaj's weights and a shorter negative combination](algorithm.md#pulajs-example), and rejects six deliberate corruptions. These include a missing flow, duplicate or over-capacity arcs, a wrong potential, an invalid deletion and wrong multiplicities.
* The same script reproduces the **FC classification** of the 24 entries of Tables 1 and 2 of [C. D. Long, version 2](https://hexagonmath.org/pdf/2612.06648v2), with 17 FC and 7 non-FC. The checks concern the threshold one half. They do not verify all the optimal marked frequencies in that paper. [Output](cases.txt).

## Commands

From the repository root, with Bash, Python 3.10 or later, and a C++20 compiler supporting the undefined behavior sanitizer, run the following. The Python scripts use only the standard library.

```sh
set -eo pipefail
out59=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all fc/exhaust.cpp -o "$out59/test"
"$out59/test" | diff -u fc/exhaust.txt -
python3 -IBS fc/validate_flows.py | diff -u fc/flows.txt -
python3 -IBS fc/cases.py | diff -u fc/cases.txt -
for name in sunflower pulaj; do
    f=fc/examples/$name
    python3 -IBS fc/solve.py "$f.json" > "$out59/$name.json"
    python3 -IBS fc/verify.py "$f.json" "$out59/$name.json"
    cmp "$f.cert.json" "$out59/$name.json"
done
```

For the Lean proofs use [the full replay instructions](../formal/README.md). The integer checker does not import the solver. It reconstructs each negative witness as a family of sets and uses the input labels directly for both kinds of certificates. Finite testing can detect implementation mistakes and does not establish the universal statements by itself.

## Uniform generators

[Restricted tests](uniform.md) · [中文](uniform-zh.md) · [Equations and exact constants](uniform.py) · [Point orbits](seven.py) · [Generator orbits](five.py)

The nine modules add 59 audited statements. The ground for the examples is explicitly a finite subset of the natural numbers. The universal conclusion concerns each integer $k\ge4$.

* [MorrisTests](../formal/Frankl/MorrisTests.lean) identifies the restricted test family in `ordinary`, relates its balance to the integer score and proves rejection by a positive potential. [SixBlocks](../formal/Frankl/SixBlocks.lean) gives the six quadruples, their seven-point support, strict scores and failure of FC. [Vaughan](../formal/Frankl/Vaughan.lean) proves the simultaneous assertion for this base case, with sum strictly below one. Finite equalities are reduced by the kernel.
* [BlockProduct](../formal/Frankl/BlockProduct.lean) proves the cardinality and score identities. [TraceFC](../formal/Frankl/TraceFC.lean) proves `hitting` for arbitrary disjoint finite blocks. [UniformEvents](../formal/Frankl/UniformEvents.lean) computes the lifted sets, [UniformMargins](../formal/Frankl/UniformMargins.lean) their scores and [EnoughChoices](../formal/Frankl/EnoughChoices.lean) the binomial estimate.
* [UniformFailure](../formal/Frankl/UniformFailure.lean) proves `Frankl.Restricted.failure_every_uniformity` on at most $3k+20$ marks. The formal conclusion for general $k$ gives a nonzero nonnegative integer vector with all restricted scores nonnegative and no FC. The strict solution and the simultaneous equalities for general $k$ use the separate written argument in [Section 4](uniform.md#4-simultaneous-strict-solutions-for-the-equalities). The 18-point construction, classifications and general necessary inequality in Sections 1, 5 and 6 are outside the Lean checks.

The direct checker [uniform.py](uniform.py) computes lower faces and their translates by the generators. It checks both matrix certificates, the short extension's sizes and balances by trace counts, and positive solutions for all three exceptional orbits. It uses exact fractions to check both products of the alleged inverse with the eight by eight matrix, the solution and the row norms. It compares the eight equations against uncompressed counts for all $1\le s\le m$ with $2\le m\le7$, and checks selected larger sizes. It also checks the two ratios bracketing the maximum in Section 4, the rational bound there, and the displacement estimate. [Output](uniform.txt).

The [point enumeration](seven.py) begins with the empty system. It extends each orbit representative by every possible extra quadruple, computes orbits by all point permutations and retains one representative per orbit. Every system can be reached by deleting and then reattaching one quadruple after relabelling. At each level it also checks the sum of orbit sizes against $\binom{\binom n4}b$. The 859 orbit representatives include systems with unused marks. For each failure it checks a strictly negative integer combination of the original restricted rows. For each pass it verifies the weights and independently checks a flow or negative certificate for the full criterion. [Output](seven.txt).

The [generator enumeration](five.py) uses only connected systems. The columns encode each point by the subset of generators containing it. A multiset of nonzero columns up to row permutation determines the system up to relabelling. Order the rows of a connected system with each after the first meeting the union of earlier ones. Its next row is obtained by choosing one to four old points and adding as many new points as needed. All these choices are tried, up to all permutations of the rows, with repeated rows excluded. This gives 5,463 orbits. The restricted matrices are computed independently by inclusion-exclusion. A nonempty selection of rows with union $U$ contributes $(-1)^{r+1}2^{n-|U|}$ for selection size $r$, in entries $(i,j)$ with $i$ in their intersection and $j\in U$. The lower cube contributes $-2^{n-1}$ on the diagonal. Integer elimination proposes a negative combination checked by multiplication. Remaining systems receive independent positive flow checks. [Output](five.txt).

From the repository root run

```sh
set -eo pipefail
for name in uniform seven five; do
    python3 -IBS "fc/$name.py" | diff -u "fc/$name.txt" -
done
```

All enumeration and arithmetic here use the Python standard library. The proof of the all-uniformity minimum also uses [Long's triple implication](https://hexagonmath.org/pdf/2612.06648v2). The explicit six-edge example and its lift are independent of that input.

## Sparse systems

[Networks by components](components.md) · [Expansion and degree bounds](sparse.md) · [中文算法](components-zh.md) · [中文证明](sparse-zh.md)

The following fifteen modules add 84 audited statements.

* [SliceCosts](../formal/Frankl/SliceCosts.lean), [BlockMinimum](../formal/Frankl/BlockMinimum.lean) and [LinkSplit](../formal/Frankl/LinkSplit.lean) prove the product formula, the two-block split of the network condition, the link and hitting-event identities, and the removal of free coordinates. Repeated application gives the split over all components.
* [AvoidLoss](../formal/Frankl/AvoidLoss.lean), [BiasStep](../formal/Frankl/BiasStep.lean) and [PetalBound](../formal/Frankl/PetalBound.lean) bound the discarded rows, the increase in relative bias and the resulting price, including chosen subsets of the link members. [PairEnergy](../formal/Frankl/PairEnergy.lean) gives the local and quadratic inequalities.
* [HeightRepeat](../formal/Frankl/HeightRepeat.lean) and [RepeatEnergy](../formal/Frankl/RepeatEnergy.lean) count repetitions first at a fixed height, then over all heights. [SparseEnergy](../formal/Frankl/SparseEnergy.lean) and [SparseBound](../formal/Frankl/SparseBound.lean) give the contradiction under expansion, and the necessary degree threshold for general uniform systems.
* [PetalPay](../formal/Frankl/PetalPay.lean) bounds the cost of an increasing event missing the bottom by examining the coordinates on which membership depends. [PackedLinks](../formal/Frankl/PackedLinks.lean) lets several conditions share the directional capacities. [LinearBound](../formal/Frankl/LinearBound.lean) proves necessity of Long's local inequalities in general and the equivalence for linear systems. [RegularThreshold](../formal/Frankl/RegularThreshold.lean) gives the regular linear threshold, the theorem `local_global` **conditional on finite expansion**, and the obstruction on the support of a subfamily. In the code `Uniform P r` means edge size $r+1$.

The probabilistic existence argument in [Section 4](sparse.md#4-existence-with-expansion-on-all-small-subsystems), algorithmic complexity, the examples, solver and independent checker are outside the formal proof.

[component_cases.py](component_cases.py) compares the local minimum against all nonempty increasing subevents in dimensions zero through four. It tests every nonempty increasing event with weights in $\{0,1,2,3\}$, giving 42,752 tests in dimension four and 1,305 in smaller dimensions. It compares the full and local solvers, each with a separate certificate checker, on all 276 prescriptions through three points, 300 seeded samples on four through eight points and two nine-point cycles. It checks the two stored examples, rejects eight invalid certificates and verifies both kinds of certificates on connected systems with 600 points. [Output](component_cases.txt).

From the repository root run

```sh
set -eo pipefail
python3 -IBS fc/component_cases.py | diff -u fc/component_cases.txt -
out=$(mktemp -d)
for name in sunflower pulaj; do
    f=fc/examples/$name
    python3 -IBS fc/components.py "$f.json" > "$out/$name.json"
    python3 -IBS fc/check_blocks.py "$f.json" "$out/$name.json"
    cmp "$f.blocks.json" "$out/$name.json"
done
```

## Minimal systems

[Deterministic construction](critical.md) · [中文证明](critical-zh.md) · [Generator and tests](critical.py) · [Output](critical.txt)

The following nine modules add 38 audited statements.

* [FullPrice](../formal/Frankl/FullPrice.lean) gives the fixed-vector equivalence on linear uniform systems when no weight exceeds twice any other. [MaxRatio](../formal/Frankl/MaxRatio.lean) proves equality propagation for a subsystem on a possibly smaller ground. [CriticalSystem](../formal/Frankl/CriticalSystem.lean) applies this argument to the restricted tests and FC. The negative conclusion includes every proper subsystem on its own support.
* [RepeatedMark](../formal/Frankl/RepeatedMark.lean) gives a strict loss in a repeated direction, and [TightCriterion](../formal/Frankl/TightCriterion.lean) proves `critical_iff` for arbitrary connected uniform systems with a positive vector satisfying the displayed equality in the paper. It checks the equivalence with linearity and local minimization directly, without calling a spectral theorem.
* [DegreeRemainder](../formal/Frankl/DegreeRemainder.lean) proves that the remainder is nonzero and identifies the integer degree threshold. [TwoDegrees](../formal/Frankl/TwoDegrees.lean) proves `minimal_of_counts` from the local incidence counts, linearity and connectivity. [SlotBound](../formal/Frankl/SlotBound.lean) verifies the integer bounds on the proposed parameters in both cases, and [SlotTotals](../formal/Frankl/SlotTotals.lean) verifies the two row sums, neighbor counts and rational matching identities.

The existence proof uses additional written steps. Clearing denominators, matching the slots by bijections, passing to a connected component, constructing the partite and cyclic copies, and excluding cycles have not been formalized. The direct family of quadruples and the Python implementation are also outside the proof assistant.

From the repository root run

```sh
set -eo pipefail
python3 -IBS fc/critical.py | diff -u fc/critical.txt -
```

The script checks the parameters at $\delta=0$ for $4\le k\le256$. For $4\le k\le9$ it builds a partite template and chooses shifts. It checks the zero-shift connected layer, the unit shift, all part indices, degrees, neighbor counts and the uniqueness of each neighbor of every point of index zero. Translation of indices covers the other layers. The `lift` lines give $k$, the layer count, low and high point counts, and edge count. For $4\le k\le6$ it also expands all edges explicitly and reconstructs the degree and incidence conditions from the resulting lists.

The separate direct construction of quadruples is checked at seven values of $t$ through $t=1000$. In the 16-point example, the [local solver](components.py) produces one positive certificate for the system and nine negative ones for its single-edge deletions. All ten are checked with the [independent verifier](check_blocks.py). Each point originally had degree at least two, so none is lost in these single deletions. The field after the classification is the number of blocks verified, followed by the largest block size.

## Degree counterexamples

[Strict solutions at minimum maximum degree](degree.md) · [中文](degree-zh.md) · [100 points](examples/hundred.json) · [605 points](examples/strict.json)

The ten modules below add 50 audited statements.

* [DisjointEvent](../formal/Frankl/DisjointEvent.lean) computes the size and score of a product of punctured cubes with possible unused coordinates. [LinearMorris](../formal/Frankl/LinearMorris.lean) derives the two restricted tests, including the normalization when the slack vanishes. `Vaughan` permits sum one and `Equalities` requires sum strictly below one.
* [ThreeRoles](../formal/Frankl/ThreeRoles.lean), [SparseMorris](../formal/Frankl/SparseMorris.lean) and [SparseVaughan](../formal/Frankl/SparseVaughan.lean) give the local counts and the two solutions for the three-class construction. [LeafLoss](../formal/Frankl/LeafLoss.lean) shows that every common weighting must vanish at every leaf. [SparseFailure](../formal/Frankl/SparseFailure.lean) excludes the remaining weights by a maximum ratio. This yields `failures`, with strict budget slack guaranteed if $h+1<r$.
* [MixedRoles](../formal/Frankl/MixedRoles.lean) encodes the five neighbor counts through a linear form with arbitrary input values, gives a second comparison vector and proves an integer solution to the Morris inequalities. [StrictBudget](../formal/Frankl/StrictBudget.lean) proves positivity, all five equations and the strict budget statement. [MixedCounts](../formal/Frankl/MixedCounts.lean) proves the divisibility for the extra class and the combined theorem `strict_at_minimum`.

The formal conclusions take a linear uniform family with the prescribed local counts as input. Existence of arbitrarily large such families, the handling of all girths, and the claims about concrete files use the additional written and computational proofs. The Lean conclusion `Pass` gives nonnegative integer scores with a nonzero nonnegative integer vector. Strictly positive integer scores in the paper follow by clearing denominators in the explicit rational solution. The formal conclusion `Equalities` is over nonnegative reals and requires a strict budget. No classification of all degree-optimal examples is used.

[degree.py](degree.py) checks the incidence parameters for $\delta=1$ and the coefficients of $C,E$ separately for $4\le k\le256$. It uses the exact large powers for $4\le k\le16$. It constructs the 100-point example and two explicit lifts on 2,800 and 2,275 points. It also checks core lifts at $k=6,7$ by translation. [Output](degree.txt). The [extra class script](strict_degree.py) checks the two coefficients for $r$ a power of two from 4 through 256, and the exact powers at $r=4,8,16$. It constructs the example on 605 points and verifies all entries of its five-by-five neighbor count matrix. [Output](strict_degree.txt).

For each of the four fully expanded examples, both the restricted size and the full weighted score are calculated at **every** mark by inclusion-exclusion on the generators, independently of the local margin identities. Simplicity of the links and the local counts are checked from the edge lists. The [negative verifier](check_blocks.py) reconstructs the local cuts and checks 156, 4,368, 5,200 and 1,400 blocks respectively. These computations use Python integers and fractions.

```sh
set -eo pipefail
for name in degree strict_degree; do
    python3 -IBS "fc/$name.py" | diff -u "fc/$name.txt" -
done
for name in hundred strict; do
    f=fc/examples/$name
    python3 -IBS fc/check_blocks.py "$f.json" "$f.blocks.json"
done
```

## Finite extensions

[English proof](witness.md) · [中文证明](witness-zh.md)

The 56 additional audited declarations include the following steps.

| Statement | Formal proof |
| --- | --- |
| The squared norm of any balance vector | [CubeSigns](../formal/Frankl/CubeSigns.lean), `balance_square` |
| Hadamard's bound and nonnegative inverse | [OrthogonalDet](../formal/Frankl/OrthogonalDet.lean), `square_det_bound` and [FaceMatrix](../formal/Frankl/FaceMatrix.lean), `dual_order` |
| Parity divisor and bounded integer solutions | [ParityDivisor](../formal/Frankl/ParityDivisor.lean), `det_multiple` and [IntegerCopies](../formal/Frankl/IntegerCopies.lean), `bounded_copies` |
| Strict deficits with bounded counts | [TestMatrix](../formal/Frankl/TestMatrix.lean), `negative_counts` |
| Increasing families of any admissible size | [CopyLabels](../formal/Frankl/CopyLabels.lean), `increasing_count` |
| Union closure and balances on exterior classes | [TraceClasses](../formal/Frankl/TraceClasses.lean), `merge_joined` and [TraceTotals](../formal/Frankl/TraceTotals.lean), `merge_mark` |
| Tags of any positive common size with enough choices | [MiddleTags](../formal/Frankl/MiddleTags.lean), `middle_tags` and [CodedWitness](../formal/Frankl/CodedWitness.lean), `encode_on` |
| Main finite bound | [SmallWitness](../formal/Frankl/SmallWitness.lean), `coded_witness`, `coded_iff`, `fixed_ambient`, `small_extension` |
| The least counts and order independence | [LeastCopies](../formal/Frankl/LeastCopies.lean), `reachable_le`, `terminates`, `same_counts` |

Theorem 1 is formalized for arbitrary nonempty finite sets of marks. The main finite version takes $s,r$ with $r>0$ and $\binom{s}{r}\ge n$ as inputs. It gives a witness on any prescribed ambient ground of at least $n+(n-1)^2+s$ points including all marks, assuming the common certificate fails. The formal proof uses one tag per direction. The algorithm's chunking, the bound in terms of link sizes, the variant using nested tests and all example calculations are outside the Lean proofs.

Run from the repository root using Python 3.10 or newer.

```sh
python3 -IBS fc/extension_cases.py | diff -u fc/extension_cases.txt -
python3 -IBS fc/seventeen.py | diff -u fc/seventeen.txt -
```

The first script compares the [constructor](extension.py) with the saved reports for [six](examples/six.extension.json), [pulaj](examples/pulaj.extension.json), [hundred](examples/hundred.extension.json) and [strict](examples/strict.extension.json). The [checker](check_extension.py) validates the input certificates, recomputes omitted proportions and conditional biases by local set enumeration, and checks the trace counts and strict deficits. On the two seven-point inputs it generates the entire extension and reconstructs it by taking all unions of a list of generators. The output columns give marks, extra points, total copies, maximum copies and base mode. For expanded cases they also give total rows, maximum marked balance and generator count. The two larger cases use only bounds for the base and no global cube. They give witnesses with at most 10 and 16 new points respectively. Six types of report corruption per example must be rejected.

For $1\le n\le5$ the script enumerates all systems of incomparable generators of size at least three, including empty systems. Across these 1,472 inputs it verifies 163 negative cases in both input formats and materializes all 163 of the extensions from the block solver. It checks certificates of FC on the remaining inputs. The least-count procedure is tested with forward and reverse initial queues.

The second script constructs the [17-point family](seventeen.py) directly and recovers all 42,201 rows under unions of 210 generators. It checks all frequencies and inclusion of the six quadruples. No optimization output is needed to replay this example. These are finite tests of the programs, which have not been verified in Lean.

## Triple extensions

[English proof](triples.md) · [中文证明](triples-zh.md) · [Lean theorem](../formal/Frankl/TwelvePoints.lean)

The 113 additional audited declarations prove the twelve-point construction for any disjoint union of copies of the seven patterns, including zero multiplicities and additional unused marks. [TwelvePoints](../formal/Frankl/TwelvePoints.lean) states the premise explicitly by embeddings of the triples. It has no upper bound on the number of copies. The formalization includes the following steps.

* [TestLists](../formal/Frankl/TestLists.lean), [ProductBalance](../formal/Frankl/ProductBalance.lean) and [ListWitness](../formal/Frankl/ListWitness.lean) handle products, signs and the exterior traces. The shared trace lemmas now accept an arbitrary finite index type.
* [TestRotation](../formal/Frankl/TestRotation.lean), [RotationPadding](../formal/Frankl/RotationPadding.lean), [ShortRotations](../formal/Frankl/ShortRotations.lean) and [ParallelCopies](../formal/Frankl/ParallelCopies.lean) justify the three types of lists. [RotationCounts](../formal/Frankl/RotationCounts.lean) proves the uniform bounds by arithmetic on arbitrary natural numbers.
* [TableCriteria](../formal/Frankl/TableCriteria.lean) clears the denominators and [RelabelTests](../formal/Frankl/RelabelTests.lean) transports the counts. Each of the seven patterns has both a table and a calculation from generators. For example [TripleD4](../formal/Frankl/TripleD4.lean) checks the integer inequalities and [ReadD4](../formal/Frankl/ReadD4.lean) verifies the table by computing the base and tests. The calculation uses `decide +kernel`.

The classification step is separate. We use the list of connected non-FC components in [Long, Theorem 1](https://hexagonmath.org/pdf/2612.06648v2) and check it independently. The paper's sharp infima are not used. The extension to any fixed finite list of non-FC systems in Section 5 is a written argument.

Run from the repository root with Python 3.10 or later.

```sh
python3 -IBS fc/triple_class.py | diff -u fc/triple_class.txt -
python3 -IBS fc/triple_schedules.py | diff -u fc/triple_schedules.txt -
```

The [classification check](triple_class.py) starts with one triple. On all 471 one-step extensions it runs the component solver and verifies its exact certificate. The queue stores one representative per isomorphism class of connected negative systems. Only after the search does the program compare the seven negative and seventeen minimal positive types to the two tables. [Counts](triple_class.txt)

The [second check](triple_schedules.py) enumerates subsets on at most nine points to compute all sizes and balances. It reconstructs the [short lists](triple_powers.json) by increasing the count at a mark with largest remaining balance, starting from the positive part of each base balance scaled by the other base factors. It compares those lists with the saved file, checks the synchronous, single and paired inequalities and gives a supplementary bound of 851 tests. The [output](triple_schedules.txt) gives the type, $T$, first size beyond the synchronous table, largest cost in that table, number of positive sizes checked separately, maximum cost after splitting for these sizes (three for P1), and final budget.

Here is the argument for the supplementary bound. P1 always costs at most three. For each other type and $m\ge T(T-1)$, writing $m=qT+r$ gives $q\ge r$, so $m=(q-r)T+r(T+1)$ costs at most $2T+1$. Below that threshold, initialize a cost of zero at zero and allow all positive multiples of any $g\ge T$ at cost $g$ up to the stated budget. Then for each $1\le r<T$ and in increasing order of $m\ge r$, allow the cost for $m-r$ plus the cost for $r$ from (2) or (4). Each update concatenates valid lists. An initial sentinel exceeds the budget and cannot create a successful bound. All 67,058 positive sizes below the six thresholds meet their budgets. These scripts are outside the Lean proofs.

## Average degree

[English proof](threshold.md) · [中文证明](threshold-zh.md) · [Examples](average_degree.txt)

The 104 additional audited statements include the following results.

* [PetalDeficit](../formal/Frankl/PetalDeficit.lean) starts with a non-FC linear system, recovers increasing events from the negative tests and obtains strict local inequalities simultaneously. [ShortestPetal](../formal/Frankl/ShortestPetal.lean) and [PetalComparison](../formal/Frankl/PetalComparison.lean) justify the choice of the minimizing set and the comparison between its points and the center.
* [PetalSquare](../formal/Frankl/PetalSquare.lean) gives the weighted square bound. [PetalGrowth](../formal/Frankl/PetalGrowth.lean), [FourCharges](../formal/Frankl/FourCharges.lean) and [FourPetals](../formal/Frankl/FourPetals.lean) handle the size estimates, including all exceptional cases. [RayleighPrice](../formal/Frankl/RayleighPrice.lean) proves Theorem 2 for finite linear systems of possibly different edge sizes. The example showing sharpness of the local factor is a written calculation.
* [DegreeShift](../formal/Frankl/DegreeShift.lean) proves the average degree test, including the two convenient integer conditions. [OptimalShift](../formal/Frankl/OptimalShift.lean) proves the optimized upper bound at every uniformity at least five and the comparison with $D/r$. These implications use the definition of FC directly. They do not require a classification of small systems or an enumeration.
* [ShiftedCounts](../formal/Frankl/ShiftedCounts.lean) proves the average and minimality from the shifted neighbor counts. The negative conclusion after deletions assumes an infinite ambient label type. [ShiftCapacity](../formal/Frankl/ShiftCapacity.lean) checks feasibility, the rational incidence identities and individual row totals. [DegreeWindow](../formal/Frankl/DegreeWindow.lean) locates the root, justifies the integer choice and proves the interval estimates for the root formula. The actual construction of arbitrarily large linear systems by matching slots and graph lifts, the limiting argument after deleting one edge, the direct numerical comparison in (1) for quadruples and the asymptotic notation use written proofs.

From the repository root on Python 3.10 or later run

```sh
python3 -IBS fc/average_degree.py | diff -u fc/average_degree.txt -
python3 -IBS fc/critical.py | diff -u fc/critical.txt -
```

The [first program](average_degree.py) uses exact rational bisection to enclose the positive root. The upper endpoint gives a sufficient average, which it rounds upward to nine decimal places. The first rows give uniformity, construction average, sufficient average and Long's sufficient average. It checks the parameters and incidence identities through uniformity 256. The program fills low slots first to reduce the required number of copies. The formal argument uses equal proportions on both sides.

For edge sizes three through eight, the program takes every nondecreasing tuple of local potentials from $\{1,2,3,5,8,13\}$. It evaluates the prices by testing every nonempty subset of each petal. For the tuples satisfying $B_i<y_i$ throughout, it checks (4) for all choices of local weights in $\{3,4\}$. The `local` lines give edge size, tuple count, retained count and checks. There are 459,728 such checks. This finite sample is supplementary to the general proof.

For uniformities four through seven the program generates all edges of an example and recomputes all degrees, connectivity, distinct neighbors and the eigenvector equation from the sets. The `lift` lines give uniformity, shift, vertex and edge counts and the distribution of the number of high points per edge. The [underlying code](critical.py) also supports the earlier unshifted construction and reproduces its previous log. The programs are outside the Lean proofs.

## Integer correction

[English proof](integer.md) · [中文证明](integer-zh.md) · [Sufficient averages and integer certificates](integer_degree.txt) · [Lift checks](integer_lifts.txt)

The 78 additional audited statements include these results.

* [IntegerResidual](../formal/Frankl/IntegerResidual.lean) and [DegreePlan](../formal/Frankl/DegreePlan.lean) encode the two choices of perturbation at a point and the costs of the degree classes. [RoundedEdges](../formal/Frankl/RoundedEdges.lean) uses the integer counts on edges and at points. [RoundBounds](../formal/Frankl/RoundBounds.lean) supplies estimates for the chosen parameter. In [OptimalPlan](../formal/Frankl/OptimalPlan.lean), `integral_average` proves FC at the corrected bound for every $k\ge5$. The proof does not impose any extra restrictions on the degree distribution.
* [RootFraction](../formal/Frankl/RootFraction.lean) and [DegreeCorrection](../formal/Frankl/DegreeCorrection.lean) show that the correction is strictly positive. In `precise_average` it is written as $k$ times `saving` divided by `profit`. Here `saving` is $V_D$. With the notation of the paper, `unitPay` is $D+2bz+C$. Substituting `mid` $=kx+h$ into `profit` gives $k(K+C)$. This last translation between the formulas uses ordinary algebra in the written proof. It is also checked in exact quadratic arithmetic through $k=256$.
* [SpectralError](../formal/Frankl/SpectralError.lean) proves `negative_of_gap` for an arbitrary nonzero vector $v$, a symmetric matrix $M$ and a gap $c>0$ on the orthogonal complement. The strict hypothesis is $c\mathcal Q(v)+\|(M-DI)v\|^2<0$. [IncidenceCover](../formal/Frankl/IncidenceCover.lean) proves `cover_nonFC` given a negative definite form and the specified neighbor counts under projection onto labels. The non-FC statement assumes an infinite ambient label type.
* [CutIntegral](../formal/Frankl/CutIntegral.lean) and [MedianCut](../formal/Frankl/MedianCut.lean) pass from weighted cuts to energy bounds, using a median for signed functions. In [ExpansionGap](../formal/Frankl/ExpansionGap.lean), `cut_gap` supplies the gap for a nearly constant vector. With row sums at most $d_0$, cut coefficient $b_0$ and $2|v_i-x|\le x$ for $x>0$, the condition is $4d_0(c+d_0-D)\le b_0^2$. This weaker constant is sufficient for (15). The additional combined lemmas `cut_obstruction` and `residual_obstruction` use the particular vector $Mw$. The proof in Section 6 uses $w_i+e_i/(D+J_i)$ instead and applies the general lemmas.
* The balanced allocation, the probabilistic estimate over all cuts, the incidence construction, the moment and asymptotic estimates, the two subsequences and the synthesis of the lower bound are written arguments. The finite examples have separate computational checks. Neither the asymptotic conclusion nor the finite construction programs have been verified end to end in Lean.

From the repository root on Python 3.10 or later run

```sh
python3 -IBS fc/integer_degree.py | diff -u fc/integer_degree.txt -
python3 -IBS fc/integer_lifts.py | diff -u fc/integer_lifts.txt -
```

The [first program](integer_degree.py) works with rational pairs representing $x+y\sqrt N$, using exact comparisons with a separate branch for square $N$. It checks the two upper formulas and their strict ordering for $5\le k\le256$. For the five lower examples, each `system` line gives $k,n,m$, the exact non-FC average, its decimal rounded down and the two sufficient averages rounded up. For quadruples both sufficient averages use $34/15$. The `strict` lines give $k$, number of updates, least margin in $Dy-Ay$ and largest value of $y$.

The [second program](integer_lifts.py) takes the finite parameters from the table. It independently generates the slots, evaluates the vector using row and column sums and computes each offset in order. For every label it constructs the full neighborhood at copy zero and checks all neighbors are distinct and give a positive margin. Translation by one takes this copy to the next and preserves every edge orbit and weight. For $k=4,5$ it also expands every edge into an ordinary set and repeats the checks directly on the entire lift. Each output line gives $k$, the lifted vertex and edge counts, exact average, least margin and largest value of $y$.

## Second correction

[English proof](second.md) · [中文证明](second-zh.md) · [Both endpoints and allocation checks](second_degree.txt)

There are 75 additional audited statements in `Frankl.TwoRounds`. All three layers below work with arbitrary real numbers once their stated hypotheses are supplied.

* [TwicePoint](../formal/Frankl/TwicePoint.lean) handles the integer count of incident edges and the error at an atypical degree. [TwiceEdge](../formal/Frankl/TwiceEdge.lean) shows the sum of perturbations on an edge has the specified fractional part, even if its number of high points is outside the two adjacent target values. [SecondScale](../formal/Frankl/SecondScale.lean) and [SecondSum](../formal/Frankl/SecondSum.lean) sum these bounds and apply the quadratic criterion. [SecondMargins](../formal/Frankl/SecondMargins.lean) and [SecondBound](../formal/Frankl/SecondBound.lean) prove FC for every $k\ge5$ throughout the specified interval of $F$. The theorems are `varying_average` and `twice_average`.
* [SecondSaving](../formal/Frankl/SecondSaving.lean) proves `corrected_formula`. In its notation `benefit` is $kF^2P$, `profit` is $k(K+C)$ and `target` is $T(F)$. The equality for `profit` follows by substituting `mid` $=kx+h$ into the definition in [SecondScale](../formal/Frankl/SecondScale.lean). [RateError](../formal/Frankl/RateError.lean) proves positivity of `spread` $=V$ and the error estimates for the numerator. [RateControl](../formal/Frankl/RateControl.lean) gives (3) as `uniform_error`, with `regularRate` $=kK$. These numerical translations are also checked separately. The comparison with the first correction is a written argument with a finite exact check for $5\le k\le13$.
* [EdgeMoment](../formal/Frankl/EdgeMoment.lean) gives the algebra on a factored matrix $M=NN^\top-\operatorname{diag}(J_i)$, with no simplicity assumption on $N$. [MomentGap](../formal/Frankl/MomentGap.lean) gives a sufficient obstruction using upper bounds on the two moments instead of equality. [SlotEquality](../formal/Frankl/SlotEquality.lean) and [BalancedEnergy](../formal/Frankl/BalancedEnergy.lean) give (23) as `Balanced.energy`. The hypotheses `Balanced` specify two classes, two edge types, row counts, class totals and the two local equalities. The hypotheses also include $(M-DI)w=e$ and the factorization. The theorem `Balanced.obstruction` also takes the cut, row and error bounds and the projection of a uniform system to the labels. It excludes both the restricted test and FC on an infinite ambient label type. Its parameters `c` and `x` are the entire spectral gap and the center of the scaled vector, respectively $cD$ and $Fx$ in Section 8.

The choice of rational proportions, exceptional classes, counts realizing the two equalities, estimates in (14)–(22), random matching, incidence lifts and passage to the supremum are written arguments. Neither asymptotic formula is an end-to-end Lean theorem. Section 4 onwards assumes sufficiently large $k$. The lower examples displayed for small $k$ use the [separate finite constructions](integer.md#8-finite-examples-with-integer-certificates).

From the repository root on Python 3.10 or later run

```sh
python3 -IBS fc/second_degree.py | diff -u fc/second_degree.txt -
```

The [program](second_degree.py) uses the exact arithmetic routines from [integer_degree.py](integer_degree.py). For each $5\le k\le256$ it checks the formula for $T$ at both endpoints by comparing the ratio of bills to profits against (2). It checks (3), $V\ge1/(8k(k+1))$ and the strict improvement at the left endpoint. Each table row gives $k$, the first correction, the two second corrections rounded up to fifteen decimal places and the minimizing endpoint among the two. This last comparison uses exact values, so printed decimals may tie while the true values differ.

For each $16\le k\le256$ it also chooses one rational $p$ just below $T(F_0)-a$ and verifies (12). It checks the proportions of groups, both edge sums, the conditional splitting in (18)–(20), available capacities, the expression for the energy in (23), its negative sign, and the mean squared error before the last point rounding. The last line lists $k$ and the exceptional class from (13). The finite checks do not construct the entire large incidence graph, check all its cuts or infer non-completeness from a negative value at a single vector.

## Exact averages

[English proof](central.md) · [中文证明](central-zh.md) · [All seven-element sets](seven_uniform.txt) · [Verification from the sets](check_seven.txt)

The 62 statements in `Frankl.FourLevels` added here include the following.

* [FourLevels](../formal/Frankl/FourLevels.lean) defines the plan and checks the two local inequalities. [FourSums](../formal/Frankl/FourSums.lean) sums the inequalities and applies the quadratic criterion. In `Plan.Valid` the parameters `U`, `C`, `W`, `unitPay`, `rate` and `bill` give $U,C,W,p,R,B$ of (2). [CentralLevels](../formal/Frankl/CentralLevels.lean) and [CentralValidity](../formal/Frankl/CentralValidity.lean) check (6) and the hypotheses, including the exact quotient in (1). [CentralArithmetic](../formal/Frankl/CentralArithmetic.lean) specializes the criterion under the divisibility hypothesis as `divisible_complete`. The theorem `seven` uses only $13575|V|\le9068|P|$ in addition to the usual hypotheses. In Lean `Uniform P r` means the edge size is $r+1$. The upper bound permits unused marked points if the average still meets the threshold.
* [CentralTable](../formal/Frankl/CentralTable.lean) proves the eigenvector identity from the three point counts as `Good.eigen` and the mean from the raw populations as `Good.mean`. The two sets of margins of the incidence table are `Index.row` and `Index.column`. [CentralEntries](../formal/Frankl/CentralEntries.lean) proves positivity and integrality of all populations, entries and quotas by substitution of $2b+3$ and $u+1$ for $h,u$, with $b,u$ natural. The theorem `seven_divisibility` gives the necessary divisibility of both counts at the specified average for $k=7$.
* The [earlier minimality criterion](../formal/Frankl/CriticalSystem.lean) works on an infinite ambient label type, as do the non-FC statements about arbitrary fresh points. The common divisor in (10), the allocation of positions, switching, connectivity and cyclic copies, synthesis of the lower bound, and the stability and rigidity statements in Section 7 are written arguments at this revision. These parts do not depend on the success of a finite search.

From the repository root run the following on Python 3.10 or later.

```sh
python3 -IBS fc/central.py | diff -u fc/central.txt -
python3 -IBS fc/central_coefficients.py | diff -u fc/central_coefficients.txt -
python3 -IBS fc/central.py --sets | cmp fc/seven_uniform.txt -
python3 -IBS fc/check_seven.py | diff -u fc/check_seven.txt -
```

[Central](central.py) scans $7\le k\le3000$, evaluates the formulas, both margins, exact quotient, common divisor and switching bounds for each admissible $k$. The [output](central.txt) gives the bit lengths of the reduced numbers of points and edges. [Coefficient checks](central_coefficients.py) use bivariate polynomials with rational coefficients. They expand both shifts in the proof and check the identities for the counts and an alternative per-incidence sum. In the program this sum uses $b+cs-kz+(f+2hs)j+o$ for a point of type $(s,z)$ and edge of type $(j,o)$. Its total on one point is $ab+\ell(f+1)$ and on one edge is $(h+1)^2J$. The [coefficient report](central_coefficients.txt) checks the full rectangular ranges, including the constants.

The option `--sets` generates the [sorted list](seven_uniform.txt) on labels $0,\ldots,9067$ by matching and deterministic switches. The [separate checker](check_seven.py) imports no generator code and does not rely on the order of labels. It checks set sizes, the support, the reduced mean, uniqueness of all 285,075 unordered pairs used, connectivity and the margins. It computes $s$ from degree, $j$ from the first point bits, $z$ from the number of incident $j=1$ edges and $o$ from the second point bits. It reconstructs $3Y$ from these data, checks each weighted neighborhood directly, and hashes the exact file. The minimum-size statement for arbitrary admissible uniformities uses the written switching argument. No enumeration of union-closed extensions or proper subsystems is needed.

## Sharpness in Lean

[Direct construction](lift.md) · [中文证明](lift-zh.md) · [Least upper bound and two evaluations](../formal/Frankl/ExactAverage.lean)

The additional 67 audited statements in `Frankl.FourLevels` prove sharpness via a second realization of the table. The last file gives `approximants` for arbitrarily large connected minimal FC systems at the stated mean, `strict_upper` for every non-FC system in the set of means, and `exact_average` for the least upper bound. The two explicit specializations are `exact_seven` and `exact_nineteen`.

In the definition of `nonFCMeans r` the union of the edges is required to be nonempty. The type of labels ranges over infinite types in Lean universe zero with decidable equality. The sets and systems themselves are finite. This permits any finite number of extra labels for the extensions in `FC`. The upper bound `divisible_complete` also holds on finite ambient types. The parameter $r$ is one less than the edge size. The hypothesis $(r+1)r\mid2(2^r-1)$ in natural numbers is the divisibility condition in the theorem. The term `target r` is `cutValue (r+1) (den r)`, where `den r` is $2^r-1$ over the reals. The ratio in `mean` is taken on `P.biUnion id` even after deletion.

* [QuotaSplit](../formal/Frankl/QuotaSplit.lean) distributes integer counts with three prescribed margins. [CellMatching](../formal/Frankl/CellMatching.lean) constructs each assignment by equal finite cardinalities. [CentralMatching](../formal/Frankl/CentralMatching.lean) applies this to both orientations of the table and proves existence of a finite pattern. The assumptions on the table are proved in the preceding files.
* [LinkCode](../formal/Frankl/LinkCode.lean) proves uniqueness of the lifted edge through two distinct points. [LiftProfile](../formal/Frankl/LiftProfile.lean) identifies each edge label, proves linearity and preserves the two profiles. [LiftComponent](../formal/Frankl/LiftComponent.lean) extracts an induced connected component. [CyclicComponent](../formal/Frankl/CyclicComponent.lean) bounds the number of points in every such component below by the modulus. [FourRealization](../formal/Frankl/FourRealization.lean) uses a final natural-number coordinate, fixed to zero on all constructed points, so that the ambient type is infinite.
* [EqualIncidence](../formal/Frankl/EqualIncidence.lean) computes the mean on that component. [RealizedCritical](../formal/Frankl/RealizedCritical.lean) verifies the eigenvector and all assumptions of [CriticalSystem](../formal/Frankl/CriticalSystem.lean), and shows one-edge deletion preserves support. The theorem on the least upper bound then uses the Archimedean property of the reals.

In particular the lower bound at the supremum no longer relies on a written existence argument. The proof here permits a very large number of copies. It does not formalize the separate claims about the smallest scale and every multiple of it, or the stability argument of Section 7 in [the note](central.md). The file and arithmetic checks for the smaller explicit example remain separate from this construction.

## Small uniformities

[English proof](quad.md) · [中文证明](quad-zh.md) · [Lean bounds](../formal/Frankl/NewSmall.lean) · [Exact arithmetic output](check_quads.txt)

The additional 39 audited statements in `Frankl.FourLevels` include the upper bounds for $k=4,5,6,8$ and the two-sided interval `four_interval` for $k=4$.

* [TripleCharge](../formal/Frankl/TripleCharge.lean) and [CoreSelection](../formal/Frankl/CoreSelection.lean) choose subsets before the new degrees are known. [QuadArithmetic](../formal/Frankl/QuadArithmetic.lean) proves the two comparisons for every ordered triple of bit pairs by `decide +kernel` and passes from integers to reals. [ShortDemand](../formal/Frankl/ShortDemand.lean) and [QuadSystem](../formal/Frankl/QuadSystem.lean) use the original costs even when the incidence count uses only three points. [NewQuad](../formal/Frankl/NewQuad.lean) gives the two sufficient integer inequalities.
* In [FourLevels](../formal/Frankl/FourLevels.lean) the coefficient conditions now stand on their own. [FourSums](../formal/Frankl/FourSums.lean) takes the ratio condition as an explicit hypothesis when applying the quadratic criterion. [CentralValidity](../formal/Frankl/CentralValidity.lean) supplies that proof in the divisible case. Its sufficient condition is unchanged.
* [QuadData](../formal/Frankl/QuadData.lean) checks the 124 rows and the 219 lists of neighbors by kernel reduction. [QuadWitness](../formal/Frankl/QuadWitness.lean) derives distinctness, support, size, linearity and non-FC from these checks. The proof `strict_obstruction` works at all uniformities. [NewSmall](../formal/Frankl/NewSmall.lean) combines the four-uniform results and checks three further upper bounds.

Run from the root with Python 3.10 or later.

```sh
python3 -IBS fc/check_quads.py | diff -u fc/check_quads.txt -
python3 -IBS fc/integer_lifts.py | diff -u fc/integer_lifts.txt -
```

The [first checker](check_quads.py) recomputes the coefficients, verifies both short-choice comparisons in all 64 cases, and checks sizes, point pairs and all strict inequalities from the three lists. It compares the numerical entries in the four-uniform text files with the Lean input. For five and six the data checks use Python integers only. The [second checker](integer_lifts.py) verifies the previous lower example used for eight. The searches used to find the data and the selection of near-optimal rational test weights are outside these proofs.

## Computing the threshold

[English proof](computable.md) · [中文证明](computable-zh.md) · [Lean estimates](../formal/Frankl/MeanInterval.lean) · [Program](weight_program.py) · [Output](weight_program.txt)

The 97 additional audited statements in `Frankl.FiniteThreshold` cover both inequalities for the value defined by a supremum over finite tables. In this namespace `r` is one less than the uniformity. The theorem `approximation` takes a positive common denominator satisfying the required divisibilities and positive integers $a,t$ with $a\le 2^t$ (the Lean hypotheses also allow $a=1,t=0$). The theorem `arbitrary_accuracy` gives existence of an integer cutoff for every positive real tolerance.

* [IntegralSlack](../formal/Frankl/IntegralSlack.lean) proves the determinant bound and [ReachRows](../formal/Frankl/ReachRows.lean) applies it to small closed sets. [RoundPaths](../formal/Frankl/RoundPaths.lean) propagates slack and rounds by taking floors.
* [FewMarks](../formal/Frankl/FewMarks.lean) finds a hitting set, [DropRows](../formal/Frankl/DropRows.lean) turns it into deletions, [HeightBands](../formal/Frankl/HeightBands.lean) bounds the number of rows cut by a shift and [CutSlabs](../formal/Frankl/CutSlabs.lean) rescales the potential. [BoundedSpend](../formal/Frankl/BoundedSpend.lean) combines the estimates.
* [StrictFailure](../formal/Frankl/StrictFailure.lean) derives non-FC from strict inequalities. [PaymentTable](../formal/Frankl/PaymentTable.lean) pads the rows, [TableLift](../formal/Frankl/TableLift.lean) constructs a linear system, [TableBudget](../formal/Frankl/TableBudget.lean) verifies its charges and [TableMean](../formal/Frankl/TableMean.lean) proves the bound by taking arbitrarily many copies. [ReadTable](../formal/Frankl/ReadTable.lean) goes back from a compressed potential to a table. [MeanInterval](../formal/Frankl/MeanInterval.lean) proves both estimates starting from the set of averages of non-FC linear systems.

The LP equivalence, size estimate and four exact ranges for triples are written arguments. With Python 3.10 or later, run the following from the root. The second command emits a small LP in text format.

```sh
python3 -IBS fc/weight_program.py | diff -u fc/weight_program.txt -
python3 -IBS fc/weight_program.py --lp 3 27 > /tmp/triples.lp
```

For $B=2,6,26,27$ the checker enumerates the valid rows and bounds the total score on all point paths by integer dynamic programming. It also substitutes the proposed path solution into every generated equality before normalization. For $B=27$ this includes 710 row types and 1,305 equations. Section 7 proves the unbounded part $B\ge27$ analytically. Numerical optimization is unnecessary for these claims. No assertion of practical performance at the general worst-case cutoff is made.

## Independent weights

[English proof](shares.md) · [中文证明](shares-zh.md) · [Real labels](../formal/Frankl/ScalarPrice.lean) · [Finite price LP](../formal/Frankl/FinitePrices.lean) · [Program](share_program.py) · [Results](share_program.txt)

The 112 additional audited statements in `Frankl.FiniteThreshold` cover the independent-weight reduction, the error estimate and both minimum statements. The formal parameter `r` is $k-1$.

* [BoxExtension](../formal/Frankl/BoxExtension.lean), [LocalRows](../formal/Frankl/LocalRows.lean), [LocalMean](../formal/Frankl/LocalMean.lean) and [IndependentMean](../formal/Frankl/IndependentMean.lean) prove equality of suprema. The proof of `local_exact` uses the previous integer approximation in the direction from systems to independent tables.
* [MinimumShare](../formal/Frankl/MinimumShare.lean), [KeepPositions](../formal/Frankl/KeepPositions.lean) and [ReducedRows](../formal/Frankl/ReducedRows.lean) bound the number of assignments after one reduction. [RoundShare](../formal/Frankl/RoundShare.lean) and [GridValue](../formal/Frankl/GridValue.lean) prove the explicit grid comparison and convergence for all sufficiently large denominators.
* [UniformLoss](../formal/Frankl/UniformLoss.lean) and [IntegralAlternative](../formal/Frankl/IntegralAlternative.lean) prove the integral alternative. [PriceLists](../formal/Frankl/PriceLists.lean), [ListComparison](../formal/Frankl/ListComparison.lean) and [ListPrices](../formal/Frankl/ListPrices.lean) turn this into simultaneous prices on arbitrary labels.
* [AssignList](../formal/Frankl/AssignList.lean), [LabelRow](../formal/Frankl/LabelRow.lean) and [AssembleRows](../formal/Frankl/AssembleRows.lean) match labels and construct tables. [PackedPrice](../formal/Frankl/PackedPrice.lean) and [SlicePrice](../formal/Frankl/SlicePrice.lean) give the two directions. [PriceClosure](../formal/Frankl/PriceClosure.lean) constructs a superadditive majorant. [ScalarPrice](../formal/Frankl/ScalarPrice.lean) proves `scalar_minimum` for real upper labels in $[0,1)$ and all active lengths.
* [GridFeed](../formal/Frankl/GridFeed.lean) and [GridCap](../formal/Frankl/GridCap.lean) specialize the pricing theorem to a fixed grid. [FinitePrices](../formal/Frankl/FinitePrices.lean) proves `finite_program`, the minimum over a finite list of integer linear constraints. Validity of a row code is defined by existence of a witnessing row. The file proves finiteness abstractly. The algorithm to decide membership, omit redundant constraints and generate LP text is justified separately in Sections 4 and 7.

The optional right-continuity assertion, testing only full-length rows, the path formula for triples and the two-part test for four positions are written proofs. Use Python 3.10 or later from the root.

```sh
python3 -IBS fc/share_program.py | diff -u fc/share_program.txt -
python3 -IBS fc/share_program.py --check-four
python3 -IBS fc/share_program.py --lp 3 61 > /tmp/share61.lp
```

The first command compares the triple feasibility formula with elimination up to denominator 18. It verifies the path and integral score certificates for $1\le M\le122$, including every minimal admissible last label and all possible point totals. The output records the starts of constant ranges and the paths there. The second command compares the two four-position tests on all 20,349 sorted label lists for $2\le M\le18$. The last command emits a sample LP. Numerical solutions play no role in these proofs.

## Relative margins

[English proof](relative.md) · [中文证明](relative-zh.md) · [Lean statement](../formal/Frankl/UniformGrid.lean) · [Finite checks](check_radius.py) · [Output](check_radius.txt)

The analysis of relative margins adds 37 audited statements in `Frankl.FiniteThreshold`.

* [DirectedSites](../formal/Frankl/DirectedSites.lean), [DirectedCover](../formal/Frankl/DirectedCover.lean) and [DistanceLayers](../formal/Frankl/DistanceLayers.lean) count predecessors along shortest paths, choose a set of marks by a finite maximization and prove the two radii. The cycle proof of optimality is written separately.
* [IntegralSlack](../formal/Frankl/IntegralSlack.lean) separates the relative determinant estimate from its absolute corollary. [RelativeWaste](../formal/Frankl/RelativeWaste.lean), [RelativeDelete](../formal/Frankl/RelativeDelete.lean) and [RelativeGain](../formal/Frankl/RelativeGain.lean) prove the estimate on small closed sets, the deletion count and propagation along original arcs. [NormalizingRows](../formal/Frankl/NormalizingRows.lean) rescales the minimum weight to one for applying the existing matrix lemmas. No upper bound on the rescaled maximum occurs in the conclusion.
* [ActiveOffers](../formal/Frankl/ActiveOffers.lean) and [RelativeSystems](../formal/Frankl/RelativeSystems.lean) start from non-FC linear systems. [MarginTable](../formal/Frankl/MarginTable.lean) and [MarginGrid](../formal/Frankl/MarginGrid.lean) treat the second reduction and rounding. [UniformGrid](../formal/Frankl/UniformGrid.lean) proves `finite_interval` for every positive integer $a$, every $r=k-1\ge2$ and any common denominator $Q$. It includes the finite minimum, with the same definition of valid codes and scope as [above](#independent-weights). The encoding size estimate is a written consequence of the enumeration.

```bash
python3 -IBS fc/check_radius.py | diff -u fc/check_radius.txt -
```

The separate Python check has no Lean dependencies. It explores all greedy ties up to four vertices, identifying states with the same set of marks. The target tests range over all sets satisfying the premise. Self-loops do not change the balls. At radii at least the number of vertices all balls are already small and stable. The script also tests 50 odd cycles, and uses integer arithmetic to check the two cost factors and the rounding comparison on 15 sample grids. It does not solve the displayed large LPs.

## Two finite programs

[English proof](bracket.md) · [中文证明](bracket-zh.md) · [Lean program](../formal/Frankl/FloorMinimum.lean) · [Check](check_intervals.py) · [Certificates](price_certificates.json) · [Results](check_intervals.txt)

Four files add 14 audited statements. The namespace is `Frankl.FiniteThreshold`.

* [FloorCodes](../formal/Frankl/FloorCodes.lean) uses finite count vectors obtained by rounding the real upper labels of local rows down. [FloorPrice](../formal/Frankl/FloorPrice.lean) extends a feasible price to a superadditive step function and proves `FloorLP.upper`.
* [FloorFeasible](../formal/Frankl/FloorFeasible.lean) shows that a minimum weight forces a positive label if $M\ge D$. [FloorMinimum](../formal/Frankl/FloorMinimum.lean) proves `upper_program`, the existence of a minimum and its upper bound on the original non-FC supremum. The earlier `finite_program` identifies the lower minimum.

The connected enlargement, bound on the gap between the two programs, relaxation of point budgets, enumeration of permitted lists, triple classification and quadruple certificates are separate written or computational arguments. In particular `finite_interval` in [the preceding section](#relative-margins) estimates the distance from the lower program to the supremum. It uses its own hypothesis and does not prove (2) of [the two-program note](bracket.md).

```bash
python3 -IBS fc/check_intervals.py | diff -u fc/check_intervals.txt -
python3 -IBS fc/share_program.py --upper 4 49 | sha256sum
```

The second command gives `ec8807c2975c60e0369a460d2fdcf0d9aa42e232ea1ced6925c7bc511349c31d` on LF output. The finite checker tests every $3\le M<60$ for the upper triple program. It checks all constraints at the two quadruple grid sizes after the last-label reduction. For each minimum it also checks the reverse inequality by summing constraints with nonnegative integer multipliers. Candidate prices and multipliers were found with HiGHS, followed by rational reconstruction. The checks need only Python's standard library. There are 64,638 additional comparisons between the closed tests for the last label and direct elimination on triples or quadruples, at denominators 2 through 19 and in both rounding directions. The generator now uses these closed tests and reserves general elimination for longer rows.

## Internal density

[Proof](density.md) · [中文](density-zh.md) · [Lean bound](../formal/Frankl/UnionDensity.lean) · [Lean lower examples](../formal/Frankl/SevenObstruction.lean)

Both the sufficient density $17/60$ and the non-FC systems with $27\cdot2^k+1$ rows on $7+k$ columns have Lean proofs. The 116 statements in `Frankl.DenseFC` and `Frankl.FinerFC` also include the simpler $7/24$ bound and the two-column count test. The finite counts below use a separate exhaustive calculation. From the repository root run

```sh
set -eo pipefail
python3 -IBS fc/check_density.py | diff -u fc/check_density.txt -
python3 -IBS fc/check_density.py --all-cuts
```

[Code](check_density.py) · [Output](check_density.txt). Python 3.10 or later suffices. No solver packages are required. The second run uses a weaker pruning rule and tests 4,931 representatives in dimension six instead of 3,498. The lists of maximizing families agree. Each displayed row is a bit mask with bit zero for label 1.

**What is exhausted.** The maximum numbers of rows on 3, 4, 5, 6 marked columns among systems failing FC are respectively 2, 4, 7, 14. Here extensions may use arbitrary fresh labels. Closing a system under unions and inserting the empty row preserve failure of FC. For the latter, insert the empty row also in a witnessing extension, where all marked frequencies stay below half. Thus every maximizer is union-closed and contains the empty row. No singleton or pair may occur. On two columns only the empty row remains.

Suppose a system on $n$ columns fails FC. Equal weights fail the [face test](README.md), so for some column $i$ a rising cut has fewer incoming edges than vertices. By the edge profile its size exceeds $2M/3$ where $M=2^{n-1}$. Complementing the upper rows at $i$ places them in the complement of the cut, a downset of size below $M/3$. Consequently the upper rows after removing $i$ lie in an upset of size at most $\lfloor M/3\rfloor$. Any such upset extends to one of exactly that size by adding maximal missing points. The program generates all such upsets by complementing downsets grown in increasing integer order. All immediate predecessors of each added vertex have smaller masks. Every qualifying downset is generated.

**Recursion.** The lower face is non-FC since FC on any subground would suffice for the whole ground. In dimensions 3 through 6 the retained lower limits on the total size are 1, 1, 4, 14. In dimension six a target of size 14 needs at least $14-10=4$ lower rows. In smaller dimensions the lower face always contains the empty row. This proves inductively that the previous list suffices. After a permutation we can use its chosen representative on the lower face. Every subset of every upper cap with enough rows is tried. The two union tests enforce closure of the upper rows and closure under union with a lower row. The other one-point deletions cannot exceed the maximum already proved. By default a deletion large enough for the previous list must also occur there up to permutation. The `--all-cuts` run omits this last test.

Sorting columns by degree and taking the least mask tuple over all permutations within ties identifies exactly the isomorphism classes. For every remaining candidate [solve.py](solve.py) produces a certificate checked separately with [verify.py](verify.py). For FC the checker validates integer flows. For failure it reconstructs upper families and verifies the signed balances and strict deficits. Neither program is called by the Lean density proof. The enumeration stops at six columns.

## Piecewise prices

[Proof](prices.md) · [中文证明](prices-zh.md) · [Equality cases](equality.md) · [取等分类](equality-zh.md) · [Identities](identities.md)

The 88 statements in `Frankl.SharpFC` and 48 in `Frankl.EqualFaces` include the derivative inequality, every region comparison, the full density implication, the equality classification and its counting and product consequences. The entire chain uses Lean inequalities, with no imported numerical assertion. See [formal checks](../formal/README.md). The search used floating-point linear programming to suggest region splits, lines and products. The result of that search need not be trusted.

A separate rational checker needs only Python 3.10 or later. From the repository root run

```sh
set -eo pipefail
python3 -IBS fc/check_prices.py | diff -u fc/check_prices.txt -
```

[Code](check_prices.py) · [Output](check_prices.txt). The three binary trees cover the domain by complementary non-strict inequalities. At each leaf the program intersects pairs of bounding lines and retains only feasible intersections. The polygon is bounded, so these vertices give the exact ranges. For each affine lower bound it checks the endpoints and all interior breakpoints of the piecewise linear lower approximation described in the [table](identities.md). Each displayed identity has total degree at most two. The values at $(0,0),(1,0),(2,0),(0,1),(0,2),(1,1)$ determine it uniquely by restriction to the axes and then determination of the mixed coefficient. These checks use exact fractions even at points outside the region. The sign argument uses the bounds inside each region.

The checker tests the 18 large-direction identities, including the 28 supporting lines used there. It does not verify the face transfer, the other ranges or the equality classification. Those steps are included in the Lean proofs.

## Section bounds

[Proof](sections.md) · [中文证明](sections-zh.md) · [Identities](section-identities.md) · [Program](check_sections.py) · [Output](check_sections.txt)

The 112 statements in `Frankl.DeepFC` include the three restrictions within a section, the profile lines, the small-direction estimate, the 44 large-direction comparisons, the single-face transfer, the density threshold and the equality cases. See [formal checks](../formal/README.md). The program below uses only the Python 3.10 standard library. It checks that the three restrictions are used within their proved ranges. Their proofs are in [SectionGap](../formal/Frankl/SectionGap.lean).

```sh
set -eo pipefail
python3 -IBS fc/check_sections.py | diff -u fc/check_sections.txt -
```

As in the [earlier subdivision](#piecewise-prices), the program computes exact polygon ranges and checks the quadratic identities at six determining points. It checks 45 affine profile bounds with the eight-step lower approximation at endpoints and at all interior breakpoints on the grid of denominator 1536. The 44 identities use 55 positive coefficients and 202 nonnegative products. The only zero constant occurs in C16 whose first two terms already bound a positive multiple of $(1/2-d)^2$. The program checks this algebra separately from Lean. It does not read or verify the Lean sources.

## Prescribed internal rows

[Proof](atoms.md) · [中文证明](atoms-zh.md) · [Program](check_atoms.py) · [Output](check_atoms.txt)

The 89 statements in `Frankl.AtomFC` prove the quantitative bound on minimal rows, the deletion condition, the residual test, the converse construction with its size bound and the consequences for density. The equivalences allowing unrestricted new columns use an infinite type for labels. The finite construction fits in any prescribed ambient set with at least $n^2+3$ additional columns.

```sh
set -eo pipefail
python3 -IBS fc/check_atoms.py | diff -u fc/check_atoms.txt -
```

The separate exhaustive check lists all 5,100 union-closed families on one through four labelled columns, including empty families and unused columns. In each case it computes the two conditions. The residual FC decisions have either a weight certificate over all stable tests or a directly verified extension. Independently, for the original family the program finds a nonnegative weight with positive internal score and nonnegative scores on every stable test in 4,996 cases. Such a weight proves strict majority because the internal family is prescribed exactly and all other fibres have nonnegative scores. In the remaining 104 cases it constructs and checks an actual extension with the required counts. All decisions agree. Binary weights and a short construction search suffice in this small range. Neither restriction is assumed in the general theorem. The extra five-column example illustrates correction of unequal internal pair counts.

## Exact marked biases

[Proof](bias.md) · [中文证明](bias-zh.md) · [Constructor](bias.py) · [Independent count checker](check_bias.py) · [Small cases](bias_cases.txt) · [Nested chains](signed_seven.txt)

The 62 statements in `Frankl.SignedFC` include both the group argument and the effective construction, its integer bounds and the final quadratic column count. The theorem assumes a prescribed union-closed internal family. Its first characterization permits arbitrarily many new labels. The size proof works with a prescribed finite supply of labels satisfying the displayed inequalities. The two specific 17-column examples and the optimization of the copy counts are checked separately in Python.

From the repository root with Python 3.10 or later and the standard library, run

```sh
set -eo pipefail
python3 -IBS fc/bias_cases.py | diff -u fc/bias_cases.txt -
python3 -IBS fc/signed_seven.py | diff -u fc/signed_seven.txt -
for x in pulaj six
do
  f=fc/examples/$x
  python3 -IBS fc/bias.py "$f.json" "$f.blocks.json" | diff -u "$f.bias.json" -
  python3 -IBS fc/check_bias.py "$f.json" "$f.blocks.json" "$f.bias.json" --expand
done
```

The [small tests](bias_cases.py) use all 40 non-FC labelled union-closed families on one through four marks. They check the summed biases for every vector of common parity in $[-3,3]^n$, for a total of 11,212 targets. Two extensions per family are reconstructed as literal sets and tested for closure. The tests reject a mixed-parity target whenever $n>1$. For the two seven-column inputs the script also checks direct and rounded counts and rejects mutated target, size, count, label and column data. The count checker reuses the existing negative certificate verification and independently evaluates the resulting layer counts. Its `--expand` mode constructs all rows and checks closure by generation. The generic examples above expand to 187,337 and 211,565 rows.

The [specialized examples](signed_seven.py) use short lists of additional rows found by integer programming. The checker takes only the two original inputs, verified test families, counts and additional rows. It explicitly tests every pair within each modified test, verifies nesting, reconstructs each extension, checks its union closure by generation and compares the actual internal rows and all 17 column counts. No search or optimization software is needed for verification. These are existence bounds, with no minimality assumption.

## Ties and multipliers

[Exact ties](neutral.md) · [中文](neutral-zh.md) · [Multipliers](multipliers.md) · [中文](multipliers-zh.md) · [Calculator](multipliers.py) · [Count checks](check_multipliers.txt) · [Examples](multiplier_examples.txt)

The general classification includes the eligibility test, the reversible increments, the parity condition, the necessary and sufficient multiplier conditions, the exact minimum and the last gap. These are proved in Lean using 102 selected statements in `Frankl.NeutralFC` and 125 in `Frankl.UniversalFC`. This concerns exact internal rows and allows any finite number of unmarked columns. The marked set is finite. The ambient type is infinite for the constructions. The original conjecture remains open. Neither result bounds the frequencies of the new columns.

The code is separate from Lean. Run with Python 3.10 or later and the standard library.

```sh
set -eo pipefail
python3 -IBS fc/check_multipliers.py | diff -u fc/check_multipliers.txt -
python3 -IBS fc/multiplier_examples.py | diff -u fc/multiplier_examples.txt -
python3 -IBS fc/multipliers.py 0 4 0 26
```

The first script checks all 65,536 families on two specified pairs, including all 98 nested choices of the 17 families closed under block toggles and unions. It enumerates possible count differences for products through 14 pairs. Independent additive enumeration checks the parity recursion for ranks 0 through 10 on the indicated intervals. The last interval ends at 237,220. The second script constructs six finite families, tests every union of two rows, checks exact internal rows and counts every column. Add `--json-out path.json` to export the full families with column 1 in the low bit. The third command computes the generators and one decomposition. Its parameters assume eligibility and do not check that assumption.

## Ninefold bound

[Proof](ninefold.md) · [中文](ninefold-zh.md) · [Script](check_ninefold.py) · [Expected results](check_ninefold.txt)

The 187 selected statements in `Frankl.SharpRay` include the sharp lower bounds on rows and added columns and a simultaneous construction (`sharp_both`). The lower bounds `System.bound` and `System.fresh` do not need additional labels available in advance. The construction uses an embedding of six distinct labels, four for two marked pairs and two fresh, away from all further blocks. For equality the Lean statements prove that exactly one auxiliary pair splits, that removing unsplit factors leaves 36 rows, and that the three projections have the form `TwoTraces` with two incomparable tags (`System.equality`). The interpretation of these equations as the four rows of the table, substitution of general incomparable tags for singleton tags, the added-column frequencies, and Section 6 on arbitrary positive biases with one new column are given in prose.

```sh
set -eo pipefail
python3 -IBS fc/check_ninefold.py | diff -u fc/check_ninefold.txt -
```

The script uses the Python 3.10 standard library or later. It separately enumerates all 65,535 nonempty four-column families, finds 124 satisfying the toggle and closure conditions, and checks the possible top layers. Among 236 lists within the row budget it finds only the two reflected equality patterns. It expands and tests 20 examples with up to 576 rows, checking every pairwise union. Pass `--json-out path.json` to export the examples. For Section 6 it enumerates all product projections allowed by toggling the auxiliary pairs, for one through five pairs with no singleton blocks. The five-pair case has 2,221,252 choices. This finite calculation uses the projection factorization from the proof and does not establish the general formula.

## Three-column counts

[Proof](census.md) · [中文](census-zh.md) · [Table](triple-identities.md) · [Rational checker](check_triples.py) · [Expected output](check_triples.txt)

The 140 selected statements in `Frankl.TripleFC` include the passage from the double count to the pairwise bound, the finite split into 55 regions, the weighted face test, completeness at density $39/148$, the strict-majority interval and the classification at or above this density in the absence of a strict majority. The Lean proof uses neither the Python checker nor a numerical optimizer as an oracle.

```sh
set -eo pipefail
python3 -IBS fc/check_triples.py | diff -u fc/check_triples.txt -
```

The second calculation uses standard-library exact fractions. It reconstructs the ranges of all cells, checks the 48 lines against the depth-eight lower profile at all its breakpoints and at interval endpoints, and verifies monotonicity in the substituted variables. Six evaluations determine each bivariate polynomial of total degree at most two. The 55 identities use 79 positive coefficients and 232 nonnegative products. The four zero residuals all include a term that would be strictly negative in the corresponding failure case. This script checks the tabulated arithmetic only. It does not establish optimality or independently verify the combinatorial reductions.

## Quarter threshold

[English proof](quarter.md) · [中文证明](quarter-zh.md) · [Certificate](quarter.json) · [Rational checker](check_quarter.py) · [Expected output](check_quarter.txt)

The 359 selected statements in `Frankl.QuarterFC` include the cut comparisons, both directions of every case split, the counting arguments on the two faces, the final sufficient conditions, the sharp small examples and the strict-majority consequences. The endpoint bound from seven marks is formal. The [separate finite check](#internal-density) on five and six marks is outside this proof.

```sh
set -eo pipefail
python3 -IBS fc/check_quarter.py | diff -u fc/check_quarter.txt -
```

This independent Python 3.10+ calculation uses exact rational numbers and compares coefficients of monomials. It derives the polygon bounds, verifies 58 affine lines on their intervals and checks 142 polynomial identities with 3,646 positive coefficients. The checker handles the scalar comparison only. The Lean development also proves the reductions to that comparison. None of the numerical discovery code is required. These statements concern FC and the marked majority interval. They do not settle the general union-closed sets conjecture.

## Inclusive endpoint

[English proof](endpoint.md) · [中文证明](endpoint-zh.md) · [Lean](../formal/Frankl/SharpQuarter.lean) · [Residual shapes](../formal/Frankl/QuarterProduct.lean) · [Checker](check_endpoint.py) · [Expected output](check_endpoint.txt)

The 203 selected statements in `Frankl.EndpointFC` prove the five- and six-mark endpoint calculations from the single-face criterion and edge inequalities. They give the inclusive quarter conclusion for five or more marks and the necessary product classification when no marked column has a strict majority. The [separate enumeration](#internal-density) at 15 rows on six marks is outside this analytic proof.

```sh
set -eo pipefail
python3 -IBS fc/check_endpoint.py | diff -u fc/check_endpoint.txt -
```

The independent Python 3.10+ script enumerates increasing cuts through low and high sections. It checks the edge counts and 13,184 five-mark and 63,001 six-mark relaxed inequalities by integer arithmetic. It also checks the 82-row example of the two-triple trace by all pairwise unions and direct column counts. No data from this script enter the Lean proof.

## Two overlapping triples

[Finite correction](overlap.md) · [Blok's question](overlap-size.md) · [Exterior minimum](overlap-exterior.md) · [中文](overlap-size-zh.md) · [Checker](check_overlap.py) · [Expected output](check_overlap.txt)

The formal part has 377 selected statements. The 189 in `Frankl.TwoTriples` derive the local signs, [frequency bound](../formal/Frankl/OverlapFrequency.lean), row and label minima, and two directions of the equality classification for the $82+55k$ bound. The 55 in `Frankl.Exterior` [encode and recover](../formal/Frankl/ExteriorEquivalent.lean) arbitrary finite union-closed families in the outer degree problem. The 133 in `Frankl.NearOverlap` prove the [gap below the label minimum](../formal/Frankl/NearGap.lean) and the exact [joint ground and row budgets](../formal/Frankl/NearFrontier.lean). The ground budgets in `Feasible` count exterior points only. The Lean existence statements use an infinite supply of labels and bound the number actually used. Each construction uses finitely many points. The lower bounds work in arbitrary ambient types.

```sh
set -eo pipefail
python3 -IBS fc/check_overlap.py | diff -u fc/check_overlap.txt -
python3 -IBS fc/check_overlap.py --rows 10
```

The Python 3.10+ check examines every subfamily of the four-dimensional cube. It checks the sign and remainder inequalities on all 2,217 stable sections, including the empty family. For each of the 4,943 union-closed inputs with at least two rows it tests the reverse construction and projection. One lift per input size from 2 to 16 is expanded into rows and checked by all pairs. The three optimal examples for Blok's conditions, his original eleven-point construction and the ten-point example with additional triples are expanded separately. The script also checks equality for $0\le k\le11$ with the prescribed internal rows and the corresponding deletions of the empty row for positive $k$. The printed examples use labels starting at one. Replace `10` by `11` or `12` for either of the other sizes.

The script supplies no input to Lean. Its checks of Blok's own labels and the variant with additional triples are separate from the formal existence proofs. Neither the correspondence with the literature nor any statement of historical status is part of the kernel checks.

## Seven-column maximum

[Proof](seven-density.md) · [中文](seven-density-zh.md) · [Checker](check_seven_density.cpp) · [Weights](seven_density.weights) · [Output](check_seven_density.txt) · [Trace examples](check_seven_traces.txt)

The upper enumeration and the list of seven possible traces at density $7/32$ with ties are outside Lean. The [single-face alternative](../formal/Frankl/FaceAlternative.lean), [quarter sparsity](../formal/Frankl/SharpQuarter.lean), [lower obstruction](../formal/Frankl/SevenObstruction.lean) and [criterion for ties](../formal/Frankl/PatternCriterion.lean) have formal proofs. The upper enumeration uses the six-column cap of 15 from the quarter theorem, then checks the sharper cap 14 itself. The equality list with ties also uses the [smaller enumerations](check_density.py) on three to six marks.

```sh
set -eo pipefail
python3 -IBS fc/check_density.py | diff -u fc/check_density.txt -
g++ -std=c++20 -O3 -Wall -Wextra -Werror fc/check_seven_density.cpp -o /tmp/seven
/tmp/seven fc/seven_density.weights | diff -u fc/check_seven_density.txt -
python3 -IBS fc/check_seven_traces.py | diff -u fc/check_seven_traces.txt -
```

Use a compiler with 128-bit unsigned integers and Python 3.10 or later. The C++ program regenerates the candidates and checks every one of the 19,980 supplied vectors. Only the vectors and family masks are read from the file. The [trace script](check_seven_traces.py) reconstructs actual extensions by disjoint label groups, checks closure within each type of fibre, and verifies marked counts and the seven distinct isomorphism classes. Cross-type closure uses the intersections of omitted labels as proved in the note. The construction does not search for a smallest extension.

## Density over a pair

[Proof](pair-face.md) · [中文](pair-face-zh.md) · [Script](check_pair_face.py) · [Expected output](check_pair_face.txt)

The 70 selected statements in `Frankl.PairFC` prove the [7/8 result](../formal/Frankl/PairThreshold.lean) without a grid. The 73 in `Frankl.PairGrid` give the [55/64 criterion](../formal/Frankl/PairFiftyFive.lean), including unions of prescribed rows, the empty-row improvement, the strict majority for internal rows of minimum nonzero size at least three, and a bound on every smaller marked face in a failure. The [integer table](../formal/Frankl/PairNodes.lean) is encoded in six-digit fields starting at the right. Its values include the added quadratic. All discrete comparisons reduce within the kernel. [Interpolation](../formal/Frankl/PairRounding.lean) treats arbitrary real arguments. The proof reads no numerical input.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_face.py | diff -u fc/check_pair_face.txt -
```

The independent Python 3.10+ script checks the table, the example where the fixed marks are both below half, all allowed tests through four other marks and both energy estimates for every increasing family through dimension six. For the [small sharp counts](pair-face.md) the positive direction follows by rounding the Lean threshold. The failures use the [smaller computations](check_density.txt), the [seven-column example and its products](../formal/Frankl/SevenObstruction.lean), and the binary encodings in the note. The list of least counts and the 1,776-row example are outside the pair modules.

## The 217/256 bound

[Proof](pair-density.md) · [中文](pair-density-zh.md) · [Script](check_pair_density.py) · [Expected output](check_pair_density.txt)

The 65 selected statements in `Frankl.PairLimit` include the [extra grid estimate](../formal/Frankl/PairMiddleArc.lean), [reflection and edge estimates](../formal/Frankl/PairLastArc.lean), [single-face tests](../formal/Frankl/PairTransfer.lean) and [theorem](../formal/Frankl/PairDensity.lean). The theorem treats arbitrary finite grounds and positive weights. The failure counts on nine and ten marks use the [earlier enlargement](../formal/Frankl/SevenObstruction.lean). The rounded list is given in the note.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_density.py | diff -u fc/check_pair_density.txt -
```

The separate Python 3.10+ calculation checks the polynomial bounds on all new intervals in exact arithmetic. It constructs weights and verified integer flows for every allowed input face on two to six marks and for selected faces on seven through ten marks, including all three schedules. The latter samples are deterministic. Counts include repeated samples where the interval choices coincide. This calculation uses the existing cut and flow routines. The Lean proof does not call the scripts.

## The 433/512 bound

[Proof](pair-433.md) · [中文](pair-433-zh.md) · [Script](check_pair_433.py) · [Output](check_pair_433.txt)

The 97 selected statements in `Frankl.PairClosure` include [the sharper moment estimate](../formal/Frankl/PairReflection.lean), [control of the other directions](../formal/Frankl/PairCrossCount.lean), [the final interval](../formal/Frankl/PairPrincipalEnd.lean) and [the general theorem](../formal/Frankl/Pair433.lean).

```sh
set -eo pipefail
python3 -IBS fc/check_pair_433.py | diff -u fc/check_pair_433.txt -
```

The separate rational calculation checks 23 profile bounds at 2,998 endpoints and changes of slope, counting repeated points on different intervals. It minimizes the 41 auxiliary and seven principal quadratics and checks the cubic and bivariate identities by polynomial interpolation. Lean derives the profile estimates directly from doubling and reflection.

## The fixed-pair limits

[Proof](pair-limit.md) · [中文](pair-limit-zh.md) · [Script](check_pair_limit.py) · [Output](check_pair_limit.txt)

The 82 selected statements in `Frankl.PairCore` and 59 in `Frankl.PairLimits` include [the two tests](../formal/Frankl/PairDualEquivalence.lean), [the obstruction](../formal/Frankl/PairNeeded.lean), [the exact counts from five to twelve](../formal/Frankl/PairExactTwelve.lean), [strict endpoints](../formal/Frankl/PairGridStrict.lean) and [convergence of the normalized maxima](../formal/Frankl/PairLargest.lean). Failure uses arbitrary finite extensions on an infinite supply of labels. The Lean extremal statements use natural number labels. The [128-step count](../formal/Frankl/PairLimitDigits.lean) is evaluated by the kernel.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_limit.py | diff -u fc/check_pair_limit.txt -
```

The Python 3.10+ check exhausts the earlier binary counts through dimension 19 and checks both recurrence endpoints against direct bit imbalances through dimension 160. All interval comparisons are rational. The printed decimal endpoints are rounded for display. For five through twelve marks it checks union closure by pairs and supplies integer certificates of failure using the existing multiplier and verification routines. On the sufficient side it checks flows on all 149 allowed inputs through six marks and 26 deterministic selections through twelve, with examples of all five weight choices. Only the small range is exhaustive. No script is needed by the Lean proofs.

## The exact fixed-pair threshold

[Proof](pair-optimum.md) · [中文](pair-optimum-zh.md) · [Script](check_pair_optimum.py) · [Output](check_pair_optimum.txt)

There are 139 selected statements in `Frankl.PairOpt` on maximal weights and minimal violations, 96 in `Frankl.PairThree` on the three fixed coordinates and 34 in `Frankl.PairSharp` on the sharp threshold. The proof uses the locally proved edge and second moment estimates. [Lean proves the count for every number of marks](../formal/Frankl/PairSharpCount.lean). Both the [sufficient condition](../formal/Frankl/PairSharpDensity.lean) and [the full range of failures](../formal/Frankl/PairSharpRange.lean) are included.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_optimum.py | diff -u fc/check_pair_optimum.txt -
```

The Python 3.10+ program checks 10,410 rational intervals, counting pieces from different inequalities separately, with a lower bound obtained from nine doubling steps. It also enumerates every pure input with at least the extremal number of rows on two through seven marks, including inputs without union closure. It solves the auxiliary inequalities by exact policy iteration and checks the principal tests. At seven marks, with no nonzero principal test, the constant auxiliary floor suffices. The finite test reduction only needs to be sufficient where the missing upper fractions do not exceed a third. Through six marks all verdicts are also checked with `solve.py` and `verify.py`. At seven marks this extra check applies to all 30 failures, with no claim of separately verifying flows on all other inputs. Every observed failure is matched to the explicit list. Separately the program compares the integer floor formula with finer brackets through 162 marks and checks explicit binary failure certificates through 13 marks.

## Projections at the maximum

[Classification](pair-models.md) · [Finite cases](pair-finite.md) · [中文](pair-models-zh.md) · [Script](check_pair_models.py) · [Output](check_pair_models.txt)

The selected statements cover `Frankl.PairMorphology` (37), `Frankl.PairUnique` (13), `Frankl.PairEnumeration` (16), `Frankl.PairFinite` (26), `Frankl.PairFour` (27), `Frankl.PairCounting` (20) and `Frankl.PairAll` (24). The kernel evaluates the finite split tests directly. [Realizability](../formal/Frankl/PairAll.lean) uses an infinite supply of labels and finite extensions. The classification concerns the projected rows. A particular larger prescription can have the same projection and still be complete.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_models.py | diff -u fc/check_pair_models.txt -
```

The script checks 1,305 more interval pieces using the rational routines above, examines 2,829 triples with at most two fixed directions, and computes all nine split bounds in the upper section. It constructs 25,425 labelled projections as bit masks across seven through eleven marks and checks sizes and distinctness. Exhaustiveness in this range is proved in Lean. The script does not enumerate all possible prescriptions above seven marks. Neither Python program is called by Lean.

## Twelve through seventeen marks

[Proof](pair-second.md) · [中文](pair-second-zh.md) · [Script](check_pair_second.py) · [Output](check_pair_second.txt)

The 45 selected statements in `Frankl.PairSecond` and 17 in `Frankl.PairSecondList` use [an even and odd recursion](../formal/Frankl/PairSplitLoss.lean) and 32 initial split checks. They give an [explicit list](../formal/Frankl/PairSecondModel.lean) and prove that [the labels count the projections exactly](../formal/Frankl/PairSecondCount.lean). The six numerical totals are evaluated by the Lean kernel.

```sh
set -eo pipefail
python3 -IBS fc/check_pair_second.py | diff -u fc/check_pair_second.txt -
```

The script checks every directional split at each of the six dimensions directly. It uses the stabilizers of the coordinate parts to rederive the counts and compares every table entry with both language versions. It builds every projected family on twelve and thirteen marks and verifies distinctness using bit masks. Across the full range it reconstructs one potential and a multiplier certificate for each of the 15 permutation classes, using inclusion-exclusion to compute the imbalances and `verify.py` to check the resulting negative certificates by direct reconstruction. The subdivision by permutation type is given by the written argument and checked in Python. Lean proves the total count without quotienting by permutations.

## Density at 31/128

[Proof](thirty-one.md) · [中文](thirty-one-zh.md) · [Lean conclusions](../formal/Frankl/ThirtyOneDensity.lean) · [Gap](../formal/Frankl/ThirtyOneGap.lean) · [Data](thirty-one.json) · [Checker](check_thirty_one.py) · [Output](check_thirty_one.txt)

The 445 audited statements in `Frankl.NearQuarter` cover the reduction to a fixed-size sample, the geometry, both faces, the cap, the scalar inequalities and all branches through the final theorems. The sharp quarter proof supplies the smaller-dimensional cases. The argument uses neither the seven-column enumeration nor entropy inequalities.

```sh
set -eo pipefail
python3 -IBS fc/check_thirty_one.py | diff -u fc/check_thirty_one.txt -
```

The separate script needs Python 3.10 or later with assertions enabled. It uses rational arithmetic and no third-party packages. It checks the 62 supporting lines on the intervals where they are used and all 294 polynomial identities, including their signs. It assumes the analytic inequalities supplied to the certificate. The Lean proof establishes those inequalities from the definitions and derives the final conclusion without importing the JSON. The AI research draft has not had independent human peer review.
