# Testing Frankl-completeness one face at a time

**AI research draft without independent human peer review.** [中文证明](proof-zh.md) · [Lean criterion](../formal/Frankl/FaceNetwork.lean) · [Algorithm](algorithm.md) · [Verification](verification.md)

[A flow criterion and finite witnesses for Frankl-completeness](../docs/frankl-flow-v1.pdf) · [Source](../docs/frankl-flow-v1.tex) · [Rebuild and check the tables](verification.md#flow-preprint)

**[Internal density 31/128](thirty-one.md)** suffices from five marks onward. The argument combines two-coordinate reflection and weighted subset bounds. On nine marks, 124 internal unions suffice. [Strict majority gap](../formal/Frankl/ThirtyOneGap.lean) · [Exact verification](verification.md#density-at-31128)

**[The exact threshold above a fixed pair](pair-optimum.md)**. The largest possible failure count is $\lfloor L2^{n-2}\rfloor$ for every $n\ge2$ with $L=0.8447440417156256\ldots$. The [description of all maximizers](pair-models.md) is unique from seven marks. [Through eleven marks](pair-finite.md) · [Twelve to seventeen](pair-second.md) · [中文](pair-optimum-zh.md) · [Lean](../formal/Frankl/PairAll.lean) · [Checks](verification.md#the-exact-fixed-pair-threshold)

**[Extremal failure above a pair](pair-limit.md)**. The [433/512 criterion](pair-433.md) and an obstruction from the lowest two bits give the exact counts through twelve marks. The construction also gives a lower limit within 0.0009591 of the extremal limit. [中文](pair-limit-zh.md) · [Lean](../formal/Frankl/PairLargest.lean) · [Checks](verification.md#the-fixed-pair-limits) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1)

**[Lowering the sufficient fraction to 217/256](pair-density.md)**. The exact numbers of internal unions over the fixed pair that suffice on nine and ten marks are 109 and 217. [中文](pair-density-zh.md) · [Lean](../formal/Frankl/PairDensity.lean) · [Checks](verification.md#the-217256-bound)

**[Containing a fixed pair](pair-face.md)**. Prescribing at least 55/64 of that face suffices for completeness on the marks. This uses a boundary estimate with a sum of squared directional imbalances. [中文](pair-face-zh.md) · [Lean](../formal/Frankl/PairFiftyFive.lean) · [Checks](verification.md#density-over-a-pair)

**[Seven marked columns](seven-density.md)** have exact non-FC maximum 28 with one extremizer. With ties allowed there are seven possible internal patterns at this size. [中文](seven-density-zh.md) · [C++ upper bound](check_seven_density.cpp) · [Lean lower bound](../formal/Frankl/SevenObstruction.lean) · [Examples](check_seven_traces.py) · [Scope](verification.md#seven-column-maximum) · [Hexagon 2612.12142v1](https://hexagonmath.org/2612.12142v1)

**[Two triples, four marks and the first possible failure at 137 rows](overlap.md)**. The finite correction to $27/55$ has an equality classification. [Ground limits](overlap-size.md) give exact solutions for [Blok's question](https://mathoverflow.net/q/490226). The [outer frequency formula](overlap-exterior.md) is equivalent to a problem on $k+2$ rows. [中文](overlap-size-zh.md) · [Lean](../formal/Frankl/NearFrontier.lean) · [Checks](verification.md#two-overlapping-triples) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1)

**[The endpoint on five and six marks](endpoint.md)** gives the inclusive quarter theorem from five marks onward. The residual classification is exact after removing free marks. [中文](endpoint-zh.md) · [Lean](../formal/Frankl/SharpQuarter.lean) · [Product](../formal/Frankl/QuarterProduct.lean) · [Checks](verification.md#inclusive-endpoint) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1)

**[The quarter threshold](quarter.md)** proves completeness at internal density $>1/4$ on two or more marks and $\ge1/4$ on seven or more marks. If the actual internal density lies in $(1/4,1/2)$, some marked column is a strict majority. [中文](quarter-zh.md) · [Lean](../formal/Frankl/FourthDensity.lean) · [Endpoint](../formal/Frankl/FourthFree.lean) · [Checks](verification.md#quarter-threshold)

**[Internal density 39/148](census.md)** suffices on at least two marked columns. The proof uses one-, two- and three-column counts, and weights that also incorporate the size of each upward closure. [中文](census-zh.md) · [Identities](triple-identities.md) · [Lean](../formal/Frankl/TripleDensity.lean) · [Checks](verification.md#three-column-counts)

**[The sharp ninefold bound and equality cases](ninefold.md)**. Optimize the number of rows and new columns for the least positive bias on one endpoint of a matching. [中文](ninefold-zh.md) · [Lean bounds](../formal/Frankl/FreshMinimum.lean) · [Equality](../formal/Frankl/RayRigidity.lean) · [Checks](verification.md#ninefold-bound)

**[Simultaneous ties](neutral.md) and [universal integer multipliers](multipliers.md)**. Prescribe all internal rows. An extension with no strict majority on the marks exists exactly when an extension ties all of them. The full list of multipliers that work for every admissible integer target follows from a product decomposition and an additive semigroup. [中文](multipliers-zh.md) · [Lean](../formal/Frankl/UniversalCriterion.lean) · [Checks](verification.md#ties-and-multipliers)

**[Prescribing every marked count relative to half](bias.md)**. A union-closed family fails FC if and only if every common-parity integer bias vector is possible with precisely this internal family. For example, every marked column can be absent from exactly one more row than it is present in. [中文](bias-zh.md) · [Lean](../formal/Frankl/ExactBias.lean) · [Checks](verification.md#exact-marked-biases) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1)

**[Prescribed internal rows and strict majority](atoms.md)**. Deletion of short rows and a single residual FC test characterize when all marked columns can stay at or below half. The extension can keep exactly the prescribed internal family. [中文](atoms-zh.md) · [Lean](../formal/Frankl/PatternCriterion.lean) · [Checks](verification.md#prescribed-internal-rows)

**[Internal density 11/40 forces FC](sections.md)**. A restriction on the largest direction inside a section improves the density and strict majority thresholds. [中文](sections-zh.md) · [Identities](section-identities.md) · [Lean](../formal/Frankl/SectionEquality.lean) · [Checks](verification.md#section-bounds)

**[Internal density 5/18 and the equality cases](prices.md)**. A bound from the Boolean derivative lowers the threshold. If no marked column is a strict majority in an extension, its internal cube is full, omits one column or has one pair of columns occurring together. [Classification](equality.md) · [中文证明](prices-zh.md) · [中文分类](equality-zh.md) · [Lean](../formal/Frankl/MarkedGap.lean) · [Checks](verification.md#piecewise-prices)

**[Internal density 17/60 forces FC](density.md)**. An explicit weight vector from column counts suffices on a minimal qualifying cube. The proof uses an extra term in the second moment estimate, obtained by splitting along the largest direction. [中文](density-zh.md) · [Lean](../formal/Frankl/SeventeenSixtieths.lean) · [Examples](../formal/Frankl/SevenObstruction.lean) · [Checks](verification.md#internal-density)

**[Two finite programs bracket the threshold](bracket.md)**. Rounding in opposite directions gives computable upper and lower bounds. The first exact pair for triples occurs at denominator 61. [中文](bracket-zh.md) · [Lean upper bound](../formal/Frankl/FloorMinimum.lean) · [Certificates](verification.md#two-finite-programs)

**[Smaller grids for a given error](relative.md)**. For fixed $k$ the number of variables and constraints is at most $\exp(O_k(1/\varepsilon))$. The proof uses a directed covering lemma with optimal radius. [中文](relative-zh.md) · [Lean interval](../formal/Frankl/UniformGrid.lean) · [Checks](verification.md#relative-margins)

**[One price function determines the threshold](shares.md)**. Weights can be chosen separately on each row. The infinite minimum and the finite grid LP both have Lean proofs. The [Hexagon 2612.10849v1](https://hexagonmath.org/2612.10849v1) preprint covers the scalar formula and computability. The sharper grid estimate and upper program above are separate results. [中文](shares-zh.md) · [Real labels](../formal/Frankl/ScalarPrice.lean) · [Finite LP](../formal/Frankl/FinitePrices.lean) · [Checks](verification.md#independent-weights)

**[Computing the threshold](computable.md)** at every uniformity $k\ge3$ by a finite rational linear program with a prescribed error. For triples the weight cutoffs are exactly 3, 7 and 27. [中文](computable-zh.md) · [Lean estimate](../formal/Frankl/MeanInterval.lean) · [LP generator](weight_program.py) · [Checks](verification.md#computing-the-threshold)

**[Short choices in quadruples](quad.md)** give a sufficient condition $419n\le740m$ and a two-sided interval of width below $0.00002431$. There are also tighter intervals at $k=5,6,8$. [中文](quad-zh.md) · [Lean interval](../formal/Frankl/NewSmall.lean) · [Exact checks](verification.md#small-uniformities)

**[The formal least upper bound](../formal/Frankl/ExactAverage.lean)** uses an [alternative realization](lift.md) by finite groups. It includes arbitrarily large connected minimal FC examples at the threshold and their single-edge deletions. [中文](lift-zh.md) · [Scope](verification.md#sharpness-in-lean)

**[Exact average degree thresholds](central.md)** for $k\ge7$ with $\binom{k}{2}\mid2^{k-1}-1$, including $k=7,19,43$. The proof gives the smallest realizations and a stability estimate. See the [Hexagon 2612.10848v1](https://hexagonmath.org/2612.10848v1) preprint. [中文](central-zh.md) · [Lean upper bound](../formal/Frankl/CentralArithmetic.lean) · [Seven-element sets](seven_uniform.txt) · [Checks](verification.md#exact-averages)

**[The second correction](second.md)** retains the integer information in the edge sums. Its sufficient average is within $O(k^2/32^k)$ of the true threshold. [中文证明](second-zh.md) · [Lean upper bound](../formal/Frankl/SecondBound.lean) · [Exact energy](../formal/Frankl/BalancedEnergy.lean) · [Checks](verification.md#second-correction)

**[The integer correction](integer.md).** A second rounding step determines the leading error in the first average degree bound. The corrected bound is within $O(1/(k8^k))$ of the supremum for non-FC linear systems. [中文证明](integer-zh.md) · [Lean upper bound](../formal/Frankl/OptimalPlan.lean) · [Five finite examples](integer_lifts.txt) · [Checks](verification.md#integer-correction)

**[Average degree in linear systems](threshold.md).** At every uniformity $k\ge4$ the sufficient average improves on $(2^{k-1}-1)/(k-1)$. The gap to the construction is $O(k^2 4^{-k})$. [中文证明](threshold-zh.md) · [Quadratic criterion](../formal/Frankl/RayleighPrice.lean) · [Checks](verification.md#average-degree)

**[Twelve new points for triples](triples.md).** Every non-FC triple system has such a witness regardless of the number of components. [中文证明](triples-zh.md) · [Lean construction](../formal/Frankl/TwelvePoints.lean) · [Classification check](verification.md#triple-extensions)

**[Finite witnesses](witness.md).** Failure of FC can always be realized on at most $n^2+1$ points in total. The [constructor](extension.py) uses common new points to realize multiple copies of each test. [中文证明](witness-zh.md) · [Verification](verification.md#finite-extensions)

**[The two restricted tests at optimal degree](degree.md).** They can fail strictly even on linear systems of the smallest admissible maximum degree and arbitrarily large incidence girth. [中文证明](degree-zh.md) · [Verification](verification.md#degree-counterexamples)

**[Minimal FC systems](critical.md).** For every $k\ge4$ we give arbitrarily large linear $k$-partite examples at the smallest possible maximum degree. Deleting any one edge destroys FC. The [Hexagon 2612.10850v1](https://hexagonmath.org/2612.10850v1) preprint covers both the minimal systems and the strict counterexamples above. [中文证明](critical-zh.md) · [Verification](verification.md#minimal-systems)

**[Sparse systems](sparse.md).** For $k\ge4$ there are large linear regular FC systems with no FC subsystem up to a positive fraction of their size. The [local algorithm](components.md) needs only the components of individual links. [中文证明](sparse-zh.md) · [中文算法](components-zh.md) · [Verification](verification.md#sparse-systems)

**[Uniform generators](uniform.md).** A family of six quadruples on seven points passes the tests of both Morris and Vaughan and fails FC. The construction extends to every uniformity at least four. [中文](uniform-zh.md) · [Lean](../formal/Frankl/UniformFailure.lean) · [Verification](verification.md#uniform-generators)

Which prescribed sets force an element of their own ground to occur in at least half the members of **every** finite union-closed extension? We reduce this question to $n$ networks with common point weights. There is no restriction on intersections among the prescribed sets. For a fixed weight vector, the reduction preserves feasibility of that very vector.

Let $V$ be a nonempty finite set of $n$ marked elements and $P\subseteq2^V$ any system of prescribed rows. Extensions are finite union-closed families $F\supseteq P$ of finite sets, allowed to use arbitrarily many new elements. Call $P$ **Frankl-complete** (FC) on $V$ if every extension has an abundant marked element, meaning one in at least half the rows. Usually $V=\bigcup P$. Failure of FC allows abundant elements outside $V$, so it does not give a counterexample to Frankl's conjecture.

For $q_i\ge0$ write
$$
 b_i(H)=2|\{X\in H:i\in X\}|-|H|,\qquad L_q(H)=\sum_{i\in V}q_i b_i(H).
$$
A test $H\subseteq2^V$ is *stable* if it is union-closed and $X\cup Y\in H$ for all $X\in H,Y\in P$. The test may be empty.

## 1. The criterion

**Theorem 1.** For each fixed nonnegative real vector $q$ the following are equivalent.

1. $L_q(F)\ge0$ for every extension.
2. $L_q(H)\ge0$ for every stable test.
3. $L_q(H)\ge0$ for every union-closed $P\subseteq H\subseteq2^V$ containing **all** subsets of $V\setminus\{i\}$ for **some** $i\in V$.
4. The $n$ flow problems below are feasible at $q$.

**Theorem 2.** The system is FC if and only if the tests in Theorem 1 pass for some $q$ with $\sum_i q_i=1$. Equivalently, there is a linear feasibility problem with $O(n^2 2^n)$ variables and constraints. If the system fails to be FC, there are a probability vector $u$, a number $\epsilon>0$ and just **one** test $H_i$ as in item 3 per marked point, with the full lower face in direction $i$, such that
$$
 L_u(H_i)\le-\epsilon\qquad(i\in V).
$$
Conversely these data imply failure of FC.

The second item is the stable-family test in [Poonen's criterion](https://doi.org/10.1016/0097-3165%2892%2990068-6), with the inclusion in the [author's correction to Theorem 1](https://math.mit.edu/~poonen/papers/errata.pdf#page=2). The third item allows **every** increasing upper face containing the required rows. Testing only the smallest such upper face in each direction was suggested by Morris and refuted in general by [Pulaj, Propositions 11–12 and Corollary 6](https://arxiv.org/pdf/1702.05947v2#page=19). See [the seven-point comparison](algorithm.md#pulajs-example). For linear systems [Long, Theorem 1](https://hexagonmath.org/pdf/2612.01186v1) uses disjoint petals and a polynomial-size test in the incidence list. The size of the present formulation is polynomial in the size of the full cube and exponential in $n$.

## 2. The networks and their cuts

Fix $i\in V$. Put $S=V\setminus\{i\}$ and form the increasing event
$$
 E_i=\{Y\subseteq S:Y\cap X\ne\varnothing\ \text{for every }X\in P\text{ containing }i\}.
$$
On the cube $2^S$ put an upward arc $Y\to Y\cup\{j\}$ of capacity $q_j$ whenever $j\in S\setminus Y$. At each $Y\in E_i$ require net inflow at least $q_i$. Outside $E_i$ impose no balance condition. Each network uses its own flows. Assigning one nonnegative variable per arc gives the stated size.

For $D\subseteq2^S$ let $c_q(D)$ sum the capacities of arcs entering $D$. The flow condition is equivalent to
$$
 c_q(D)\ge q_i|D|\qquad(D\subseteq E_i). \tag{1}
$$
Necessity follows by summing net flows. For sufficiency, among flows in the capacity box minimize the sum of squared positive shortfalls on $E_i$. If $D$ is the nonempty set of deficient vertices, all arcs entering it are saturated and all arcs leaving it carry zero. Otherwise move a sufficiently small $\delta>0$ in the improving direction. A shortfall $a>\delta$ decreases to $a-\delta$, and the cost at the other endpoint increases by at most $\delta^2$. The total strictly decreases. Thus $c_q(D)$ equals total net inflow on $D$, contradicting (1). See [Intake](../formal/Frankl/Intake.lean) and [DeficitEnergy](../formal/Frankl/DeficitEnergy.lean).

It suffices to check (1) on increasing $D$. Indeed minimize $c_q(D)-q_i|D|$ and choose a minimizer of largest size. For any coordinate $k\in S$ write the faces as $(A,B)$ and consider
$$
 (A,A\cup B),\qquad(A\cap B,B).
$$
Both lie in $E_i$, and their sizes sum to twice the original size. Each has the same incoming cost in direction $k$ as the original. The other costs sum to at most twice the originals by submodularity of directed cut capacity on each edge. Both are minimizers, so $A\subseteq B$ by maximality. This holds for every $k$.

For increasing $D\subseteq E_i$ delete precisely $\{V\setminus Y:Y\in D\}$ from $2^V$. The remaining family $H_i(D)$ contains $P$ and the full lower face, and its upper face is increasing. It is union-closed. Conversely any test in item 3 with distinguished point $i$ has this form, since adjoining any row of the full lower face preserves its upper face. Its balances are
$$
 b_i(H_i(D))=-|D|,\qquad
 b_j(H_i(D))=\sum_{Y\in D}(2\mathbf1_{j\in Y}-1)=|\partial_j D| \quad(j\ne i).
$$
The last identity pairs points along direction $j$. Thus $L_q(H_i(D))=c_q(D)-q_i|D|$. This proves $3\iff4$. Also $1\Rightarrow3$. To see $2\Rightarrow1$, group rows of an extension by their parts outside $V$. In each group the traces on $V$ form a stable test and the balances add.

## 3. Why the cuts control every stable test

We prove $4\Rightarrow2$. The proof uses the generator transfer of [Aguilera, Lemma 7](https://hexagonmath.org/pdf/2612.08211v1) and [Long, Lemmas 3–4](https://hexagonmath.org/pdf/2612.08301v2). We give the argument with directional weights, retaining the contribution of edges leaving the domain. For a stable $H$ it gives
$$
 L_q(H)\ \ge\ \sum_{X\in H}\sum_{j\in I_H(X)}q_j,\qquad
 I_H(X)=\bigcap_{\substack{T\in H\\T\subseteq X}}T. \tag{2}
$$

Take complements of $H$ in $V$ to form an intersection-closed family $C$. On its down-closure $K$, let $x(y)$ be the least member of $C$ containing $y$. Write $G_X=\{y:x(y)=X\}$, $J_X=|G_X|$ and $v(y)=1/J_{x(y)}$, with $v=0$ off $K$. Each class has mass one. If $X\subseteq Z$ in $C$, adjoining $Z\setminus X$ injects $G_X$ into $G_Z$. Hence $v$ is decreasing.

For each $i$ form $B_i$ as in the definition of $E_i$ with $P\cup H$ in place of $P$. Then $B_i\subseteq E_i$. For $y\in K$,
$$
 y\in B_i \quad\Longleftrightarrow\quad i\in x(y)\setminus y .
$$
Indeed $V\setminus x(y)$ is the largest row of $H$ disjoint from $y$. A row of $P$ disjoint from $y$ can be united with this largest row, so cannot supply a new element.

On $2^{V\setminus\{i\}}$ apply (1) to the positive level sets of $v\mathbf1_{B_i}$ and integrate in height. This just sums finitely many step lengths. Each arc contributes the positive part of the increment, which is zero except on entry to $B_i$, where it is the value of $v$ at the destination. Write $a_{ji}$ for the sum of those values in direction $j$, with $a_{ii}=0$. Then
$$
 q_i\sum_{y\in B_i}v(y)\le\sum_{j\in V}q_j a_{ji}. \tag{3}
$$

For a direction $j$, define $\Delta_j=\sum_{y\subseteq V}(v(y)-v(y\cup\{j\}))$. We claim
$$
 \Delta_j\ge 2\sum_i a_{ji} + |\{T\in H:j\in I_H(T)\}| . \tag{4}
$$
An edge leaving $K$ from class $G_X$ exits exactly when every subrow of $V\setminus X$ in $H$ contains $j$. To see this, all rows of $H$ disjoint from a generator of $X$ are precisely the subrows in question. Exit edges therefore give the last term. Edges within a class contribute nothing to (3) or (4).

Group all remaining edges by the pair of distinct classes $X\to Z$. Then $j\notin X$ and $Z=x(X\cup\{j\})$. Every generator of $X$ gives one edge of this group, since closure of a point followed by adjoining $j$ and reclosing gives the same result as adjoining $j$ first. Put $u=J_X/J_Z$ and $h=|Z\setminus(X\cup\{j\})|$. The left contribution of the group is $1-u$. Its contribution to twice the entry sum is $2hu$, by the characterization of $B_i$. Adding any subset of the $h$ extra coordinates at the upper endpoint still gives a generator of $Z$. Intersection with $X$ recovers the starting point. Thus $2^h u\le1$.

* If $Z\setminus\{j\}\notin C$, each starting generator can instead be enlarged by the $h$ extra points alone. Its closure contains $Z\setminus\{j\}$ and is contained in $Z$, so it is $Z$. These extra generators do not contain $j$. Thus $(2^h+1)u\le1$ and $2hu\le1-u$.
* If $Z\setminus\{j\}\in C$, sum over all $r$ groups ending at $Z$. Their upper endpoints are disjoint, so $\sum u\le1$. One group comes from $Z\setminus\{j\}$ and has $h=0$. Every other group has $2hu\le1$. Hence $\sum 2hu\le r-1\le\sum(1-u)$.

This proves (4). Pairing the cube in direction $j$ and using the unit masses of the classes gives
$$
 b_j(H)=\Delta_j-2\sum_{y\in B_j} v(y).
$$
Multiply by $q_j$ and sum. Equations (3) and (4) give (2), completing Theorem 1. [Weighted transfer in Lean](../formal/Frankl/FaceTransfer.lean) · [Equivalence for extensions](../formal/Frankl/FaceExtensions.lean)

## 4. A common certificate or one obstruction per point

A common probability vector as in Theorem 2 proves FC by averaging. Suppose there is no such vector. On the probability simplex choose $u$ maximizing
$$
 t=\min_H L_u(H),
$$
where $H$ runs over item 3 of Theorem 1. This is a nonempty finite list, including the full cube. A maximizer exists by continuity, and $t<0$. Fix $i$. Set $\delta=-t/(2\cdot 2^n)>0$. At $(u+\delta e_i)/(1+\delta)$ some test $H$ has score at most $t$, so
$$
 L_u(H)+\delta b_i(H)\le(1+\delta)t<t\le L_u(H).
$$
Thus $b_i(H)<0$, and $L_u(H)\le t/2$ since $b_i(H)\ge-2^n$. All coordinates other than the distinguished one have nonnegative balance by the formula in Section 2. This test has the full lower face at $i$. Choose it for $H_i$ and take $\epsilon=-t/2$.

Conversely, suppose we have these witnesses. Start with $F=\bigcap_i H_i$, a union-closed family containing $P$. While a marked point $i$ is abundant in $F$, choose that test $H_i$. Write $S=V\cup\bigcup F$ and let $a$ be a fresh point. Add to $F$ the rows
$$
 \{a\}\cup X,\qquad X\in (2^S\setminus 2^V)\cup H_i .
$$
The new upper face is union-closed. An old row united with a new one stays in that face, because a part outside $V$ suffices, and the unchanged old rows inside $V$ belong to $H_i$. Both cubes have zero marked balances, so the change of the balance vector is exactly $b(H_i)$.

Each step decreases $L_u(F)$ by at least $\epsilon$. Each marked balance stays at least $-2^n$. Indeed this holds initially, and only the chosen point can lose balance. Its prior balance is nonnegative. Thus $L_u(F)\ge-2^n$, forcing termination with all marked balances negative. This proves Theorem 2. The [formal proof](../formal/Frankl/CompleteTest.lean) uses an infinite ambient label type to allow fresh points and quantifies only over finite families of finite sets.

## 5. Running an example

From the repository root, with Python 3.10 or later and the standard library,

```sh
python3 -IBS fc/solve.py fc/examples/sunflower.json > /tmp/fc-example.json
python3 -IBS fc/verify.py fc/examples/sunflower.json /tmp/fc-example.json
```

The output `FC 12 70` means an integer weight sum of 12 and 70 positive flow entries. See [the algorithm and certificate formats](algorithm.md) for a negative instance and the distinction between the linear formulation and the implemented search. [Verification details](verification.md) cover the theorem, examples and finite tests.
