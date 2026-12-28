# Splitting the networks by link components

**AI research draft without independent human peer review.** [Criterion](README.md) · [中文](components-zh.md) · [Solver](components.py) · [Verifier](check_blocks.py) · [Checks](verification.md#sparse-systems)

We give a smaller linear program for the [face criterion](README.md), including for systems that are connected and have many overlapping edges. The parameter is the size of the largest connected component in a **single link**, after deleting redundant conditions.

## 1. A product identity

For a nonempty increasing $E\subseteq2^S$ and nonnegative coordinate weights $q$, write
$$
 \lambda_S(E)=\min_{\substack{\varnothing\ne A\subseteq E\\ A\ {\rm increasing}}}
 \frac{c_q(A)}{|A|}.
$$
Here $c_q(A)$ is the sum of the capacities $q_j$ over upward cube edges entering $A$. Only directions in $S$ are used. For increasing $A$, pairing along each direction gives
$$
 c_q(A)=\sum_{j\in S}q_j b_j(A),\qquad
 b_j(A)=2|\{X\in A:j\in X\}|-|A|.
$$

**Theorem.** On disjoint blocks $S,T$, let $E\subseteq2^S$ and $F\subseteq 2^T$ be nonempty increasing events. Identify $(X,Y)$ with $X\cup Y$. Then
$$
 \lambda_{S\cup T}(E\times F)=\lambda_S(E)+\lambda_T(F).
$$

For the lower bound take any increasing $A\subseteq E\times F$. In each fixed $T$-slice its cost in $S$-directions is at least $\lambda_S(E)$ times the slice size, including for empty slices. Summing gives at least $\lambda_S(E)|A|$. The analogous estimate in $T$-directions proves the lower bound. For equality, the product of two minimizers has size the product of the two sizes. Its cost in each factor is the corresponding minimum cost times the size of the other factor. [Slice proof](../formal/Frankl/SliceCosts.lean) · [Exact minimum and flow splitting](../formal/Frankl/BlockMinimum.lean)

## 2. Size of the linear program

For each mark $i$, form the link consisting of $X\setminus\{i\}$ for $i\in X\in P$. A singleton generator makes the corresponding test vacuous and forces FC. Otherwise discard all link members that properly contain another link member. The event of meeting every link member is unchanged. Split the remaining members into components by chains of intersections. Their supports $C$ are disjoint within this link. Write $E_C$ for the subsets of $C$ meeting all members of that component. Outside their union all points are free.

The full event is the product of the $E_C$ and a free cube. A free cube has minimum zero. If a link has no edges at all, the sum below is empty and forces $q_i=0$. By the product identity the precise requirement is
$$
 q_i\le\sum_C\lambda_C(E_C).
$$
Introduce one nonnegative variable $t_{iC}$ per component. Require $\sum_C t_{iC}\ge q_i$. On the local cube $2^C$ use a separate network of upward arcs with capacities $q_j$, requiring net inflow at least $t_{iC}$ at every vertex in $E_C$. By [the cut theorem](README.md#2-the-networks-and-their-cuts), the network is feasible if and only if $t_{iC}\le\lambda_C(E_C)$. Thus with $\sum_i q_i=1$ this is an exact linear formulation. [Link identities in Lean](../formal/Frankl/LinkSplit.lean)

With $n$ marked points, the number of variables and constraints is
$$
 O\left(n+\sum_i\sum_C |C|2^{|C|}\right).
$$
If $b$ bounds $|C|$ this is $O(n+n^2 2^b)$ since the blocks for fixed $i$ are disjoint. Finding minimal link members and components takes polynomial time in the incidence list. The resulting decision algorithm by rational linear programming is polynomial for bounded $b$, and also for $b=O(\log n)$. A general rank bound alone need not bound $b$.

## 3. Computing one minimum

Fix a block and integer weights. Begin with $A=E_C$. Put $m=|A|$, $s=c_q(A)$. Look for a cut of negative value with capacities $m q_j$ and demand $s$ per vertex in $E_C$. A failed search for such a cut gives a flow certifying the current ratio $s/m$ as optimal. A negative minimum cut gives the next nonempty increasing $A$ by the [largest sink side rule](algorithm.md#a-fixed-set-of-weights). This is a discrete fractional optimization by successive ratios.

The ratio strictly decreases after each failure. So does the size. The first strict cut must be smaller than the full event. Subsequently, if $A$ minimized $c_q(U)-t|U|$ and $A'$ strictly improves on $A$ at $t'<t$, subtract the inequalities to get $(t-t')(|A|-|A'|)>0$. At most $|E_C|$ flow computations are required in the block.

At a violating mark, take the product of all the minimizing events and the free cube. Up to a positive factor its balance row is
$$
 -e_i+\sum_C \frac{b(A_C)}{|A_C|},
$$
where $b(A_C)$ is supported on $C$. Clear denominators by the product of sizes. The resulting row has no negative coordinate except the diagonal, whose magnitude is at most $2^{n-1}$. Hence the [same exact weight search](algorithm.md#discovering-weights) works. Two preliminary candidate vectors, all ones and the positive degrees with zero entries raised to one, can settle some cases directly. The implemented cutting-plane search has no proved polynomial bound on the total number of rounds.

## 4. Checking certificates

From the repository root run

```sh
out=$(mktemp -d)
for name in sunflower pulaj; do
    f=fc/examples/$name
    python3 -IBS fc/components.py "$f.json" > "$out/$name.json"
    python3 -IBS fc/check_blocks.py "$f.json" "$out/$name.json"
    cmp "$f.blocks.json" "$out/$name.json"
done
```

The input format is the [usual list of generators](algorithm.md#files-and-labels). Each proof has `kind`, `weights` and a list `blocks` with one entry per mark. A null entry skips a positive test of weight zero or a singleton condition. An empty list represents a link with no conditions. Each block has an ordered list of original `labels`, and `minima` giving the local masks of the minimal sets in its increasing cut. Mask bit zero represents the **first local label**.

* In an FC proof the integer weights are nonnegative and not all zero. For each block of a tested mark, the verifier calculates $s,m$ from the supplied cut. The `flow` triples give the local starting mask, the one-based local direction, and an integer amount. The verifier checks capacities $mq_j$ and net demands $s$. The sum of the ratios must reach $q_i$.
* In a non-FC proof the weights are a strictly positive potential. Every mark needs cuts whose ratios add to strictly less than its potential. Optimality is unnecessary for this direction. A common feasible weight vector is impossible by taking a maximum ratio to the potential, as in the [six-quadruple example](uniform.md#1-six-quadruples).

The [independent checker](check_blocks.py) uses sets of labels. It discards redundant link members, verifies that each required condition belongs to exactly one block, and checks the conditions on each block without enumerating the global cube. A valid block can combine several components.

## 5. A connected example on 600 points

Take 200 cyclically ordered disjoint triples $T_i$. For each $i$ include the four-sets $T_i\cup\{x\}$ where $x$ is one of the first $a$ points of $T_{i+1}$. The cases $a=2$ and $a=3$ differ by one edge per triple.

| $a$ | Generators | Blocks checked | Largest block | Result |
| ---: | ---: | ---: | ---: | --- |
| 2 | 400 | 1,000 | 4 | non-FC |
| 3 | 600 | 1,200 | 5 | FC |

Both results are checked in [component_cases.py](component_cases.py). The same reasoning works for any cycle of at least three triples. For $a=2$ use the potential $(3,3,2)$ on each triple. At the last point its outgoing link consists of two triples sharing the first two points. Taking the whole event gives rate $24/13<2$. At either of the first two points the analogous rate is $21/13$, and the incoming disjoint triple adds $8/7$. The sum is less than 3.

For $a=3$ take unit weights. Each point has the incoming triple contributing $3/7$ and an outgoing block on five points. In that block the event is the union of the condition of meeting the other two points of its triple with the condition of containing the entire next triple. The first event alone has minimum $2/3$ by the product formula and the two-point cube. The only additional vertex has size three, so has unit-weight score $2\cdot3-5=1$. Intersecting any increasing subevent with the first event and then adding this possible extra vertex proves a minimum of $2/3$ for the full block. Thus $3/7+2/3>1$.
