# Arbitrarily large minimal complete systems at the minimum maximum degree

[Preprint · Hexagon 2612.10850v1](https://hexagonmath.org/2612.10850v1)

**AI research draft without independent human peer review.** [中文](critical-zh.md) · [Local inequalities](sparse.md) · [Computational checks](verification.md#minimal-systems)

Let $P$ consist of distinct $k$-sets, its edges. An FC system forces some point of its support to occur in at least half the rows of every finite union-closed extension. The extension may have new points. A system is linear if any two distinct edges meet in at most one point. It is minimal FC if it is FC and every proper subcollection fails to be FC on its own support.

**Theorem.** Fix $k\ge4$, put $r=k-1$, $D=2^r-1$, $d=\lceil D/r\rceil$. There are arbitrarily large connected linear $k$-partite minimal FC systems of $k$-sets with maximum degree $d$. Every proper subcollection fails even the restricted inequalities of Morris. The degree bound is best possible also among systems with arbitrary intersections.

For comparison, [Long's classification for triples](https://hexagonmath.org/pdf/2612.06648v2) gives a finite list of minimal FC triple systems. A [separate argument](sparse.md) gives large regular systems in which every sufficiently small fixed fraction of the edges is non-FC. We give a deterministic construction here. It uses two adjacent degrees. The incidence graph can have arbitrarily large girth.

## 1. Classification at equality

On the support $V=\bigcup P$ put $A_{ii}=0$ and let $A_{ij}$ count edges through the two distinct points $i,j$. Throughout this section assume $P$ is nonempty, connected and $k$-uniform with $k\ge2$. Do not assume linearity. Suppose $w$ is positive with
$$
 (Aw)_i=\sum_{X\ni i}\sum_{j\in X\setminus\{i\}} w_j=D w_i\qquad(i\in V). \tag{1}
$$
This is the case of spectral radius $D$, by Perron–Frobenius. We only use the displayed identity. For a nonempty set define its price by
$$
 p_w(T)=\frac{\sum_{j\in T} w_j}{2^{|T|}-1}.
$$

**Proposition.** Under (1), $P$ is FC exactly when it is linear and for each $X\in P,i\in X$, the petal $X\setminus\{i\}$ minimizes $p_w$ over its nonempty subsets. Every proper subcollection fails even the restricted inequalities. Any nonzero nonnegative vector passing those inequalities on $P$ is proportional to $w$.

**Equality propagates.** For a subcollection $P'$ write $A'$ for its matrix, using zero rows and columns for unused points. Extend any candidate weights $q$ by zero there. Passing the restricted tests implies $Dq\le A'q$ by the [necessary inequality](sparse.md#1-a-bound-on-the-contributions-of-overlapping-sets). If $q\ge0$ is nonzero, pick $i$ maximizing $q_i/w_i=c>0$. Then
$$
 Dq_i\le(A'q)_i\le c(A'w)_i\le c(Aw)_i=Dq_i .
$$
Equality forces every incident edge to survive and every neighbor to have the same maximum ratio. Connectedness propagates both conclusions to all points. Thus $P'=P$ and $q=cw$. The empty subcollection has no nonzero weights. [Formal argument](../formal/Frankl/MaxRatio.lean)

**Overlaps force strict loss.** If two edges share $i,j$, the bound on the $j$-bias at $i$ in [Section 1 of the sparse argument](sparse.md#1-a-bound-on-the-contributions-of-overlapping-sets) is strict. In the last step involving $j$, the previous upper bound is positive because at least one earlier condition involves $j$. If the previous bias $u$ is zero, it falls short of this bound. If $u>0$, then $(u+\rho)/(1+\rho u)<u+\rho$. In either case the final bias is strictly below the sum of the individual bounds. Since $q_j=cw_j>0$, this makes $Dq_i<(Aq)_i$, contradicting (1). [Strict inequality in Lean](../formal/Frankl/RepeatedMark.lean)

**The petal condition.** For an FC system the feasible common vector must therefore be proportional to $w$. By the [linear criterion of Long](https://hexagonmath.org/pdf/2612.01186v1), also derived from the face criterion here, at each $i$ the sum of the minimum prices must be at least $w_i$. The sum at the full petals is exactly $w_i$ by (1). Thus each full petal must minimize individually. Conversely this condition and linearity give FC by the same criterion. [Formal equivalence](../formal/Frankl/TightCriterion.lean)

**A convenient sufficient condition.** If $w_i\le2w_j$ for every $i,j$, adjoining a point never increases the price of a nonempty set. Indeed for a $t$-set its weight grows by a factor at most $1+2/t$. The denominator triples at $t=1$ and more than doubles for $t\ge2$. Thus (1) and linearity suffice in this range. The same proof for a fixed such vector works with the inequality $Aw\ge Dw$ for sufficiency, and this inequality is necessary as well. [Fixed weights](../formal/Frankl/FullPrice.lean) · [Minimality](../formal/Frankl/CriticalSystem.lean)

We shall use $w_i$ equal to the degree, with possible values $a=d-1$ and $d$. Here $a\ge2$ since $r\ge3$ in the constructions. The maximum-degree lower bound follows from (1) of the [sparse argument](sparse.md) at a point of maximum weight.

## 2. A direct family of quadruples

Choose any $t\ge1$. On $4t$ points take a cycle and the matching of opposite points, giving a connected cubic graph with $6t$ edges. Enumerate these edges as $e_0,\dots,e_{6t-1}$. Give each edge two private labels $u_j,v_j$ and use the following quadruples, with subscripts modulo $6t$.
$$
 e_j\cup\{u_j,v_j\}\quad(0\le j<6t),\qquad
 \{u_{2i},u_{2i+1},v_{2i+2},v_{2i+3}\}\quad(0\le i<3t).
$$
There are $16t$ points and $9t$ quadruples. The last $3t$ sets partition the added points, separating each $u_j$ from $v_j$. Hence the collection is linear and connected. Old points have degree three, new points degree two. The first type of edge has weight sum 10, the second 8. At an old point the sum in (1) is $3(10-3)=21$, and at a new point it is $(10-2)+(8-2)=14$. Thus every one of the $9t$ quadruples is essential.

## 3. Two degree classes at every rank

Write $D=ar+h$ and $b=r-h$. One has $1\le h\le r-1$. In fact $r$ cannot divide $2^r-1$. For even $r$ this follows by parity. For odd $r$ let $p$ be its least prime divisor. If $2^r=1\bmod p$, the order of 2 modulo $p$ divides both $r$ and $p-1$. They are coprime, so the order is one, which is impossible. [Degree arithmetic](../formal/Frankl/DegreeRemainder.lean)

Call the points of degree $a$ low and those of degree $d=a+1$ high. We give a construction for a parameter $\delta\in\{0,1\}$. The minimal FC theorem uses **$\delta=0$**. The second value will give systems just below the equality in (1).

We require a low point to have $x=ah-\delta$ high neighbors and a high point to have $dh$ high neighbors. Neighbors are counted through all incident edges. At $\delta=0$ these requirements give (1) with the degree vector, since every neighbor contributes $a$ plus one if high. At $\delta=1$ the low rows are short by one. [Minimality from the counts](../formal/Frankl/TwoDegrees.lean)

An edge of type $j$ has $j$ high points and $k-j$ low points. Use only types $0,h,h+1,k$. Put
$$
 c=\left\lfloor\frac{a+\delta}{h+1}\right\rfloor,\qquad
 z=a+\delta-(h+1)c,\qquad
 u=hc-\delta .
$$
Use the indicated numbers of incident positions at each point. A high point has an integer parameter $e$ that can vary.

| Point | Type 0 | Type $h$ | Type $h+1$ | Type $k$ |
| --- | ---: | ---: | ---: | ---: |
| Low | $c$ | $z$ | $u$ | 0 |
| High | 0 | $be$ | $d-(b+1)e$ | $e$ |

The low row has sum $a$ and $hz+(h+1)u=x$. The high row has sum $d$ and $(h-1)be+h(d-(b+1)e)+re=dh$. Take the numbers $L,H$ of low and high points in the ratio
$$
 \frac{H}{L}=\frac{x}{d b}.
$$
We need the average high parameter to be
$$
 \bar e=\frac{zdh}{(b+1)x}.
$$
Then the numbers of edges of types $h$ and $h+1$ computed from either side agree, since
$$
 \frac{Lz}{b+1}=\frac{Hb\bar e}{h},\qquad
 \frac{Lu}{b}=\frac{H(d-(b+1)\bar e)}{h+1}.
$$
The second equality uses $hz+(h+1)u=x$. The numbers of pure edges are $Lc/k$ and $H\bar e/k$. [Row and incidence identities](../formal/Frankl/SlotTotals.lean)

**Feasibility.** We need $u\ge0$, $x>0$ and $\bar e\le\lfloor d/(b+1)\rfloor$. Here are the small cases, listing the two pairs $(c,\bar e)$.

| $r$ | $a$ | $h$ | $\delta=0$ | $\delta=1$ |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 2 | 1 | $(1,0)$ | $(1,1)$ |
| 4 | 3 | 3 | $(0,2)$ | $(1,0)$ |
| 5 | 6 | 1 | $(3,0)$ | $(3,7/25)$ |
| 6 | 10 | 3 | $(2,11/20)$ | $(2,99/116)$ |

For $r\ge7$, induction gives $2^r-1\ge2r^2$, so $a\ge2r$. Then $c\ge1$ and $x\ge2h^2$. Since $z\le h$ and $(b+1)\lfloor d/(b+1)\rfloor\ge d/2$,
$$
 zdh\le h^2d\le (b+1)x\left\lfloor\frac{d}{b+1}\right\rfloor .
$$
This proves feasibility. [All ranks in Lean](../formal/Frankl/SlotBound.lean)

Use the floor and ceiling of $\bar e$ in the proportions giving that average. Scale $L,H$ by a common multiple to clear all denominators of the proportions and edge counts.

For each type, pair the point slots with the correct number of low and high slots at the edge nodes by arbitrary bijections. This constructs a finite bipartite incidence multigraph. Parallel incidences are allowed at this stage. Each point has the right slot counts, and each edge node has the prescribed type.

## 4. Realizing the slots by linear partite systems

**Making the system partite.** Give the $k$ incidences at each edge node distinct labels in $\mathbb Z/k\mathbb Z$. Replace each node by $k$ copies indexed by this group. An incidence labelled $j$ connects edge copy $t$ to point copy $t+j$ for every $t$. These point indices give $k$ parts. Every edge copy meets each part exactly once. Each point copy inherits all its slots and the types at the edge copies are unchanged. In particular there are no multiple incidences. Keep any connected component of the resulting bipartite graph. Its minimum degree is at least two, so there is an edge outside a spanning tree.

**Removing four-cycles.** In this simple connected incidence graph orient incidences from point to edge. Choose any integer $N>r(d-1)$. We will assign residues $s$ modulo $N$ to the incidences. Each node gets $N$ copies indexed by $\mathbb Z/N\mathbb Z$. An incidence assigned $s$ joins point copy $i$ to edge copy $i+s$ for every $i$.

Assign zero to a spanning tree and one to one incidence outside it. Tree paths connect every layer and the value one connects consecutive layers. In this first graph any cycle has nonzero signed sum of residues since there is only one cycle. Assign residues to the other incidences in turn. For a new incidence, each already assigned three-step path between its endpoints forbids one residue, the one making the signed sum zero around that four-cycle. From the edge endpoint, there are at most $r$ first steps, at most $d-1$ second steps, and at most one closing step by simplicity. Therefore there is always a choice. No four-cycle has signed sum zero at the end.

A lifted four-cycle would project to a closed walk with no immediate reversal, including at the join. Each incidence lifts uniquely at any given copy of either endpoint. In the simple bipartite graph such a walk of length four is a four-cycle. Its signed sum must be zero, a contradiction. Thus the new edges are genuine $k$-sets meeting pairwise in at most one point. All slot types and parts are preserved. At $\delta=0$ this proves (1) and hence minimality for arbitrarily large $N$. The same construction realizes the stated counts at $\delta=1$.

**Larger girth.** One can repeat the construction to increase the girth of the incidence graph by at least one per step. If its current girth is $g$, forbid zero signed sum around each cycle of length $g$ by the same greedy procedure, choosing the number of layers larger than the total number of such cycles and at least two. A projected closed walk of length at most $g$ without immediate reversal must be a simple cycle of length $g$. Otherwise the portion between a closest pair of repeated nodes gives a shorter cycle. The new graph thus has larger girth. Connectivity, partiteness and the weighted equations are preserved at every step.
