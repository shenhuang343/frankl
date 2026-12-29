# How fine a grid suffices for the average degree threshold?

**AI research draft without independent human peer review.** [中文](relative-zh.md) · [Finite LP](shares.md#4-a-finite-price-program) · [Lean theorem](../formal/Frankl/UniformGrid.lean) · [Verification](verification.md#relative-margins)

[An additional upper program](bracket.md) bounds the threshold from the other side and gives a separate convergence estimate.

## 1. A uniform error bound

Let $\tau_k$ be the supremum of $km/n$ over nonempty, non-Frankl-complete linear families of $m$ distinct $k$-sets on their union of size $n$. Linear means that any two edges share at most one point. Frankl-completeness (FC) means that every finite union-closed extension has some point of the original union occurring at least half the time. A failure of FC can still have an abundant point outside that union.

Put $D_s=2^s-1$, $D=D_{k-1}$ and $Q=\operatorname{lcm}_{1\le s<k}D_s$. Let $G_k(M)$ denote the minimum of the [finite price LP](shares.md#4-a-finite-price-program) on a grid of denominator $M$. Write
$$
 H_a=\max\{(3QD^2)^a,\ D^{4a+2}\}.
$$

**Theorem 1.** For all integers $k\ge3$, $a\ge1$ and **every** integer $M\ge D(2a+1)H_a$,
$$
 \boxed{\displaystyle 0\le \tau_k-G_k(M)\le \frac{k}{a+1}.} \tag{1}
$$

In particular one may take $a=\max(1,\lceil k/\varepsilon\rceil-1)$. At fixed $k$, the number of variables, the number of constraints and the binary encoding length of the resulting LP are all bounded by $\exp(O_k(1/\varepsilon))$ as $\varepsilon$ tends to zero. Indeed, the LP has $M$ variables, at most $O_k(M^{k-1})$ constraints and small integer coefficients. The [earlier estimate](shares.md#5-effective-convergence-and-the-infinite-dual) had an extra $\log(1/\varepsilon)$ factor in the exponent.

The bound is a worst-case guarantee. For $k=4$ and error $1/10$ it gives a 139-digit denominator. For triples [a direct argument](shares.md#6-all-triple-grids) already gives equality at every $M\ge87$.

We will keep a fixed fraction of each point's own budget in reserve. This avoids any dependence on the ratio of the largest point weight to the smallest one.

## 2. A directed covering lemma with sharp radius

On any directed graph on $n$ vertices let $T_i(s)$ consist of vertices reachable from $i$ in at most $s$ steps, including $i$ itself. Fix $a\ge1$ and a set $Z$ such that
$$
 |T_i(a)|\le a\quad\Longrightarrow\quad T_i(a)\cap Z\ne\varnothing.
$$

**Lemma 2.** One can mark at most $n/(a+1)$ vertices so that every vertex either reaches $Z$ in at most $a$ steps or reaches a mark in at most $2a$ steps. For this budget, $2a$ is best possible in general.

**Proof.** Call a vertex uncovered if it cannot reach a mark in $a$ steps. Starting with no marks, mark any vertex reachable from at least $a+1$ uncovered vertices in $a$ steps or fewer. This covers at least $a+1$ new vertices each time. At termination write $U$ for the uncovered vertices. Each vertex is now reachable in at most $a$ steps from at most $a$ elements of $U$.

Suppose $i$ cannot reach a mark in $2a$ steps. Then $T=T_i(a)\subseteq U$. If any vertex had shortest distance exactly $a$ from $i$, it would have all $a+1$ distinct vertices of a shortest path as predecessors in $U$, counting itself. Hence $T=T_i(a-1)$ and $T$ is closed under outgoing arcs. For every $j\in T$ we have $T_j(a)\subseteq T$. Counting ordered pairs $(j,l)$ with $j\in T$ and $l\in T_j(a)$ gives
$$
 \sum_{j\in T}|T_j(a)|\le a|T|.
$$
Thus one $T_j(a)$ has size at most $a$, so $T$ meets $Z$.

Take the directed cycle of length $2a+1$ and $Z=\varnothing$. Each $T_i(a)$ has size $a+1$. Only one mark is affordable, and its immediate successor needs $2a$ steps to reach it. This proves sharpness for the graph lemma. [Shortest paths](../formal/Frankl/DirectedSites.lean) · [Selection](../formal/Frankl/DirectedCover.lean) · [Both radii](../formal/Frankl/DistanceLayers.lean)

## 3. Keeping only the necessary payments

Start with a non-FC linear system $P$. By the [strict potential criterion](threshold.md#2-a-quadratic-test), which uses [Long's linear criterion](https://hexagonmath.org/pdf/2612.01186v1), there are weights $y_i>0$ with
$$
 \sum_{X\ni i}B_{Xi}<y_i,\qquad
 B_{Xi}=\min_{\varnothing\ne S\subseteq X\setminus\{i\}}
             \frac{\sum_{j\in S}y_j}{D_{|S|}}.
$$
On every edge $X$ choose minimizing sets $S_{Xi}$ and retain precisely the positions in $C_X=\bigcup_{i\in X} S_{Xi}$. There are at least two of them. Each retained position still has its entire offer.

Let $A^X_{ij}=1/D_{|S_{Xi}|}$ when $i\in C_X$ and $j\in S_{Xi}$, and zero otherwise. Set $A=\sum_X A^X$. We have
$$
 Ay<y,\qquad QA\ \text{integral},\qquad
 A_{ij}>0\ \Longrightarrow\ A_{ij}\ge1/D,\quad y_i\le D y_j .
 \tag{2}
$$
Indeed, [the retained-share lemma](shares.md#3-keeping-only-positions-used-by-others) gives $y_i<DB_{Xi}$ for $i\in C_X$. The singleton offer $\{j\}$ gives $B_{Xi}\le y_j$. The comparison therefore holds along every arc of the digraph defined by $A_{ij}>0$. [Lean proof](../formal/Frankl/ActiveOffers.lean)

## 4. Deleting rows and propagating the reserve

Define
$$
 Z=\{j:y_j\le(3Q)^a(y_j-(Ay)_j)\}.
$$
Whenever $|T_i(a)|\le a$, the set $T_i(a)$ is closed, since there is no room for a shortest path of length $a$. The [determinant estimate](computable.md#5-making-the-strict-inequalities-quantitative) applied to the restriction of $I-A$ shows that $T_i(a)$ meets $Z$. In detail, conjugating $I-A$ by the diagonal of $y$ makes the row sums the fractions of unused budget. Its determinant in absolute value is at least $Q^{-|T_i(a)|}$. Replacing one column by the row sums and applying the row norm bound as in the linked estimate gives at least one fraction at least $(3Q)^{-|T_i(a)|}$. [Relative estimate](../formal/Frankl/IntegralSlack.lean) · [Application](../formal/Frankl/RelativeWaste.lean)

Choose marks by Lemma 2. For each mark $j$ delete one row $X$ with $A^X_{jl}>0$ for some $l$, if there is one. The same row may serve several marks. Write $N$ for the sum over surviving rows. For each mark we have
$$
 y_j-(Ny)_j\ge y_j/D^2 .
$$
This is immediate if there is no outgoing arc. Otherwise the deleted payment is at least $y_l/D\ge y_j/D^2$ by (2). [Deletion](../formal/Frankl/RelativeDelete.lean)

Put $g_t=y-N^t y$. These vectors are nonnegative and nondecreasing in $t$. Also
$$
 g_{t+1}\ge A g_t
$$
since $y\ge Ay$ and $AN^t y\ge N^{t+1}y$. Thus an original arc $i\to j$ gives
$$
 \frac{g_{t+1}(i)}{y_i}\ \ge\ \frac1{D^2}\frac{g_t(j)}{y_j}.
$$
This works even if the arc was deleted. At $Z$ the initial fraction $g_1(j)/y_j$ is at least $(3Q)^{-a}$ and at a mark at least $D^{-2}$. The two radii in Lemma 2 give $g_{2a+1}(i)\ge y_i/H_a$ in both cases.

Use the new weights $x=\sum_{t=0}^{2a}N^t y$. Componentwise,
$$
 0<x\le(2a+1)y,\qquad x-Nx=g_{2a+1}\ge x/((2a+1)H_a).
$$
[Propagation](../formal/Frankl/RelativeGain.lean) · [From the system to the reserve](../formal/Frankl/RelativeSystems.lean)

## 5. Rounding and conclusion

In each surviving row keep the retained positions with weights $x_i$. Charge the share $(A^X x)_i/x_i$ at each such position. Each point has at least $1/((2a+1)H_a)$ unused capacity. Apply the retained-share lemma **again**, this time at $x$. The new shares cost no more, and each exceeds $1/D$. Each point now has at most $D-1$ positions. Rounding their shares up to the grid adds at most $(D-1)/M<1/((2a+1)H_a)$ per point.

The resulting table with $m'$ rows and $n$ points therefore qualifies for $G_k(M)$. By the [finite price theorem and independent row construction](shares.md),
$$
 \frac{km}{n}\le \frac{km'}{n}+\frac{k}{a+1}
             \le G_k(M)+\frac{k}{a+1},\qquad G_k(M)\le\tau_k .
$$
Taking the supremum proves (1). [Reading shares](../formal/Frankl/MarginTable.lean) · [Rounding](../formal/Frankl/MarginGrid.lean) · [Finite LP and error](../formal/Frankl/UniformGrid.lean)

The [separate check](check_radius.py) enumerates all loopless directed graphs through four vertices, all relevant radii, all terminal choices of the greedy procedure, and all eligible sets $Z$. It also checks the cycle examples up to 101 vertices and gives [sample denominators](check_radius.txt). The covering lemma and the interval in (1) have general Lean proofs.
