# Rank tails of union-closed families at a stop

**AI research draft without independent human peer review.** [中文](boolean-zh.md) · [Application to projections](orders.md) · [Small checks](rank-check.txt) · [Reproduction](verification.md#rank-tails-and-fifteen-edges)

Let $S$ have $s\ge1$ elements. Let $K\subseteq 2^S$ contain the empty set and be closed under unions. Assume that for each $i\in S$,
$$
 U_i=\{Y\subseteq S:\exists X\in K,\ i\in X\subseteq Y\},\qquad
 |U_i|\ge 2^{s-1}/3 . \tag{1}
$$
In the [minimum-shadow order](fourteen.md), this is the condition for stopping before selecting another column. It implies $S\in K$.

Let $R\subseteq2^S$ be nonempty, union-closed and stable under adjoining members of $K$ by union. Thus $S\in R$. Define
$$
 c(R)=\sum_{X\in R}(2|X|-s),\qquad
 I_R(X)=\bigcap_{\substack{Y\in R\\Y\subseteq X}}Y \qquad (X\in R).
$$

**Theorem.** Under (1),
$$
 c(R)\ \ge\ \sum_{X\in R}|I_R(X)|\ \ge\
 \sum_{X\in\min_{\subseteq}R}|X|. \tag{2}
$$
For each $0\le j\le s$, put $R_j=\{X\in R:|X|\ge j\}$. Then
$$
 \frac{c(R_j)}{|R_j|}\ \ge\
 \frac{j\binom sj}{\sum_{k=j}^s\binom sk} . \tag{3}
$$
The right side is the mean of $2|X|-s$ over the corresponding Boolean tail. Equality holds simultaneously at all ranks for $K=R=2^S$. In the application $K$ consists of the rows entirely inside $S$ and $R$ consists of the traces inside $S$ at one fixed exterior.

## 1. Keeping the exits

We use the [generator transfer and entry inequalities (A2)–(A4)](../audit/density-zh.md#3-从生成元到截断转移引理-4), derived there from the boundary argument of [Long, version 2](https://hexagonmath.org/2612.08301v2). Only the unweighted instance at truncation parameter zero is needed.

Take complements in $S$ of the rows of $R$. Their downset consists of the $y\subseteq S$ disjoint from at least one row of $R$. The largest such row is $X(y)$, since the rows avoiding $y$ are closed under union. Its complement $x(y)$ is the closure of $y$. Give $y$ weight $v(y)=1/J_{X(y)}$, where $J_X$ counts the generators of $S\setminus X$. In particular $S\setminus X$ generates itself. Set $v=0$ off the downset. Each class has total weight one.

Let $\partial_i v$ be the sum of the absolute differences across edges in direction $i$, divided by $2^s$. For $y$ in the downset write $O(y)=x(y)\setminus y$. Write $B_{ij}$ for $2^{-s}$ times the sum of $v(y)$ on generators with $i\in y$, $j\in O(y)$ and $j\notin x(y\setminus\{i\})$. In (A3) edges leaving the downset were discarded. Keeping them gives
$$
 \partial_i v\ge 2\sum_j B_{ij}+
 2^{-s}\!\!\sum_{\substack{y\ \mathrm{in\ the\ downset}\\
                    y\cup\{i\}\ \mathrm{outside}}}v(y).
$$
Indeed the upper endpoint of such an edge has weight zero and never contributes to $B_{ij}$. Every internal edge group is unchanged.

For (A4), on the $j$-absent face use the increasing event that **no** row of $K\cup R$ containing $j$ avoids $y$. Complementation maps the $j$-absent face to the $j$-present face, so (1) gives relative measure at most $2/3$ for this event. On the downset it is exactly $j\in O(y)$. If a row of $K$ witnesses its failure, unite that row with any row of $R$ avoiding $y$. This gives the required witness in $R$. Thus (A4) with constant one gives
$$
 \sum_i B_{ij}\ge 2^{-s}\sum_{y:\,j\in O(y)}v(y).
$$
The constant follows from the cube boundary bound $\phi(z)\ge z$ through $2/3$, as in the [entry estimate](../audit/density-zh.md#2-进入递增事件的代价引理-3).

Since $v$ is decreasing, the bias identity summed over all coordinates reads
$$
 2^{-s}c(R)=\sum_i\partial_i v-2^{1-s}\sum_y v(y)|O(y)|.
$$
Consequently the exit terms alone give a lower bound. A generator of $S\setminus X$ exits in direction $i$ precisely when every row avoiding $y$ contains $i$. Those rows are exactly the rows of $R$ contained in $X$. So **every generator in the class has the same set of exits**, namely $I_R(X)$. Summing the unit masses proves (2).

If $\varnothing\notin R$ and $s\ge2$, then $c(R)\ge2$. Two different minimal rows suffice, as does a minimal row of size at least two. If the unique minimal row is a singleton, it is contained in every row. Thus every $I_R(X)$ contains its point and there are at least two rows, including $S$.

## 2. Comparing entire rank tails

Each $R_j$ is still union-closed and stable. Its rank-$j$ rows are minimal. Write $n_j=|\{X\in R:|X|=j\}|$, $N_j=|R_j|$, $H_j=c(R_j)$, and
$$
 a_j=\binom sj,\qquad A_j=j a_j,\qquad B_j=\sum_{k=j}^s a_k.
$$
Here $B_j$ is a Boolean count, distinct from the transfer terms in Section 1. By (2),
$$
 H_j\ge j n_j,\qquad H_j=(2j-s)n_j+H_{j+1}.
$$
Also $\sum_{k=j}^s(2k-s)a_k=A_j$ by telescoping. Set $D_j=B_j H_j-A_j N_j$. We have $D_s=0$ and for $j<s$,
$$
 (s-j)D_j=
 \big[(s-j)a_j-(2j-s)B_{j+1}\big](H_j-j n_j)+jD_{j+1}.
$$
This follows by substituting the recurrences and $A_{j+1}=(s-j)a_j$. The bracket is $\sum_{k>j}2(k-j)a_k\ge0$. Descending induction yields $D_j\ge0$, proving (3).

For $s\ge5$, suppose $K$ has no singleton and at most two pairs. Apply (3) to $R=K$ with $j=3$. Then $N_3\ge |K|-3$ and $H_3\le c(K)+s+2(s-4)$. Hence
$$
 3\binom s3(|K|-3)\le
 \left(2^s-1-s-\binom s2\right)(c(K)+3s-8). \tag{4}
$$

## 3. Scope of verification

[RankBoundary](../formal/Frankl/RankBoundary.lean) proves the exit characterization, the witness step and the consequences of an explicit boundary hypothesis, including the lower bound two when the empty row is missing. [UpperRanks](../formal/Frankl/UpperRanks.lean) checks the Boolean recurrences, the induction and (4). The geometric argument is now formalised from the shadow counts. [StopRanks](../formal/Frankl/StopRanks.lean) proves (2) and (3) directly, including the empty-tail convention after clearing denominators. The [labelled matching](matching.md) extends this result to local shadows with an error term.

As a separate check, [rank_check.cpp](rank_check.cpp) enumerates all labelled union-closed $R$ containing the top through five columns. For each $R$ use $K_{\max}=\{Y:\forall X\in R,\ X\cup Y\in R\}$. It is union-closed, contains the empty set and contains every possible $K$, so checking (1) for it covers every admissible $R$. The program checks (2) and (3) on every tail directly. On five columns, 2,033,230 families pass the stop test. Outside that test 13,470 families have negative charge. These finite checks are independent of the proof for general $s$.
