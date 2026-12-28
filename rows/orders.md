# Fifteen complete edges in every direction on fifteen columns

[From 653 to 701 in one interval on fifteen columns](bridge.md) · [十五列只算一个区间](bridge-zh.md) · [Checks](verification.md#one-interval-on-fifteen-columns)

**AI research draft without independent human peer review.** [中文](orders-zh.md) · [Rank inequality](boolean.md) · [Application to 701](ten.md) · [Reproduction](verification.md#rank-tails-and-fifteen-edges)

**Theorem.** Suppose a finite union-closed family with nonempty union has every degree strictly below half its size. Among all such families minimize the number of rows, then the number of columns, and take a representative containing the empty row. If it has fifteen columns, then for each column at least **fifteen pairs of rows** differ in exactly that column.

The [earlier argument](stopped.md) gives seven pairs. We will only need the cases of seven to nine pairs for the [701-member bound](ten.md). Running both enumerations with argument `9` suffices for this application. The stronger theorem has no upper bound on the number of rows. This does not settle the fifteen-point case.

## 1. A projection and its score

Use the [685-member bound](seventh.md) which avoids the full fifteen-point exclusion. Thus $m=2D+1\ge685$. Fix a column $i$, let $V$ be the other fourteen columns, and write
$$
 Q=\{X\in\mathcal F:i\notin X\},\quad
 P=\{X\in Q:X\cup\{i\}\in\mathcal F\},\quad M=\bigcup Q,\quad e=|P|.
$$
In particular $|Q|\ge(m+1)/2\ge343$. Project away $i$ and remove duplicates to form $G$ on $V$, with $|G|=m-e$. Assume $7\le e\le14$.

For $z\in V$ put $j_z=|\{X\in P:z\in X\}|$, $\alpha_z=D-\deg_{\mathcal F}(z)+j_z$. The [directional facts](directions-zh.md) give $M\in P$, $X\cup A\in P$ for $X\in Q,\ A\in P$,
$$
 b_z=m-e-2\deg_G(z)=1-e+2\alpha_z,
 \qquad
 \alpha_z\ge
 \begin{cases}
 e&j_z=0,\\
 3&j_z=1,\\
 j_z&j_z\ge2 .
 \end{cases}
$$
In fact $j_z=0$ implies $z\notin M$ and the $e$ upper endpoints containing $i$ omit $z$. A point with $j_z=1$ cannot attain the minimum of $\alpha$, which is at least two.

Use the [minimum-shadow order](fourteen.md), appending the remaining columns in any order if it stops at a nonempty set $S$. In this order the signed score in eighths is
$$
 8T=8(m-e)+8\sum_{z\in V} b_z-8b_1-\tfrac52(b_2+b_3). \tag{1}
$$
All coefficients are nonnegative. For a list of lower bounds on the biases, define $v$ by inserting them in (1), setting $m=685$, assigning the largest bound to the first position and the next two largest to the second and third. This minimizes the expression over permutations, hence $8T\ge v$.

Complete sorting gives $8T\le5149$ by the [signed estimate](stopped.md). In a stop let $s=|S|$, $K=\{X\in G:X\subseteq S\}$. For each fixed exterior $Z\subseteq V\setminus S$, let $R_Z=\{X\cap S:X\in G,\ X\setminus S=Z\}$. Use only nonempty fibres, including $R_\varnothing=K$. They are union-closed and stable under union with $K$, which satisfies the stop condition of the [rank theorem](boolean.md). Thus
$$
 c(R)=\sum_{X\in R}(2|X|-s),\qquad
 0\le c(K)\le\sum_Z c(R_Z)=-\sum_{z\in S}b_z. \tag{2}
$$
In particular the sum of the $s$ cheapest lower bounds must be nonpositive. The enumerations below verify that this forces $s\le11$, so at least the first three positions were selected.

The projection has no singleton, and a pair can only come from a triple containing $i$. There are at most two of these by the [local restrictions](../free/proof-zh.md#一局部限制). Since $S\in K$, we cannot have $s=1$. For $s=2,3,4$ this gives $|K|\le2,4,8$ respectively. These bounds only use the counts of possible ranks.

## 2. Prefixes at a stop

Group the other rows of $G$ by the first column in which they occur. In the units of (1) use these upper bounds $P_s$ for the first $14-s$ sections combined.

| $s$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $P_s$ | 5042 | 4983 | 4881 | 4666 | 4316 | 3740 | 2980 | 2273 | 1698 | 2122 |

The [earlier sums](stopped.txt) cover $s\le7$. For $k=14-s\le7$ use the [same section bounds](../envelope/README.md) through position $k$ only. For a later lower witness the first unselected minimum is at least $1/3$. By the [prefix containment argument](../multiple/proof-zh.md#3-下影信息如何传到前面) it supplies any required floor through $1/3$ for directions after $k$. Do not use a projection from an unselected source or any price for an unselected section.

The [forward calculation](prefix.py) uses the last interval for the first unselected bound and zero lower endpoints at later steps, with all unselected source lower bounds zero. It uses just the left endpoint of that last interval. The reverse calculation removes unselected sources and uses the floor $1/3$ when the witness range reaches the stop. Four of the five prefix maxima agree. At $s=11$ the forward partition gives 2122 and the reverse one 1541. The proof uses 2122. See the [record](prefix.txt).

Each row $X\in K$ avoids positions 1 to 3 and contributes $107-16|X|$. With $q=107-8s$ and $N=|K|$ we obtain
$$
 d=v-P_s\ \le\ qN-8c(K). \tag{3}
$$
The numerical test checks $v>5149$ and $v>P_s+q\,2^{s-1}$ for the three short stops. Hence $5\le s\le11$ remains.

## 3. How many fibres fit?

Suppose $C$ upper bounds the right side of (2). Put
$$
 A=3\binom s3,\quad B=2^s-1-s-\binom s2,\quad u=3s-8.
$$
By [the rank-three bound](boolean.md#2-comparing-entire-rank-tails), $A(N-3)\le B(c(K)+u)$. Combine this with (3), noting $qB>8A$ throughout, to obtain the lower bounds
$$
 c_0=\max\left(0,\left\lceil\frac{A(d-3q)-qBu}{qB-8A}\right\rceil\right)
 \le c(K),\qquad
 g=\left\lceil\frac{d+8c_0}{q}\right\rceil\le N .
$$
Once more set $c_0\gets\max(c_0,\lceil A(g-3)/B\rceil-u)$, then update $g$ by the same formula. This last integer step matters for the narrowest cases. If $c_0>C$ the stop is impossible.

Let $t$ count the nonempty fibres. Those omitting the empty trace have charge at least two by (2) of the [rank theorem](boolean.md). Since the internal fibre contains the empty trace and consumes at least $c_0$, at most $b=\lfloor(C-c_0)/2\rfloor$ omit it. Put $w=s-2$ and $h=wg+c_0$. A fibre $R$ containing the empty trace contains all of $K$. Each extra row contributes $2|X|-2\ge0$ to $w|R|+c(R)$. Thus this expression is at least $h$. For the other fibres it is at least $w+2=s$. The calculation checks $h\ge s$ whenever this bound is used. Summing gives
$$
 ht\le w(m-e)+C+(h-s)b. \tag{4}
$$

If at most $L$ rows of $Q$ can have any fixed exterior, then $Q\subseteq G$ gives $(m+1)/2\le Lt$. There are also at most $2^{14-s}$ exteriors. Discard cases with $L2^{14-s}<343$. On the remainder it suffices to check
$$
 2Lw\le h,\qquad L\,[w(685-e)+C+(h-s)b]<343h . \tag{5}
$$
Indeed (4) would give an upper bound on $Lt$ strictly below $(m+1)/2$ at $685$, with slope at most $1/2$ for all larger $m$.

## 4. The intersection order of the bases

Take the $e$ distinct sets
$$
 \mathcal D=\{M\setminus A:A\in P\}.
$$
They form an intersection-closed order with bottom $\varnothing$. Every $X\in Q$ yields $Y=M\setminus X$ such that $a\cap Y\in\mathcal D$ for all $a\in\mathcal D$. Record the nodes contained in $Y$. The resulting set of nodes is called its mask. In the principal ideal $\downarrow a$ the mask restricts to the principal ideal of $a\cap Y$. Let $\mathcal L$ consist of **all** subsets of nodes with this principal restriction in every principal ideal. The bottom is always present and is implicit in the encodings. Additional masks merely weaken our upper bounds.

A coordinate $z$ in $\bigcup\mathcal D$ has a least node $a$ containing it, by intersection closure. It occurs exactly in the nodes above or equal to $a$. Also $z\in Y$ iff $a$ belongs to the mask, since $a\cap Y$ is again a node. Its lower bias bound is
$$
 p(a)=1-e+2\begin{cases}3&j(a)=1,\\ j(a)&j(a)\ge2,\end{cases}
 \qquad j(a)=e-|\{d\in\mathcal D:a\subseteq d\}|.
$$
Any of the $k$ coordinates outside $\bigcup\mathcal D$ has lower bound $e+1$, whether it is in all bases or outside $M$. We allow arbitrary bits on these $k$ coordinates.

Write $J$ for the nonzero nodes with a greatest strict predecessor. Each $a\in J$ requires a representative coordinate whose least node is $a$. Take any point of $a$ outside its greatest strict predecessor. The representatives for different nodes must be distinct. Moreover, a mask is determined by its restriction to $J$. To see this, take a minimal difference $a$ in one mask and absent from another. All nodes strictly below $a$ belong to both, since masks are downsets. The second mask restricts on $\downarrow a$ to a principal ideal with top strictly below $a$. This top is the greatest strict predecessor of $a$.

Let $r=|J|$ and $p_*=\min_{a\ne\varnothing}p(a)$. The fourteen lower bounds for (1) are one $p(a)$ per representative, $k$ copies of $e+1$, and $14-r-k$ copies of $p_*$. In particular
$$
 343\le |Q|\le 2^k|\mathcal L|,\qquad k\le14-r. \tag{6}
$$

Consider a possible stop of size $s$. Let $T\subseteq J$ be the representatives in $S$ and let $a$ of the $k$ unrestricted coordinates be in $S$. Put $d'=s-|T|-a$, with $0\le d'\le14-r-k$. We may use
$$
 \begin{aligned}
 C&=-\sum_{x\in T}p(x)-a(e+1)-d'p_*,\\
 L&=2^a\max_{U\subseteq J\setminus T}
 |\{B\in\mathcal L:B\cap(J\setminus T)=U\}|.
 \end{aligned} \tag{7}
$$
The exterior fixes the mask on $J\setminus T$ and fixes the unrestricted bits outside $S$. In a given mask the other coordinates within $\bigcup\mathcal D$ are already determined. Thus (7) gives both bounds needed for (5).

## 5. Two enumerations

[orders.cpp](orders.cpp) adds maximal nodes by nondecreasing size of their strict lower sets. A new strict lower set $x$ must be an old permitted mask, because its intersection with each old principal ideal is principal. Conversely such a choice supplies all the new meets. If $b$ was a permitted mask, extending it to include the new node is possible exactly when $x\subseteq b$. Omitting the new node requires $b\cap x$ to be an old principal ideal. The list starts with the bottom alone.

For equal sizes order the strict lower sets by increasing numerical mask, allowing ties. Two adjacent nodes with identical strict lower sets, still indistinguishable by all later nodes so far, must first be distinguished by including the earlier one alone. To justify these reductions, among all labellings respecting size take the lexicographically least list of numerical lower masks. Nodes of equal size cannot be comparable. Swapping two out of order would improve the list at the first of the two positions. Swapping two still indistinguishable nodes would improve the first later mask that distinguishes them in the wrong direction. Hence at least one labelling of each order survives.

Let $k_0$ be the least $k$ meeting the first inequality on capacity in (6). For fixed $a,T,s$ it suffices to try $k=\max(k_0,a)$. Decreasing a larger $k$ replaces a cost $e+1$ by $p_*$ **outside** $S$. This preserves (7), decreases or preserves $v$, and makes $d'$ easier to fit. A preliminary test also uses the $s$ cheapest lower bounds and $k_0$ to upper bound $C$ and lower bound $c_0$. All these relaxations favour a possible counterexample.

[ideals.cpp](ideals.cpp) instead identifies each node $x$ with $\downarrow x\cap J$. These subsets distinguish nodes by the mask argument, preserve intersections, and reflect the order. A mask is represented by $b\subseteq J$ such that $b\cap x$ is a node for every represented node $x$. Indeed this holds for every permitted mask. Conversely the nodes contained in $b$ then give a permitted mask with trace $b$, by checking the node of each representative bit. An irreducible node has the mask of its unique greatest predecessor plus its own new bit. A reducible nonzero node uses only old bits and has at least three strict predecessors including bottom, so a cheapest price is attained on $J$.

The second enumeration orders nodes by cardinality in this representation, with reducible nodes first at a tie. A reducible insertion takes a new permitted subset $x$ of old bits. It retains old readouts $b$ for which $b\cap x$ is either $x$ or an old node. An irreducible insertion takes an old node $x$ and appends a fresh bit to $x$. All old readouts survive, and those containing $x$ also admit the new bit. The order by cardinality ensures that no newly added node is strictly below an old node. Hence a valid final order always has the indicated parents and transitions. At ties sort reducibles by their masks and irreducibles by the masks of their parents. For equal parents the first differing later mask uses the earlier bit. The same lexicographic argument applies to the list of masks and parent masks respecting the cardinality and type order. The program tries every $k$ allowed by (6), and scans all $N$ through $2^s$ to find lower bounds on charge and size satisfying (3) here and (4) of the [rank theorem](boolean.md).

| $e$ | First enumeration | Second enumeration | Minimum $v$ | Maximum $s$ from (2) | Largest floor at $m=685$ in (5) |
|---:|---:|---:|---:|---:|---:|
| 7 | 253 | 253 | 5672 | 8 | – |
| 8 | 1,351 | 1,344 | 5651 | 9 | – |
| 9 | 8,349 | 8,214 | 5614 | 9 | 115 |
| 10 | 58,510 | 56,661 | 5577 | 10 | 144 |
| 11 | 457,377 | 434,406 | 5524 | 11 | 191 |
| 12 | 3,935,879 | 3,656,187 | 5519 | 11 | 217 |
| 13 | 36,891,845 | 33,445,483 | 5514 | 11 | 280 |
| 14 | 373,402,189 | 329,802,896 | 5493 | 11 | 291 |

Counts are retained labellings before (6), with possible repetitions of an isomorphism type. The last column takes the integer part after dividing the left side of the strict test by $h$. A dash means that earlier inequalities suffice. All surviving allocations satisfy both tests in (5), contradicting (4). This proves the theorem.

**Verification scope.** The [first](orders.txt) and [second](ideals.txt) records agree on extrema, including separate floors for each $s$. [TraceMasks](../formal/Frankl/TraceMasks.lean) verifies the principal restrictions, representatives, mask separation and a counting bound. [FibreBudget](../formal/Frankl/FibreBudget.lean) verifies the use of the rank and section inequalities, the fibre count and the final linear comparison. The [rank proof](boolean.md#3-scope-of-verification) includes a Lean proof of its boundary input. The completeness of the enumerations, the section estimates and the complete chain of inferences remain outside Lean.
