# Seven complete edges in every direction on fifteen columns

**AI research draft without independent human peer review.** [中文证明](stopped-zh.md) · [Application to 685 members](seventh.md) · [Section sums](stopped.txt) · [Intersection check](stopped-graph.txt) · [Reproduction](verification.md#signed-projections-and-seven-edges)

**Theorem.** Minimize the number of rows of a strict counterexample, then the number of columns, and keep the empty row. If there are exactly fifteen columns, every direction has at least seven complete edges. In a direction with exactly seven, the maximum degree after projection exceeds half the projected size by exactly one.

A strict counterexample is a finite union-closed family with nonempty union in which every element occurs in strictly fewer than half the rows. A complete edge consists of two rows differing in the specified element alone. We use the [653-member proof avoiding the fifteen-point theorem](fifteen.md). There is no upper limit on the number of rows here.

## 1. A density inequality allowing ties

Let $\mathcal G$ be union-closed on $V$, containing $\varnothing,V$, with $1\le n=|V|\le14$. Give the rows positive weights at most one, nondecreasing under inclusion. Write $N$ for total weight and $g_x$ for weighted degree. Define the unnormalized biases $b_x=N-2g_x$. If all are nonnegative and at least one is positive then
$$
 2^{14-n}\left[N+\frac{11}{16}\left(\sum_{x\in V} b_x-\max_{x\in V} b_x\right)\right]\le650. \tag{1}
$$

Induct on the dimension. When two columns agree, keep one. The mass and remaining biases are unchanged, including a positive bias. At most $11N/16$ is lost in brackets, at least $N$ remains, and the outside factor doubles. Through dimension six the hypotheses are impossible by the [pairing argument for rows missing one or two points in the complement family](../audit/density-zh.md). Each such reduction removes only zero biases and preserves a strict inequality on projection. In their absence the total bias cannot be positive, by counting the sizes of the complement rows.

Complement and use the [minimum-shadow order](../envelope/README.md). When it runs to completion number columns accordingly. In dimensions ten to fourteen use
$$
 T=N+\tfrac{11}{16}(b_2+b_3)+\sum_{j=4}^n b_j.
$$
Use $N+\sum_{j=2}^n b_j$ in dimensions seven to nine. Both dominate the quantity in brackets in (1). Normalize by the maximum weight if necessary, multiplying back at the end. At each weight level bound the sections by the first missing coordinate, round at that level and integrate. We use the [small dimensions](../small/README.md) and the [rounding for the later dimensions](../envelope/README.md). No local forbidden configuration for strict counterexamples is imposed on a weighted projection.

| $n$ | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Complete order | 1 | 6 | 19 | 325/8 | 647/8 | 633/4 | 320 | 5149/8 |
| After scaling by $2^{14-n}$ | 128 | 384 | 608 | 650 | 647 | 633 | 640 | 5149/8 |

If sorting stops with a nonempty suffix $S$, write $R$ for the prefix. By the [stopping and equality estimates, Sections 4 and 6](../audit/density-zh.md), all biases on $S$ vanish, so $R$ is nonempty. The complement family contains the full set and all generator weights are positive. The vanishing boundary terms across to $R$ imply that every trace $a$ in the complement extends to a row $a\cup S$. Thus in the original orientation every trace $X$ on $R$ is itself a row.

Give each projected row the sum of the weights of its preimages divided by $2^{|S|}$. For traces $X\subseteq Y$, adjoining the row $Y$ to each preimage of $X$ yields distinct preimages of $Y$ of at least the old weights. The new weights are therefore nondecreasing and at most one. The new family is union-closed and contains both endpoints. Mass and each retained bias are divided by $2^{|S|}$, preserving the left side of (1). This proves the induction step.

## 2. Projecting a direction

For a minimum family $\mathcal F$ as in the theorem write $m=2D+1\ge653$. Use the [directional argument](directions-zh.md) for a column $i$. The rows omitting $i$ are $Q$. The bases $P$ are those rows in $Q$ to which one can adjoin $i$. Write $e=|P|$, $M=\bigcup Q\in P$ and $V$ for the fourteen remaining columns. Put
$$
 j_x=|\{X\in P:x\in X\}|,\qquad
 \alpha_x=D-\deg_{\mathcal F}(x)+j_x,\qquad d=\min_{x\in V}\alpha_x .
$$

Let $G$ be the family after erasing $i$ and removing duplicates. Precisely the $e$ lower endpoints can be discarded. Thus $G$ has $m-e$ rows and degrees $D-\alpha_x$. The directional argument gives $e\ge2d+1,\ d\ge2$ and $j_y\ge2$ at each minimizer $y$. For a fixed $X\in P$ one recovers $U\in Q$ from $(U\cap X,U\cup X)$, where the second component is a base. Consequently
$$
 327\le |Q|\le 2^{|X|}\,|\{B\in P:X\subseteq B\}|. \tag{2}
$$
The $k$-th largest base has at most $k$ supersets in $P$. The first seven sizes, as far as they exist, are bounded below by $9,8,7,7,7,6,6$.

For $(e,d)=(5,2)$ or $(7,3)$ the biases in $G$ are $2(\alpha_x-d)\ge0$. For any exception $v$,
$$
 \sum_{x\ne v}(\alpha_x-d)\ge\sum_{X\in P}|X|-e-13d
 \ge\begin{cases}7,&e=5,\\4,&e=7.\end{cases}
$$
There is a strict inequality and $G$ contains both endpoints. The left side of (1) is at least $646+11\cdot4/8=651.5$, a contradiction. It remains to rule out $e=6,d=2$.

## 3. Two opposite minimizers for six edges

Every minimizer $y$ occurs in precisely two bases $B_y,M$ and has degree $D$ in $\mathcal F$. First we find a base $X$ contained in at least four bases. As in the [four-base construction](directions-zh.md), at least two rows of $Q\setminus P$ contain $y$. Some such row $H_0$ misses a point $z$ with $\alpha_z<4$. Otherwise deleting the two smallest such rows after projection leaves a smaller strict counterexample. Since $z\in M$, every base missing $z$ joins with $H_0$ to give $B_y$. There are at least three such bases. Pick two of them other than $B_y$. They lie both in $B_y$ and in the union $C_*$ of all bases omitting $y$, itself a base. The smaller of the two is strictly contained in $C_*$. This gives a base $X$ contained in the four distinct bases $X,C_*,B_y,M$. By (2), $|X|\ge6$.

Now take a smallest $H\in Q\setminus P$ containing $y$. If it contains every minimizer, removing it from $G$ leaves maximum degree at most $D-3=(m-7)/2$. This deletion preserves union closure. Any projected row contained in $H$ must be in $Q\setminus P$, since otherwise joining its upper preimage with $H$ would allow $i$ to be adjoined to $H$. If $H$ were the union of two retained rows, one would be a smaller such row containing $y$. The empty and top rows remain. Every point of $X$ has $j_x\ge4$ and hence new bias at least 2. Even ignoring one column, at least five of these points remain. The left side of (1) is at least $646+11\cdot5/8>650$.

Thus $H$ misses another minimizer $z$. Write $B=B_y,\ C=B_z$. Joining $H$ with any base missing $z$ gives $B$, so $B$ misses $z$ and contains every base except $C,M$. Repeating the argument for $z$ gives a minimizer $t$ with $B_t\ne C$. Hence $B_t\subseteq B$. Since $t$ occurs only in $B_t,M$, this forces $B_t=B$. Thus $C$ contains every base except $B,M$.

The other three bases lie in $B\cap C$ and avoid $y,z$, so form a union-closed triple. Denote their top by $A$ and the others by $N,L$ with $|N|\ge |L|$. By (2), $|L|\ge6$. Since $N$ is not contained in $L$, it has at most five supersets in $P$. As $5\cdot64<327$,
$$
 |L|\ge6,\qquad |N|\ge7,\qquad |A|\ge8. \tag{3}
$$

## 4. A projection with signed biases

Return to $G$ before the extra deletion. Now $b_x=m-6-2\deg_G(x)=2\alpha_x-5$ can be $-1$. Since $A$ lies in $A,B,C,M$ and $N,L\subseteq A$,
$$
 b_x\ge f_x=-1+4[x\in A]+2[x\in N]+2[x\in L].
$$
By (3), $\sum f_x\ge44$, and $f_x\le7$. For any order, all coefficients of the biases in $T$ are nonnegative. Replace $b$ by $f$ and bound the discounts on the first three columns using the upper bound on $f$. This gives
$$
 8T\ge 8(647+44)-8\cdot7-5\cdot7=5437. \tag{4}
$$
A complete order gives at most 5149. The section upper bounds themselves have no sign condition on the biases.

Suppose sorting stops on $S$ of size $s$. Put $K=\{X\in G:X\subseteq S\}$. For $x\in S$ let $U_x$ consist of the subsets of $S$ containing some row of $K$ through $x$. By the [ordering rule](fourteen.md), $|U_x|\ge2^{s-1}/3$, in particular $S\in K$. Write
$$
 c(R)=\sum_{X\in R}(2|X|-s),\qquad R\subseteq 2^S .
$$

**Fibre lemma.** In each class of rows of $G$ with a fixed trace outside $S$, the family $R$ of traces on $S$ satisfies $c(R)\ge0$.

Indeed, $R$ is union-closed and stable under adjoining any row of $K$. Thus $K\cup R$ is union-closed and $R$ is an upper set in it. Give $R$ weight $1+k$ and the remaining rows weight one, with $k$ any nonnegative integer. Each $U_x$ can only grow, so sorting stops with an empty prefix. In the [stopping estimate](../audit/density-zh.md), (A3), (A4) and the bias identity give a nonpositive sum of biases, without requiring nonnegative individual biases for this direction. Therefore $c(K\cup R)+k c(R)\ge0$. Take $k>|c(K\cup R)|$.

Since $K$ is the fibre at the empty outside trace,
$$
 0\le c(K)\le-\sum_{x\in S} b_x\le s-4(s-6)_+-2(s-7)_+. \tag{5}
$$
The last bound follows from (3) on fourteen columns. Hence $s\le7$, and $c(K)\le3$ if $s=7$. There are no singleton rows in the projection. Each two-set comes from a triple through $i$, so there are at most two by the [local triple bound](../free/README.md). In particular $s\ne1$.

## 5. Counting the internal rows at a stop

The caps below allow some slack. Count $\varnothing,S$ first and write $p,t,q,r,u$ for the numbers of **proper** rows of sizes two through six, as applicable.

| $s$ | Cap on $\lvert K\rvert$ | First $14-s$ sections in eighths | Total in eighths |
|---:|---:|---:|---:|
| 2 | 2 | 5042 | 5224 |
| 3 | 5 | 4983 | 5398 |
| 4 | 7 | 4881 | 5406 |
| 5 | 11 | 4666 | 5403 |
| 6 | 18 | 4316 | 5378 |
| 7 | 33 | 3740 | 5423 |

Below five columns use $p\le2$ and (5), which gives $2t\le4$ for four columns. On five columns $t+3q\le5+p$, giving $|K|\le11$.

**Six columns.** Here $2q+4r\le6+2p\le10$. A given four-set is the union of two distinct triples in six unordered ways, a five-set in fifteen ways. A pair spanning the full set consists of complements, so
$$
 \binom t2\le6q+15r+t/2 .
$$
If $|K|\ge19$ then $t\ge10$, giving $\binom t2-t/2\ge40$ while $6q+15r\le36$.

**Seven columns.** Assume $|K|\ge34$. A six-set can be the union of two triples in ten unordered ways. Thus
$$
 q+3r+5u\le3+3p+t\le9+t,\qquad
 \binom t2\le6q+15r+10u .
$$
Combining these with the count gives
$$
 t\ge11+r+2u,\qquad t^2-13t+6r+40u\le108 .
$$
For $u\ge2$ we have $t\ge15$ and the second left side is at least 110. For $u=1$ we likewise get $r\le3$.

Complement within $S$ to obtain an intersection-closed family with $u$ singletons, $r$ pairs and $t$ four-sets. Call a point ordinary if it does not occur as a singleton.

* For any ordinary point used by a four-set, the intersection of all members containing it also contains a second point. Thus its four-set degree is at most $\binom52=10$. If it belongs to no pair, four-sets through it have pairwise intersections of size at least three, so there are at most four. To see this, delete the point. The resulting triples on six points meet in at least two points. Fix two, say $abc,abd$. At most four can contain $ab$. If any triple omits part of $ab$, it must be $acd$ or $bcd$, forcing every triple into these four points.
* Two ordinary points forming a pair occur in exactly the same members, since otherwise intersecting with that pair gives a singleton.

If $u=0$ and $r\le1$, counting incidences gives $4t\le28+12r$, contradicting $t\ge11+r$. If $u=0$ and $r\ge2$, two pairs are disjoint and must each be taken or omitted as a whole. Completing from three remaining points gives at most $1+2\binom32=7$ four-sets.

For $u=1$ each four-set contains at least three ordinary points. If $r\le1$, $3t\le24+12r$, contradicting $t\ge13+r$. If $2\le r\le3$ and every pair uses the singleton, $3t\le24+6r$, again insufficient. Otherwise two ordinary points must occur together. At most ten four-sets contain both, and at most four omit both. All five possible four-sets on the other five points would generate all five singletons by intersection. Thus $t\le14<13+r$.

The [graph check](stopped_graph.py) also verifies the last step without the ordinary-point argument. For each possible table of singletons and pairs, join two four-sets only if their intersection is a triple or appears in the table. The four-sets present must form a clique. Fix the singleton labels and try all possible pair lists. See the [clique bounds and required sizes](stopped-graph.txt).

## 6. Summing the prefix

The first zero in the complement is the original first occurrence. For the first $14-s$ sections apply the [rational bounds](../envelope/README.md) and [integer rounding](fourteen.md). Two calculations in [stopped.py](stopped.py) use 25,920 and 23,328 boxes for the complete scores in dimensions ten to fourteen and for these prefixes. They give the same [integer bounds](stopped.txt).

With seven columns left, only seven have been selected. A few earlier prices use a lower bound at step eight. The **minimum candidate density** there is at least $1/3$. The [multiple-column argument](../multiple/README.md) allows that floor for every remaining direction. Use the last box ending at $1/3$ for this parameter, with only its left endpoint used as a witness. Generator projections for the first seven sections refer at most to section seven. No price for section eight is counted.

The rows of $K$ avoid the first three coordinates. Each contributes $107-16|X|$ to $8T$, making the remaining contribution
$$
 (107-8s)|K|-8c(K)\le(107-8s)|K|.
$$
Every total in the table is strictly below 5437 in (4), ruling out six edges. Together with Section 2, this gives $e\ge7$. At $e=7$, $d=2$ and the projected maximum is $D-2=(m-7)/2+1$.

**Scope.** [WeakBias](../formal/Frankl/WeakBias.lean) and [SixEdges](../formal/Frankl/SixEdges.lean) check projection, deletion and the exclusions given a density budget. [ForkBases](../formal/Frankl/ForkBases.lean) and [StopScore](../formal/Frankl/StopScore.lean) check the opposite bases, size and pointwise bounds, score for any order and suffix length. [StoppedFibre](../formal/Frankl/StoppedFibre.lean) derives the fibre inequality from the empty-prefix weighted estimate, proved in [WeightedMatch](../formal/Frankl/WeightedMatch.lean). [StopTail](../formal/Frankl/StopTail.lean) checks the arithmetic implications of the counting inequalities and the final comparison. The sorting geometry, section certificates, some combinatorial counts and their full assembly still require independent verification.
