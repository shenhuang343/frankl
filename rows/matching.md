# Matching missing incidences to new incidences in union-closed families

**AI research draft without independent human peer review.** [中文](matching-zh.md) · [Rank tails](boolean.md) · [Lean theorem](../formal/Frankl/LabelExtension.lean) · [Reproduction](verification.md#labelled-matchings)

Let $H\subseteq 2^V$ be union-closed on an $s$-element ground set. Allow an auxiliary family $P\subseteq2^V$ such that $Y\in H,\ W\in P$ implies $Y\cup W\in H$. We may take $P=\varnothing$. For rows with fixed exterior outside $V$, we may include in $P$ all original rows lying entirely in $V$.

A **hole** is a pair $(Y,j)$ with $Y\in H$ and $j\in V\setminus Y$. We assign holes injectively to present incidences. Each assigned row will contain both the requested coordinate and the assigned coordinate, with an additional implication between them.

## 1. The matching

For each label $j$ of interest choose a base $L_j\subseteq V\setminus\{j\}$ and put $R_j=V\setminus(L_j\cup\{j\})$. Choose $A$ uniformly from $2^{R_j}$. Test whether

$$
 \Pr[\exists W\in P\cup H,\quad j\in W\subseteq L_j\cup\{j\}\cup A]\ \ge\ 1/3. \tag{1}
$$

Different labels can use different bases. All requests of the same label that need this test share a single base.

**Theorem 1.** Take any subset of the following holes, including possibly all of them.

* Take $(Y,j)$ if $Y\cup\{j\}\in H$, regardless of (1).
* Take $(Y,j)$ if $j$ passes (1) and $L_j\subseteq Y$.

There is an injection $(Y,j)\mapsto(X,i)$ with

$$
 X\in H,\quad Y\subseteq X,\quad i,j\in X\setminus Y,\quad
 \forall W\in H,\quad j\in W\subseteq X\ \Longrightarrow\ i\in W. \tag{2}
$$

All one-step extensions can be fixed simultaneously, so that $Y\cup\{j\}\in H$ implies the image is $(Y\cup\{j\},j)$. Every other pair has $|X\setminus Y|\ge2$. When all one-step extensions have been requested, every other target also satisfies $X\setminus\{i\}\notin H$.

In particular, if (1) holds with empty bases for all labels, every hole can be matched. In this case (1) is a shadow test on the face containing $j$. The [stopping condition](boolean.md), which uses only the shadow of $P$, suffices. The local implication in (2) constrains the possible destinations even when only one label is tested and only its holes are requested.

**Why the coordinate can change.** Let $V=\{1,2\}$ and $H=\{\varnothing,\{1\},V\}$. Label 2 passes the empty-base test, yet it has two holes and only one present incidence. After fixing the two one-step extensions, $(\varnothing,2)$ must go to $(V,1)$. Every subrow of $V$ containing 2 contains 1, as required.

## 2. One unit per uncovered hole

Let $T$ be the requested set. Take $U\subseteq H$ upper relative to $H$, meaning $Y\in U,\ Y\subseteq X\in H$ implies $X\in U$. Put

$$
 e(U)=|\{(Y,j)\notin T:Y\in U,\ j\in V\setminus Y\}|,\qquad
 I_U(X)=\bigcap_{Y\in U,\ Y\subseteq X}Y,\qquad
 c(U)=\sum_{X\in U}(2|X|-s).
$$

**Theorem 2.** We have

$$
 c(U)+e(U)\ \ge\ \sum_{X\in U}|I_U(X)| . \tag{3}
$$

Write $H_k=\{X\in H:|X|\ge k\}$. For $0\le k\le s$,

$$
 \left(\sum_{\ell=k}^s\binom{s}{\ell}\right)
          \big(c(H_k)+e(H_k)\big)
 \ \ge\ k\binom{s}{k}|H_k| . \tag{4}
$$

If $s>0$, $H$ is nonempty and $e(H)=0$, some point belongs to at least half the rows. A general strict counterexample may have uncovered holes.

**Proof.** Each request from $U$ has $X\in U$ and $i\notin I_U(X)$. Compare $\sum_{Y\in U}(s-|Y|)-e(U)$ with $\sum_{X\in U}(|X|-|I_U(X)|)$ to obtain (3). For fixed $k$ and every $\ell\ge k$, write $n_\ell$ for the size of level $\ell$. Then

$$
 c(H_\ell)+e(H_k)\ge c(H_\ell)+e(H_\ell)\ge\ell n_\ell .
$$

In the [rank recurrence](boolean.md#2-comparing-entire-rank-tails) add the **same** $e(H_k)$ to each $c(H_\ell)$. Consecutive differences are unchanged and the residual at the top is nonnegative. The same induction proves (4).

For a full matching let $w$ be an arbitrary real function on rows. Put

$$
 M(X,i)=\max\big(\{0\}\cup\{w(Y):Y\in H,\ Y\subseteq X\setminus\{i\}\}\big).
$$

Each score $w(Y)$ is at most the price $M(X,i)$ of its target. Therefore

$$
 \sum_{X\in H} w(X)(2|X|-s)\ \ge\
 \sum_{X\in H}\sum_{i\in X}\big(w(X)-M(X,i)\big). \tag{5}
$$

For increasing nonnegative $w$ each summand on the right is nonnegative. Applying (4) on the upper level sets of $w$ and summing with the level widths gives the corresponding weighted rank-tail mean comparison. Each upper level set inherits the matching by restriction.

## 3. Hall's condition

First consider only holes requested under (1), which may include one-step extensions. Take any subset $S$ of these requests. We prove that it has at least $|S|$ possible targets under (2). All cube sums below are unnormalised.

### 3.1 Marking coordinates in the complement family

Put $\mathcal A=\{V\setminus Y:Y\in H\}$, an intersection-closed family. For $Z\in\mathcal A$ set

$$
 D(Z)=\{j\in Z:\exists(Y,j)\in S,\quad Y\subseteq V\setminus Z\}.
$$

Then $|S|\le\sum_Z|D(Z)|$. For $X\subseteq Z$ in $\mathcal A$ we have $X\cap D(Z)\subseteq D(X)$. The common base gives $Z\setminus\{j\}\subseteq R_j$ whenever $j\in D(Z)$.

For $y$ contained in some row of $\mathcal A$ let $x(y)$ be the least such row. Let $J_X$ count generators of $X$, the sets $y$ with $x(y)=X$. Put $v(y)=1/J_{x(y)}$, extended by zero elsewhere. Each class has mass one. The [generator count](../audit/density-zh.md#3-从生成元到截断转移引理-4) implies that $v$ is decreasing. Set

$$
 v_j(y)=v(y)\,\mathbf1\{\exists Z\in\mathcal A:\ y\subseteq Z,\ j\in D(Z)\}.
$$

This is still decreasing. If $x(y)=X$ and $j\in X$, it equals $v(y)\mathbf1\{j\in D(X)\}$.

On the face without $j$ let $B_j$ be the increasing event that no row of $P\cup H$ containing $j$ avoids $y$. On the support, $y\in B_j$ iff $j\in x(y)\setminus y$. Indeed $V\setminus x(y)$ is the largest original row avoiding $y$, and any witness in $P$ can be adjoined to this row by union. Define

$$
 G_j=\sum_{j\in y}v_j(y),\qquad F_j=\sum_{y\in B_j}v_j(y).
$$

The unit mass of each class gives $\sum_Z|D(Z)|=\sum_j(G_j+F_j)$.

### 3.2 Direct and additional entries

Take a supported $z$ containing $j$ and put $y=z\setminus\{j\}$. If $j\in x(y)$ then $x(y)=x(z)$. These terms correspond bijectively to the supported terms in $F_j$. Thus

$$
 G_j+F_j=2F_j+\sum_{\substack{y:\ j\notin y\\ y\notin B_j}}v_j(y\cup\{j\}). \tag{6}
$$

A label never marked contributes zero. Otherwise all nonzero terms of $F_j$ lie in $2^{R_j}$. Complementing there, (1) gives $|B_j\cap2^{R_j}|\le(2/3)2^{|R_j|}$. Apply the [weighted entry bound](../formal/Frankl/StopProfile.lean) on this face, then extend its right side to the entire cube. This gives

$$
 F_j\le\sum_{i\in V}\sum_{y:\,y\notin B_j,\ y\cup\{i\}\in B_j}
               v_j(y\cup\{i\}). \tag{7}
$$

The boundary input here says that for an increasing event of density at most $2/3$ and a nonnegative decreasing weight, the total weight inside the event is at most the sum over entering edges of the weight at the upper endpoint. See the [proof of the entry inequality](../audit/density-zh.md#2-进入递增事件的代价引理-3).

### 3.3 Grouping by the upper closure

Fix the added coordinate $i$ and upper closure $Z$. Write $X\to_i Z$ if $X\in\mathcal A,\ i\notin X$ and $x(X\cup\{i\})=Z$. Put

$$
 E=Z\setminus(X\cup\{i\}),\qquad u_X=J_X/J_Z .
$$

Every generator $y$ of $X$ goes to the same class $Z$ on adding $i$. If the closure is unchanged, or the upper endpoint is outside the support, the direct term in (6) and the weighted entries in (7) vanish. The contribution of one arrow to the direct terms of (6) and twice the right side of (7) is

$$
 \left(\mathbf1_{\{i\in D(Z)\}}+2|D(Z)\cap E|\right)u_X . \tag{8}
$$

Indeed the direct term tests only $i$. An entry for a further label $j$ occurs precisely for $j\in E$, and the restricted weight then selects $j\in D(Z)$. Call the arrow usable if $D(Z)\setminus X\ne\varnothing$. At fixed $i,Z$ the sum of (8) is at most the number of usable arrows.

* If $i\in D(Z)$ every arrow in the group is usable. The [grouped inequality](../formal/Frankl/Transfer.lean) `arrows_pay` at parameter zero gives $\sum_X2|E|u_X\le\sum_X(1-u_X)$. Add $\sum_Xu_X$. Grouping is needed here.
* Otherwise unusable arrows contribute zero. Each usable arrow separately satisfies $2|D(Z)\cap E|u_X\le 2^{|E|}u_X\le1$. For the last inequality, adding $i$ and any subset of $E$ to a generator of $X$ gives distinct generators of $Z$ as both choices vary.

Each usable arrow gives a position $(V\setminus X,i)$. These are distinct because $X,i$ determine $Z$. Take $j\in D(Z)\setminus X$ with witness $(Y,j)\in S$. We have $Y\subseteq V\setminus Z$ and $i,j\in Z\setminus X$. If a row $W\subseteq V\setminus X$ avoids $i$, its complement contains $X\cup\{i\}$, hence contains $Z$. So $W$ avoids $j$. This proves the last part of (2). All usable arrows contribute to the neighbourhood of $S$, proving Hall's condition.

### 3.4 Fixing one-step extensions

Suppose $a=(Y,j)$ has one-step target $b=(Y\cup\{j\},j)$. Any request $p=(U,k)$ that can use $b$ must have $U\subseteq Y$ and $k=j$. Indeed if $k\ne j$ then $k\in Y$, and $Y$ violates the implication in (2). Thus $p$ can use any possible target of $a$. If $p$ passes the base test then $a$ passes the same test.

For an arbitrary subset of requests first count neighbours of those passing the base test. The remaining one-step requests have distinct one-step targets outside this neighbourhood. Thus Hall's condition still holds. Apply the finite marriage theorem. If $a$ does not yet go to $b$, move it there and send the former occupant of $b$, if any, to the former target of $a$. Previously fixed one-step pairs are undisturbed. Applying this successively proves Theorem 1.

If all one-step requests are included, every target $(X,i)$ with $X\setminus\{i\}\in H$ is already occupied by a one-step request. This proves the assertion about the remaining pairs.

## 4. Scope illustrated by two examples

**Seven rows.** Use strings of digits for sets and take $V=12345$,

$$
 H=\{1,234,1234,15,1235,145,12345\},\qquad P=\varnothing.
$$

All pairwise unions stay in $H$. Labels 2 and 3 each give $5/16$ with empty base, by the sets containing $234$ or $1235$. Even allowing the largest stabilising family $P_{\max}=\{A:\forall X\in H,\ X\cup A\in H\}$ adds only the empty set to $H$, so the global stop fails.

For both labels the requests requiring the test are exactly those from $1,15,145$. Set $L_2=L_3=\{1\}$ so each now gives $3/8$. For labels 1, 4, 5 the empty-base fractions are $16/16,7/16,8/16$ respectively. Theorem 1 covers all holes.

**Why the base cannot change at each row.** Take a six-element set $B$ and an extra point $j$. Let $H$ consist of all subsets of $B$ and the rows $\{j\}\cup A$ for $A\subseteq B,\ |A|\ge5$. This family is union-closed. With a separate base $L_j=Y$ for each request $(Y,j)$ at $Y\subseteq B,\ |Y|\ge3$, at most three bits remain free and at most one of them may be absent. The success probability is at least $1/2$. There are $20+15+6+1=42$ requests. Only targets containing $j$ are possible. The six rows of size six give at most 36 positions. The top gives only position $j$, since deleting any original point there leaves a row containing $j$, which rules out that point under (2). There are at most 37 targets.

## 5. Verification

The [Lean proof of the rank comparison](../formal/Frankl/StopRanks.lean) now goes from the shadow hypothesis through the boundary profile and generator counts. The [matching without the label constraints](../formal/Frankl/RankMatching.lean) is equivalent to the zero-error form of (3) on all relative upper families. [WeightedMatch](../formal/Frankl/WeightedMatch.lean) gives (5) and [WeightedRanks](../formal/Frankl/WeightedRanks.lean) treats weighted tails at a global stop.

For the label and local implication constraints see [MarkedWeight](../formal/Frankl/MarkedWeight.lean), [MarkedEntry](../formal/Frankl/MarkedEntry.lean), [MarkedArrow](../formal/Frankl/MarkedArrow.lean), [LabelledMatch](../formal/Frankl/LabelledMatch.lean) and [LocalLabels](../formal/Frankl/LocalLabels.lean). [LabelExtension](../formal/Frankl/LabelExtension.lean) proves Theorem 1 as `Frankl.Labelled.assign`. [RankDefect](../formal/Frankl/RankDefect.lean) proves (3) and (4). The examples, enumerations and remaining steps in the 701-set argument require separate verification.

A [direct construction](matching.cpp) visits 2,747,402 labelled union-closed families on five points containing the full row. Of these, 2,033,230 pass the global stop. The other families give 1,586,217 maximal combinations of requests from local bases. In 6,180 of these families the local criterion covers every hole. See the [construction record](matching.txt) and a [second count](matching-check.txt) by [splitting on one coordinate](matching_check.py). The second program checks both examples independently.
