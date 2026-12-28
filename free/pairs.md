# Counting nested pairs in exterior fibres

**AI research draft without independent human peer review.** [中文证明](pairs-zh.md) · [Integer log](pairs.txt) · [Reproduction](verification.md#nested-pairs-in-exterior-fibres) · [Lean](../formal/Frankl/ExternalPairs.lean)

Let $\mathcal F$ be a finite union-closed family of $m$ distinct finite sets with nonempty union. Suppose each element belongs to strictly fewer than half the members. Call members rows and elements columns. A column set is **free** if it contains no complete nonempty row.

**Theorem.** Every selection of $n$ columns contains a free subset of the indicated size in each of the following ranges. We count $m$ in the original family, which need not be minimal or contain the empty set.

| $n$ | Free columns | Upper limit on $m$ | [Earlier guarantee](balance.md) |
|---:|---:|---:|---|
| 12 | **7** | 750 | 6 through 2,084 |
| 13 | **7** | 2,478 | 7 through 2,084 |
| 14 | **8** | 800 | 7 through 2,084 |
| 16 | **9** | 1,168 | 9 through 1,128 |

For example, in a hypothetical minimal counterexample with 15 columns and at most 750 rows we may specify three columns and then choose a free seven from the remaining twelve. These seven can be put last in the [entropy chain](../rows/weighted.md). Excluding a given family size requires further estimates.

## 1. Scores and inputs

Fix $n$ columns $V$. The internal family $P$ consists of rows contained in $V$, with the empty row adjoined if necessary. Its transversal number $\tau(P)$ is the minimum size of a set meeting every nonempty member. The largest free set in $V$ has size $n-\tau(P)$. Suppose no free set of size $n-d+1$ exists. Thus $\tau(P)\ge d$.

Write $f(a)$ for the guaranteed number of free columns among any $a$. Use the thresholds $(0,0),(1,1),(2,2),(4,3),(5,4),(7,5),(11,6)$ from the [local restrictions](README.md) and [seven- and eleven-column proof](seven.md). For $n=14,16$ also use the odd orders $(13,7),(15,8)$ strictly below $n$ from the [theorem through 2,084 rows](balance.md). Take the largest eligible second coordinate with first coordinate at most $a$. In each case $f(n-1)=n-d$. Hence $V\in P$. Otherwise an unused column could be added to a free set of size $n-d$ among the others.

Give each original row $X$ score $q|X\cap V|-p$. Group rows according to $X\setminus V$. We call the fibres with nonempty outside part exterior. The table gives lower bounds $B$ for the score of the **nonempty internal rows**. Each exterior fibre has nonnegative score.

| $n$ | $d$ | $p$ | $q$ | $B$ | Least gap |
|---:|---:|---:|---:|---:|---:|
| 12 | 6 | 1079 | 200 | 90850 | 342 |
| 13 | 7 | 599 | 100 | 126330 | 54 |
| 14 | 7 | 289 | 50 | 48768 | 90 |
| 16 | 8 | 57 | 10 | 26826 | 8 |

An original empty row costs at most $p$. The last column is the minimum of

$$
 B-p+pm-nq\left\lfloor(m-1)/2\right\rfloor
$$

over the stated range. Positivity contradicts the frequency bound on each column.

For the internal bound combine the [deletion identities, local caps and witness chains](balance.md#4-internal-certificates) with the [adjacent edges and residues in extension families](residues.md#2-two-counts-at-each-path). Use $f$ as above and $L_t=\min\{a:a-f(a)\ge t\}$ for the lower bound on support size. For 16 columns the [previous exterior calculation](balance.md#5-exterior-certificates-and-arithmetic) suffices. For the other three cases we add the following information to that calculation.

## 2. Deletion in an exterior fibre

Fix an occupied exterior fibre. Its traces $H$ on $V$ are union-closed and satisfy $A\cup X\in H$ whenever $A\in H,\ X\in P$. Thus $V\in H$ and the empty trace may be absent. At each step delete a uniform point of the current support and all rows containing it. If $H$ disappears, stop. Otherwise shrink the support to the union of the surviving exterior traces. Every surviving internal row is still in this support, as seen by taking its union with any surviving trace. Shrinking therefore costs no additional loss in the internal transversal number.

After $d-t$ deletions let $s$ be the current support size. The internal transversal number is at least $t$. Stop at $t=1$. All probabilities below include reaching state $(s,t)$. Let $x_i$ be the probability that a uniform $i$-set belongs to $H$. Then $x_s$ is the state probability. Let $y_{a,b}$ be the probability that both sets of a uniform nested pair $A\subseteq B$ with sizes $a,b$ belong to $H$. We have

$$
 y_{a,a}=y_{a,s}=x_a,\qquad
 x_a+x_b-x_s\le y_{a,b}\le\min(x_a,x_b).
$$

Let $z_{h,a,b}$ be the joint probability of moving from this state to $(h,t-1)$ and finding a uniform nested pair there. Incoming flows sum to the corresponding child probabilities. If $t>1$ and $a<b<s$, then

$$
 \sum_{h\ge b}\binom hb z_{h,a,b}=\binom{s-1}b y_{a,b}.
$$

The pair survives exactly when its larger set avoids the deleted point, with probability $(s-b)/s$. Count surviving pairs on both sides and cancel $\binom ba$. A fibre that disappears contributes zero.

The new support has size $s-1$ precisely when the whole remaining set was present. Choose the deleted point and then the nested pair uniformly on the remaining set before shrinking. Intersecting the pair event with presence of the whole remaining set gives

$$
 y_{a,b}+x_{s-1}-x_s\le z_{s-1,a,b}\le y_{a,b}.
$$

For $b=s-1$ the upper bound is an equality. Retain the previous single-row equations and inequalities as well.

## 3. Extensions of an exterior trace

Fix $A\in H$ of size $a$ and write $r=s-a$. For any $k$-set $K$ of the remaining $r$ positions put

$$
 Q_A(K)=\{X\subseteq K:A\cup X\in H\}.
$$

This family is union-closed and contains the empty set. Its transversal number is at least $j=t-a+f(a)-r+k$. Indeed, to a transversal of the extensions add the $r-k$ omitted positions and a transversal of the internal rows in $A$ of size at most $a-f(a)$. Any nonempty internal row $Y$ still to be met has $\varnothing\ne Y\setminus A\subseteq K$, an extension by stability under union with $Y$.

Let $N_i$ count extensions of size $i$ on all $r$ positions, so $N_0=1$. For $j\ge1$ choose $j$ points of a minimum transversal of $Q_A(K)$ and a row witnessing each, meeting the transversal just there. Their nonempty unions realize every nonempty trace on the chosen points. Thus at least $2^j-1$ nonempty extensions occur with total size at least $j2^{j-1}$. Sum over $K$ to obtain

$$
 \sum_{i=1}^k\binom{r-i}{k-i}N_i\ge\binom rk(2^j-1),\qquad
 \sum_{i=1}^k i\binom{r-i}{k-i}N_i\ge\binom rk j2^{j-1}.
$$

Write $D=N_1$. Closure gives $N_i\ge\binom Di$. For $j=1,k\ge2$ we also use

$$
 \sum_{i=2}^k\binom{r-i}{k-i}N_i\ge\binom Dk+\binom{r-D}k .
$$

If every point of $K$ is a singleton extension, their union is an extension. If none is a singleton extension, the transversal bound supplies an extension of size at least two.

The right sides involving $D$ are convex sequences. Lines through consecutive integer values give lower bounds at every integer. Multiply by the indicator of the state and presence of the uniformly chosen $A$, then average. Replace $N_i$ by $\binom ri y_{a,a+i}$ and the constant one by $x_a$. For $a=0$ this only counts fibres containing the empty trace.

## 4. Seven branches on twelve columns

All rows in an exterior fibre contain a fixed outside point, so $|H|\le\lfloor(750-1)/2\rfloor=374$. Before deletion, separate the case in which the empty trace occurs. Otherwise group by the number of singleton traces,

$$
 0,\quad 1,\quad 2,\quad 3\text{ or }4,\quad 5,\quad 6\text{ through }12 .
$$

With upper endpoint $h$, each $i$-trace contains at most $h$ present singleton traces. Six singleton traces give at least $\binom6i$ different $i$-traces by union for $i\ge1$. Use these constraints only at the root.

## 5. Verification scope

The [primary calculation](pairs.py) combines inequalities with nonnegative integer multipliers. It scales the objective by $10^{10}$, bounds remaining probabilities by $[0,1]$ and rounds the internal score up at the end. The [recount](recount_pairs.py) works with expected numbers of rows and nested pairs using rational arithmetic. All fourteen numerators agree before rounding. The two calculations share the mathematical argument and multipliers. [Tests on concrete fibres](pair_tests.py) exercise the equations, shrinking, stopping and all seven root branches.

[Lean](../formal/Frankl/ExternalPairs.lean) proves the fibre size bound, support reduction, the full-support transition criterion, the deletion count for nested pairs, transversal and total size bounds for extensions, the score contradiction and positivity of the four numerical gaps. The multiplier tables, the complete probability model and the four final conclusions still have steps outside Lean. The general Frankl conjecture remains open.
