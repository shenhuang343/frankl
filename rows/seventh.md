# A 685-member bound without a fifteen-point exclusion theorem

[701 without the fifteen-point theorem](ten.md) · [Fifteen edges](orders.md) · [Rank tails](boolean.md) · [Checks](verification.md#rank-tails-and-fifteen-edges)

**AI research draft without independent human peer review.** [中文证明](seventh-zh.md) · [Seven-edge theorem](stopped.md) · [Reproduction](verification.md#signed-projections-and-seven-edges) · [Row generator](seventh.cjs) · [Suffix computation](suffix.cpp)

**Theorem.** A finite union-closed family with nonempty union in which every element occurs in strictly fewer than half the members has at least **685 members**. At least three distinct nonzero incidence columns have degree at least **342**. In particular the conjecture holds through 684 members. The general case remains open.

The [previous argument for 685](eighth.md) used a conditional exclusion on fifteen points. The [653-member preprint](https://hexagonmath.org/2612.10096v1) avoided that input. The present proof extends the latter route by using [seven complete edges in every direction on fifteen columns](stopped.md) and [seven free columns among twelve](../free/pairs.md). It leaves larger fifteen-column cases open.

## 1. Range

Suppose a strict counterexample has at most 684 members. Minimize the row count $m$, then the number $n$ of distinct nonzero columns. Use the [minimality reduction](README.md) to keep the empty row and write $m=2D+1$. By the [dependency order for 653](fifteen.md), $m\ge653$ and $n\ge15$.

* For $n\ge16$ use the interval $653\le m\le683$ in the [eight-position calculation](eighth.md). Its dimension assumption holds for this minimum by the case split.
* For $n=15$ use the same interval below. The projections use global minimality. The seven-edge argument requires only $m\ge653$ as a size input.

## 2. Degree credit at seven edges

Use the notation $i,Q,P,M_i,j_z,\delta_z,\alpha_z$ of the [directional proof](directions-zh.md). For nonnegative unit weights $w$ supported on maximal columns put $s(X)=\sum_{x\in X}w_x$ and $\sigma=\sum_x w_x\delta_x$. The mark $M_i$ has score $1-w_i$. For exactly seven edges, the [seven-edge theorem](stopped.md) gives $\min_{z\ne i}\alpha_z=2$. There are four distinct unmarked bases $B,C,A,E$ with
$$
 s(B)+s(C)-\tfrac12\{s(A)+s(E)\}+\tfrac12\sigma\ \ge\ 1-w_i . \tag{1}
$$

Indeed, a minimizer $y$ occurs in precisely two bases $B,M_i$ and has degree $D$. At least five rows containing $i$ miss $y$. Thus at least three rows of $Q\setminus P$ contain $y$. One such row $H$ misses a point $z$ with $\alpha_z<5$. Otherwise remove the three smallest in increasing order as in the [deletion argument](directions-zh.md). The projection would have $m-10=2(D-5)+1$ remaining rows with all degrees at most $D-5$, contradicting minimality.

Now $z\in M_i$ and at least three bases miss $z$. Adjoining $H$ to any of these gives $B$, so $B$ misses $z$ and contains all bases missing $z$. Take $C_*$ to be the union of the bases omitting $y$.
If $z\in C_*$, take $C=C_*$. Two bases $A,E$ other than $B$ that miss $z$ lie in $B\cap C$, and $B\cup C=M_i$, proving (1).
If $z\notin C_*$, then $C_*\subseteq B$. Every $x\in M_i\setminus B$ occurs in just one base, the mark, so it cannot minimize $\alpha$ and must have $\delta_x\ge2$. Thus $\sigma\ge2(1-w_i-s(B))$. Of the bases other than $B,M_i$, take $C$ with highest score and any two others for $A,E$, again giving (1).

## 3. Seven free positions

Use fifteen columns and $m_0=653,\ M=683$. Apply the [empty-row correction](lift.md) with numerator $1.46$ on the empty row and $F(s)=\exp(-1.78s-3.27s^2)$ elsewhere. Let $h$ be the average numerator and sample proportionally to these numerators. Keep the [same cover](lift.cjs) of 1,815 boxes, row target $T_*$ and prefix $I$ of at most three columns, including the [extreme diameter and mode 1 cases](eighth.md). Apply the [fifteen-column entropy test](fifteen.md) and use fifteen marks with no credit for extra dimensions.

Since $m\le683<750$, any twelve columns outside $I$ have seven free columns by the [nested pair argument](../free/pairs.md). No nonempty row lies entirely within them. Thus the all-zero history before the suffix can only come from the empty row. Keep the verified adjusted comparison for triples with a further deduction $c$. Retain the entropy deduction and forgo any extra nonnegative $Mc$ in the payment. This leaves just one suffix length, seven, always tested at $T_*$. Count $15-3-7=5$ middle positions and use the [middle-position compensation](weighted.md) for empty prefixes and unadjusted pairs, with $.830\le.00132M$.

Select low-entropy positions backwards with thresholds $(.037,.037,.037,.036,.035,.032,.026)$. Write $r$ for their number. When $r>0$, use seven or eight edges in each direction needing the edge estimate, including the marked edge. If more than eight exist, retain eight. Write $e=7,8$ for the number used. Apply the [parallel-edge discount](advance.md) and [joint merging](weighted.md) with $\eta=1/T$. For a fixed edge, conditional on $j$ earlier operations, the number $K$ of retained edges in its pair of blocks satisfies
$$
 \mathbb E K\le\min(2^j,1+(e-1)j/(r-1)),
$$
using 1 for $r=1$. Interpolate $k^{-\eta}$ between consecutive positive integers. The interpolation is convex and decreasing. Evaluating at this upper bound and averaging over $j=0,\ldots,r-1$ gives the output discount $d_e$. Positions using direct estimates serve as dummy operations.

Use the [trial bounds](proof-zh.md) and [input coefficient](weighted.md) for complete edges. For a given column weight cell the ordinary edge price is
$$
 E_e(s,w)=\frac{\alpha_+}{h_+}\mathcal H(F(s),F(s+w))
     +d_e g_\eta(V(s),V(s+w))+\frac{c_0-J(s)}r.
$$
Here $\mathcal H$ denotes homogeneous entropy, $g_\eta$ the gain on merging, and $V,J,c_0$ the row functions and constant in the original estimate. Price the marked edge separately with $s=1-w$ and the mark allowance in the last term. For a negative trial coefficient, charge the loss once at the entropy ceiling.

With seven edges put $\kappa=\min(.800,2t/r)$, where $t$ is the row coefficient. Write $U_0,U_+,U_-$ for grid lower bounds on $E_7,E_7+\kappa s/2,E_7-\kappa s$ respectively, and $w_+$ for the upper endpoint of the weight cell. Use the following lower bound apart from the marked edge.
$$
 \max\{6U_0,\ 2U_++2U_-+2U_0+\kappa(1-w_+)\}. \tag{2}
$$
Increase the price for $A,E$ in (1), decrease it for $B,C$ and leave the other two unchanged. By (1) the second expression spends at most $\kappa\sigma/2\le t\sigma/r$. Across all directions this stays within $t\sigma$. Each ordinary row is used at most once per direction, justifying the division of its allowance by $r$. With eight edges use seven ordinary edge lower bounds. Add the corresponding marked edge in each case before taking the minimum. This preserves the joint estimate for each subset needed by the [feedback step](lift.md).

## 4. Computation

The [suffix transcript](seventh-suffix.txt) has 549 direct exclusions and 1,266 boxes with eight cases each, $r=0,\ldots,7$, for 10,128 checks. Initial total entropy excludes 1,587 cases. A further 119 use tightened total entropy on at least one weight interval. Keep the seven original methods and four feedback methods and add the feedback method with a score and weight grid of denominator 1,000 and $T=9$, otherwise using the [same parameters](lift.md). Only original index 981 at $r=5$ needs this last method. Each success requires strict positivity. A [rational audit](seventh-audit.txt) checks target corrections, the reference at zero, entropy floors and dimension parameters for every box.

This excludes the sixteen odd sizes from 653 to 683. Parity of the minimum yields $m\ge685$. The [third-degree deletion argument](proof-zh.md) then gives $2c_3+1\ge685$, so $c_3\ge342$.

**Scope.** See [the structural proof](stopped.md) for the formal coverage of projections and biases. The suffix step uses conditional results in [SuffixFeedback](../formal/Frankl/SuffixFeedback.lean) and [FeedbackEntropy](../formal/Frankl/FeedbackEntropy.lean). The complete combinatorial, entropy and computational argument still requires independent verification.
