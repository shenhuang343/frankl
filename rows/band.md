# Lifting pairs and retaining divergence in a 731-member bound

[Preprint · Hexagon 2612.10847v1](https://hexagonmath.org/2612.10847v1)

**AI research draft without independent human peer review.** [中文证明](band-zh.md) · [Reproduction](verification.md#extension-to-731) · [Suffix log](band-suffix.txt) · [Row audit](band-audit.txt)

**Theorem.** If a finite union-closed family with nonempty union has all its point degrees strictly below half its size, it has at least **731 members**. At least three distinct nonzero incidence columns have degree at least **365**.

This extends the [701-member bound](bridge.md) by excluding the fifteen odd sizes from 701 through 729. We use the same starting results, including the [fourteen-column argument](fourteen.md), [binary entropy inequality](golden.md) and [three-column comparisons](triples-zh.md). The proof does not require an exclusion theorem on fifteen columns. The general conjecture remains open.

## 1. The inequality being checked

Suppose there is a strict counterexample with at most 730 rows. Minimize the number $m$ of rows globally, then the number $n$ of columns, including the empty row. The [minimality reduction](proof-zh.md#1-选取最小反例) and the starting bound give
$$
 m_0=701\le m=2D+1\le M=729,\qquad 15\le n\le D.
$$
The three cases use different consequences of minimality.

* On fifteen columns each direction has [at least fifteen complete edges](orders.md). We use them even for some positions before the free suffix.
* On sixteen columns we apply the [two-column deletion theorem](double.md). Many new pairs are available after a projection. We lift them in an order that keeps their input entropies available.
* On at least seventeen columns we use nine free positions when possible. Otherwise a bound on the number of internal rows gives a gain while leaving a full divergence for a calculation on eight positions.

Here is the common accounting. Use the [tilted law](lift.md#1-an-exceptional-numerator) with $L=1.46$, $F(s)=\exp(-1.78s-3.27s^2)$ and row scores $s(A)=\sum_{i\in A} w_i$. The input numerator is $L$ at the empty row and $F(s(A))$ elsewhere. The probabilities $\nu$ have denominator $mh$. The weights are supported on maximal columns and sum to one. Each positive-weight column has probability $p=\mathbb E_\nu s$, all others have probability at most $p$. Write $q=1-p$, $W=\mathbb E_\nu s^2$, $\lambda=\phi q$, $\phi=(1+\sqrt5)/2$. For independent inputs $X,Y$ let $Z=X\cup Y$, $\pi$ its law, and $G=H(Z)-\lambda H(X)$, with natural logs.

Choose the initial list $I$ of at most three positive-weight columns by the [adjusted comparison](eighth.md#2-which-prefix-requires-an-eighth-free-column), including the empty list. Put $x=\Pr(X_I=0)$, $H_I=H(X_I)$ and $G_I=H(Z_I)-\lambda H_I$. As before, the adjusted gain $G_I^*$ may subtract $.00132(H_0-H_I)_+$ and a box-specific amount $c$ when $x\ge.200$ on the adjusted lists. The special pair and zero modes in [Section 3 of the same proof](eighth.md#3-two-special-cases-without-new-triple-tests) remain in force. If we ignore some of the available payment, the adjustment is still present in the initial comparison.

For clarity, define
$$
 D(u,v)=u\log(u/v)-u+v,\qquad R_*=\sum_{A\ne\varnothing} D(\pi_A,V(s(A))/m).
$$
Use the [row envelope](proof-zh.md#2-熵与行上的余量) with $V=e^P$, row score function $J$, maxima $c_0,c_2$ and coefficients $t,r_0$. The mark $M_j$ is the largest row missing $j$. Write
$$
 \ell(w)=c_2+r_0w-J(1-w),\quad g(s)=c_0-J(s),\quad
 \sigma=\sum_j w_j(D-\deg(j)).
$$
Ordinary rows exclude the empty row, the top and all marks. Then $mD_J$ is the sum of $t\sigma$, all $\ell(w_j)$ and all ordinary $g(s(A))$. The [size calculation](range.md#changes-in-the-estimates) with the [correction for $L$](lift.md#row-bound) supplies $T_*$ such that
$$
 M\{G-G_I+R_*+D_J+G_I-G_I^*\}\le T_* . \tag{1}
$$
We obtain a strict lower bound above $T_*$. A negative target suffices immediately. Otherwise use the chain rule after $I$. Each position has input and output conditional entropies $b,b'$ given the respective preceding histories, and $\Delta=b'-\lambda b\ge0$. Use $M\Delta$ in full. For the nonnegative divergence and row slack we may use just $mR_*,mD_J$.

## 2. Selecting a suffix

A free set of columns contains no nonempty complete row. Put $k$ free columns last, after all middle positions. Select low positions from the back by the [lightest eligible rule](proof-zh.md#4-单列与揭示顺序), using a fixed sequence of thresholds. The first selected is read last. At step $j$ choose a lightest remaining suffix column whose conditional input entropy, given all columns except itself and the already selected ones, is below $\theta_j$. Stop when none qualifies. The thresholds are nonincreasing, so the selected weights are nondecreasing in $j$. Denote their number by $r$. The other $k-r$ positions are called high and have entropy at least $\theta_{r+1}$ when present.

| Use | $k$ | $1000\theta_j$ from the back |
|---|---:|---|
| Fifteen columns | 7 | 55, 50, 43, 37, 35, 32, 26 |
| Sixteen columns | 7 | 37, 37, 37, 36, 35, 32, 26 |
| Sixteen or more | 8 | 36, 35, 34, 33, 32, 31, 30, 26 |
| Seventeen or more | 9 | 40, 38, 36, 35, 34, 33, 32, 30, 26 |

The group and its thresholds are fixed before $r$ is observed. Different methods may be used for different $r$. We use the [free-set bounds on 12, 13, 14 and 16 columns](../free/pairs.md) throughout.

**Fifteen columns.** Take seven free among twelve outside $I$.

**Sixteen columns.** A negative `charge` uses seven free among thirteen. With zero `charge` the prefix has at most two distinct columns, so use eight free among fourteen. With positive `charge` always test the full eight-position target. This includes the empty list and the unadjusted pair. For adjusted lists with $x\ge.200$ also test seven at target $T_*-Mc$. If $x<.200$, take thirteen columns outside $I$. Either they give a free eight or they contain [at least 146 internal rows](../free/residues.md) including the empty row. In the latter case use the [all-zero estimate](eighth.md#1-two-mass-bounds-for-the-all-zero-event) with $x_+=.200$ and the correction $L$.

**Seventeen or more columns.** First try eight free among fourteen at the full target. Use the following alternatives only when `charge` is positive and that unconditional test fails.

1. The empty list leaves a free nine among sixteen.
2. An adjusted list with $x\ge.200$ gives $Mc$ and leaves a free eight.
3. For an adjusted list with $x<.200$, take fourteen outside the list. Use a free nine or the 119-row calculation below with $x_+=.200$.
4. For an unadjusted pair in the diameter comparison, take fifteen outside. The distance is above $C$, and the checker requires $p_-+C\ge.610$ on these boxes, so $x\le.390$. Use a free nine or the 283-row calculation below with $x_+=.390$.

### Counting internal rows

If a set of $n'$ columns contains no free nine, its internal rows have transversal number at least $d=n'-8$. Deleting unused columns leaves this number unchanged. At full support use the [internal inequalities](../free/pairs.md#1-scores-and-inputs) with the same local caps, shifts and [residue counts](../free/residues.md). In the score $q'|A|-p'$ take $q'=0,p'=-1$ on **nonempty** rows. Use the [free half through 2,084 rows](../free/balance.md) on the smaller odd grounds. The following entries are checked by [integer and rational calculations](../free/nine.py) with the [same numerators](../free/nine.txt).

| $n'$ | $d$ | Inequalities | Positive multipliers | Numerator over $10^{10}$ | Nonempty rows at least |
|---:|---:|---:|---:|---:|---:|
| 14 | 6 | 16,137 | 1,477 | 1,182,955,594,033 | 119 |
| 15 | 7 | 28,495 | 2,365 | 2,824,520,222,180 | 283 |

For fourteen columns with smaller support, $d\ge6$ forces support at least twelve. The counts for twelve and thirteen give at least 208 and 145 nonempty rows. For fifteen columns, $d\ge7$ forces support at least thirteen. The counts on thirteen and fourteen give at least 539 and 398. All four are in the [support table](../free/residues.md#1-support-and-deletion). Thus the displayed guarantees hold also on smaller support, for any strict counterexample of at most 2,084 rows containing the empty row.

## 3. A price that leaves the divergence available

Use this step only in cases 3 and 4 above. Write $\mathcal A$ for the nonempty rows internal to the chosen fourteen or fifteen columns. They avoid the prefix. They are ordinary, since the lists in question contain at least two distinct positive-weight columns. Indeed every mark contains all such columns except possibly its own. Set $R_A=m\pi_A$, $V_A=V(s(A))$. For $v\ge0$ use the identity
$$
 D(R_A,V_A)=D(R_A,e^{-v}V_A)+(1-e^{-v})V_A-vR_A .
$$
For $t'\ge0$ put
$$
 z=\inf_{0\le s\le1}\{(1-e^{-v})V(s)+g(s)+t'F(s)\}.
$$
The actual check uses a nonnegative lower bound on $z$. Replace $V_A$ by $e^{-v}V_A$ in the divergence on $\mathcal A$ only. After keeping that new divergence and dropping the ordinary slack on the other ordinary rows, the surplus still includes
$$
 |\mathcal A|z +t'L-t'Mh_+ x_+ - v M x_+^2 . \tag{2}
$$
In fact $\sum_{\mathcal A}F(s(A))\le mhx-L$ and $\sum_{\mathcal A}R_A\le mx^2$. The empty input has numerator $L$, and a union avoids $I$ precisely when both inputs avoid $I$. Use the following constants.

| Columns | Lower bound on $\#\mathcal A$ | $x_+$ | $v$ | $t'$ |
|---:|---:|---:|---:|---:|
| 14 | 119 | .200 | .55 | 1.25 |
| 15 | 283 | .390 | .50 | 1.40 |

Deduct (2) from the target. If necessary take eight free among fourteen outside $I$ and repeat the suffix estimate. In pricing ordinary pairs it is safe to use the smaller reference at **both** endpoints, by monotonicity of the pair gain below. The separate pair from the mark to the top keeps both original references. The input probabilities have not changed. No ordinary slack is available in this second calculation. See [`RetainedLoss.certificate`](../formal/Frankl/RetainedLoss.lean).

## 4. Merging in groups

We give the argument for simultaneous estimates, since the order of conditioning matters when a pair differs on two columns. Scale the output masses by $m$. Within a block partitioned into nonempty children write $R_j$ for the masses, $V_j>0$ for their current references, and $R=\sum R_j$. Write $\mathcal H((R_j))=R\log R-\sum R_j\log R_j$, with zero terms taken by continuity. If $0\le\eta<1$, set $p'=1/(1-\eta)$ and $B=\|(V_j)\|_{p'}$. Then
$$
 \sum_jD(R_j,V_j)+\eta\mathcal H((R_j))
 \ \ge\ \sum_j V_j-B+D(R,B). \tag{3}
$$
The difference is $(1-\eta)$ times the log-sum gap with second arguments $q_j=(V_j/B)^{p'}$. The identity also permits $\eta=0$, when the references add. For a two-child merge put $g_\eta(a,b)=a+b-\|(a,b)\|_{p'}$.

As in the [feedback argument](lift.md#3-keeping-all-other-contributions), a subset of the low positions needs to pay from its output entropy. Some middle positions may do so too. Call them active. Use the following rules.

* Delete the empty row from the output masses for these estimates. It was already charged separately. This can only decrease homogeneous conditional entropies. Every pair used below has two nonempty endpoints.
* Process groups **from the end of the reading order**. In each group first keep all inactive coordinates fixed and merge the active ones in any order with one common $\eta$ for that group. Then sum over its inactive coordinates with $\eta=0$ before the next group. At an active step use (3). Within that group the sum of the original active $b'$ bounds the joint output entropy on its active coordinates given all coordinates in earlier reading groups and all inactive coordinates of the group. This follows from the chain rule by adding the inactive conditions. It is exactly the conditional entropy required by the reordered active merges before removing the empty row. In particular, inactive coordinates are never summed prematurely within their own group.
* We use $M\ge m$ to pay the scaled conditional entropies. Each application of (3) preserves a full divergence for the next one. The last divergence is nonnegative.

Suppose that in one merge we want contributions from several pairs whose endpoints belong to the two children, one on each side. The pairs have disjoint endpoints in that direction. If all previous exponents were at most $\mu<1$, each child's reference dominates the $\ell^{1/(1-\mu)}$ norm of its selected leaf references. This follows recursively by monotonicity of finite norms, also for the steps with exponent zero. With shares $s_a>0$, $\sum_a s_a\le1$, Hölder gives the two bounds $\sum_a s_a^\mu V_{a,i}\le B_i$, $i=0,1$, for the child references. Thus
$$
 g_\eta(B_0,B_1)\ge\sum_a s_a^\mu g_\eta(V_{a,0},V_{a,1}). \tag{4}
$$
Indeed $g_\eta$ is homogeneous and superadditive by the triangle inequality, and nondecreasing in each argument by the same inequality. [The formal checks](../formal/Frankl/RetainedLoss.lean) use the supporting linear form for (4), proving the merge, share propagation and parallel-pair inequalities separately.

For uniform shares among $K$ pairs the factor is $K^{-\mu}$. Let $\psi_\mu$ interpolate this decreasing convex function linearly between positive integers. For a fixed pair, condition on $h$ earlier directions among $d-1$ others in a uniformly ordered group of $d$. Use inactive directions as dummies. Suppose among $e$ pairs at most $a$ can coincide initially in a pair of blocks. Then
$$
 \mathbb E[K\mid h]\le
 \min\big\{e,\ a\,2^h,\ a+(e-a)_+h/(d-1)\big\}. \tag{5}
$$
For $d=1$ omit the last fraction. Each other initial block pair that can ever join the chosen pair requires at least one particular other direction to precede it, an event of probability $h/(d-1)$. If the actual initial multiplicity is smaller than $a$, substituting $a$ only increases the bound. At most $2^h$ initial classes fit. Apply Jensen to $\psi_\mu$ and average over $h=0,\ldots,d-1$. This gives a common factor for the $e$ pairs. The random order serves only to average valid bounds on the same quantity.

## 5. Sixteen columns and a second group

Number the low directions $1,\ldots,r$ from the back. If all have at least nine edges, use nine in each, with $(d,e,a)=(r,9,1)$ in (5). Otherwise let $b$ be the first index with at most eight edges. Call this the pivot. Use one group $1,\ldots,b$ and a second $b+1,\ldots,r$, in that order in Section 4. The second group may be empty.

For $j<b$ use nine actual edges. In direction $b$ use all its edges, numbering five to eight. In both cases $d=b$ and $a=1$. After deleting the pivot, each direction $j>b$ has at least $t_0$ projected edges, where $t_0=11$ for five to seven pivot edges and $t_0=9$ for eight. This is the [double deletion bound](double.md).

### A lift with disjoint endpoints

Fix $j>b$. A projected edge has lower endpoint $A$ and upper $A+j$ omitting the pivot, where $A+j$ denotes adjoining $j$. If the lower endpoint lifts with $b$ and the upper only without $b$, union gives the upper with $b$ as well. Always choose a true $j$-edge if one exists. Otherwise the only lifts are $A$ and $A+j+b$. Both $A+b$ and $A+j$ are missing. The lower endpoint of such a diagonal cannot be the mark of $b$ or $j$ since these marks have true edges. It cannot be a different mark, since the upper endpoint would still miss the marked column. The same argument excludes other marks at the lower end of a true edge. Singletons and two-element rows are impossible, so even a diagonal avoids the empty row.

A diagonal lies inside one input history at $j$, since $b$ is read **after** $j$. Its score increment lies in $[w_j,2w_j]$ by the ordering of weights. In the output calculation $b$ has already been merged, even if it was inactive. Thus this pair qualifies in both calculations.

Keep five true edges including the mark and the four [covering bases](cover.md#4-weighted-consequence). If these project to $5-u$ distinct pairs, then $0\le u\le2$. Add $t_0-5+u$ projected pairs outside their images and lift them as above. Distinct images give disjoint endpoints and the original five pairs already have disjoint endpoints. We have $e=t_0+u$ pairs, with $d=r-b$ in (5). Once the first group is gone, an initial block pair of the second group contains at most $2^{b-1}$ distinct images, since only the $b-1$ first-group bits other than the pivot vary. Allow the $u$ repetitions in addition, so $a=2^{b-1}+u$. Take the minimum over the three possible $u$.

Another choice keeps three true edges with distinct images including the mark. Add $t_0-3$ other pairs. This gives $(d,e,a)=(r-b,t_0,2^{b-1})$. We use the larger of these two lower estimates. The [lift and collision proof](../formal/Frankl/LiftEdges.lean) verifies the selection and multiplicity arguments on families of sets.

### Prices in a weight cell

Use the [trial estimates](proof-zh.md#5-每个低熵位如何计入贡献) and the [capped input estimate](weighted.md#3-weighted-estimate-at-low-entropy). In (3) use $\eta=1/T$ for all active low merges, so $\mu=\eta$ suffices in (4). For a trial coefficient $\alpha$ and an averaged factor $d_*$ from (5), the ordinary price with lower score $s$ and increment $w$ is
$$
 \alpha_+\,\mathcal H(F(s),F(s+w))/h_+
 +d_*g_\eta(V(s),V(s+w))+g(s)/r .
$$
For the mark at $1-w_j$ use its own adjusted mark price in place of the last term. For a negative trial coefficient keep its loss once per position using the trial upper bound on $b$. For the extra pairs in the second group take the whole interval $w_j\le w\le2w_j$, restricted by $s+w\le1$. Test the cap with $\min(1,2w_{j,+})$ in this group. All selected ordinary lower endpoints are distinct within each direction. This justifies the $1/r$ share, including when the direct bound replaces the merge at some positions.

For each chosen set of at least five actual edges that includes the two covering bases $B,C$ and two common lower bases $A,L'$, use
$$
 s(B)+s(C)-\tfrac12(s(A)+s(L'))+\tfrac12\sigma\ge1-w_j.
$$
Add $\kappa s/2$ to two lower prices, subtract $\kappa s$ from two upper prices and add $\kappa(1-w_j)$. In sixteen columns take $\kappa=\min(.700,2t/r)$, so $t\sigma/r$ covers the loss. For exactly five edges at the pivot take $.800$ without spending degree slack by the [five-base diagram](bottom.md). Also test the unshifted sum.

## 6. Fifteen columns and the middle positions

For the low positions take fifteen true edges, including the mark. Apply (5) with $(d,e,a)=(r,15,1)$ and the prices in Section 5 without the shift. As usual no low-position factors are needed for $r=0$.

The following stronger middle-position estimate is used on some boxes. Fix a common coefficient $a$ in $\{1.2,1.3,\ldots,2.6\}$. Price $M\Delta+ab$ at each middle and high position, discarding the extra nonnegative term at low positions. The total increase is at most $a(H(X)-H_I)$. The [high-position recursion](advance.md#combining-the-bits) adds $a$ times the left endpoint of each entropy interval, and we use the [corrected upper bound](lift.md#1-an-exceptional-numerator) for $H(X)$.

### A lower bound $f$ for a middle position

Use the [scalar estimate](proof-zh.md#4-单列与揭示顺序) with no forced absence to get $\Delta\ge z b$ throughout one interval $[l,h]$ of width $.00025$ in $[0,.694]$. The direct lower bound is $(Mz+a)l$. When $l<.075$ also use $\eta_m=1/16$ and $\kappa\in\{0,.01,\ldots,.13\}$. Write $\bar\lambda=\phi(1-p_-)$. Then
$$
 M\Delta+ab\ \ge\
 M\eta_m b' + M\kappa b+
 \big[M((1-\eta_m)z-\eta_m\bar\lambda-\kappa)+a\big] b .
$$
Use the lower endpoint of the interval for the last term if its coefficient is nonnegative and the upper endpoint otherwise. Price fifteen true edges on the first two terms. Each gets
$$
 \frac{\kappa}{h_+}\mathcal H(F(s),F(s+w))
    +15^{-\mu}g_{\eta_m}(V(s),V(s+w)).
$$
Here $\mu=\max(\eta_m,1/T)$ for $r>0$ and $\mu=\eta_m$ otherwise. The input uses disjoint pairs in the same history. The output uses (3) and (4), with the middle group processed after the low group. At most fifteen of our pairs can contribute in one merge. Count the mark separately, adding the unused part of its mark price after the common mark allowance. Use no ordinary slack. The best valid choice on each interval, minimized over all intervals, gives $f$. If a position uses its direct estimate, leave it inactive. Otherwise retain its output entropy in the middle group.

### Returning the prefix credit

When $H_0=0$, deduct $aH(X)$ with no refund. For positive $H_0$ the stronger calculation is used only in $.380\le p_-\le p_+\le.445$, with $H_0\ge.930$. Each required nonempty prefix has a pair of distance at least $.200$, so $H_I\ge.930$ by the [four-vertex bound](weighted.md#1-which-prefix-to-use). For adjusted lists,
$$
 aH_I+M\cdot .00132(H_0-H_I)_+
 \ \ge\ a\cdot .930+\min(a,M\cdot .00132)(H_0-.930).
$$
At $H_0=.930$ the right side is valid even without adjustment. Use this right side for the refund with the following caps. Count $n-3-k$ middle positions. The empty list supplies three additional positions, so cap the refund at $3f$. For $H_0=1.500$ an unadjusted pair gives one additional position, so also cap at $f+.930a$. In cases with a shorter list the extra positions are counted only through these caps. The [earlier $.830$ calculation](weighted.md#2-accounting-for-the-middle-positions) and zero additional credit are also available.

## 7. Remaining choices and checks

On at least seventeen columns use the [weighted five-edge estimate](weighted.md#4-joint-output-entropy-and-the-five-edge-case), and select six, seven or eight true edges when the number is six, seven or at least eight, respectively. For those three choices use (5) with $d=r$, $a=1$, and the shift in Section 5 with $\kappa=\min(.800,2t/r)$. If a row is a base in $s$ directions, union closure gives a cube above it, hence at least $2^{s-1}$ true edges in each of those directions. Thus a row used in a direction with at most seven edges can be charged in at most three directions altogether. For these directions one may use ordinary slack divided by $\min(3,r)$, keeping the denominator $r$ for the others. In the calculation following (2) neither share is used.

For the high-position recursion, the ninth entries $(1000\kappa,1000\lambda',1000\gamma)$ in the notation of [the conditional output estimate](advance.md#conditional-output-entropy) are $(95,2550,139)$ for $1-p_+\ge.585$ and $(110,2550,145)$ otherwise. Use the adjustment $h_+/L$. All other scalar tests use the earlier tables. We keep the [mark optimization and entropy feedback](lift.md#3-keeping-all-other-contributions). In particular, the first pass is always completed when prices can be negative. For fixed dimension the [entropy comparison](lift.md#2-column-count-from-total-entropy) can be repeated with the tightened ceilings. For $n\ge17$ start from seventeen and use the initial ceilings to get a lower bound on $n$ and the extra-column adjustment. In the seven-position and eight-position calculations on sixteen columns, condition on the actual pivot case before applying feedback. Forcing one position to take its direct estimate does not change the actual number of edges or the two groups.

The [box generator](band.cjs) refines the 1,815-box cover of [`lift.cjs`](lift.cjs). In units of $.001$ split the $p$ ranges at 419 and 423 for original indices 1536 and 1594 respectively. In 1625 and 1735 split $p$ at 440 and 443 and $W$ at 211. Raise the lower $W$ endpoint only by the rounded-down Jensen bound $W\ge p^2$. Each dimension range has 1,827 boxes. The [extra parameters](band.json) include five [signed comparisons](band-triples.txt) with $H_0=1.650$ and $c=.003$. They use the same directed comparison routine as the earlier signed tests.

| Columns | Direct | Seven-position cases | Eight-position cases | Nine-position cases |
|---|---:|---:|---:|---:|
| 15 | 520 | 10,456 | — | — |
| 16 | 525 | 83,264 | 53,217 | — |
| 17 or more | 532 | — | 14,940 | 3,660 |

The figures include checks under alternative hypotheses. On sixteen columns the number per schedule is $\sum_{r=0}^k(1+2r)=(k+1)^2$. There are also 656 all-zero checks on thirteen columns. The 14,940 cases for at least seventeen columns comprise 8,361 unconditional, 3,294 with prefix credit and $3,276+9$ with the modified reference. Seven more applications of (2) close directly. All required inequalities are strict. The [transcript](band-suffix.txt) uses units of $10^{-11}$ and caps some reported margins.

Consequently (1) fails in every case. The next possible odd size is 731. The [deletion down to $2c_3+1$ rows](proof-zh.md#7-结论与度数) for third-largest degree $c_3$ among distinct columns gives $c_3\ge365$.

**Verification scope.** [LiftEdges](../formal/Frankl/LiftEdges.lean) and [RetainedLoss](../formal/Frankl/RetainedLoss.lean) cover specific arguments in Sections 3–6. The [reproduction instructions](verification.md#extension-to-731) identify the numerical inputs, an independent audit of the row functions and targets, and two implementations of the affine minima. The correspondence of the code to the proof, the finite comparisons and the entire deduction of the theorem have not been verified end to end in Lean.
