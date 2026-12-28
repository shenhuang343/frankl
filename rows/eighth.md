# A conditional lower bound of 685 members via the all-zero event

**AI research draft without independent human peer review.** [中文](eighth-zh.md) · [Parameters](eighth.json) · [Triple checks](eighth.cjs) · [Suffix checks](suffix.cpp) · [Reproduction](verification.md#extension-to-685)

**Conditional theorem.** Assume the [fourteen-point theorem and the conditional exclusion on fifteen points](range.md), including their local inputs. A finite union-closed family with nonempty union and every degree strictly below half its size has at least **685 members**. At least three distinct nonzero incidence columns then each have degree at least **342**. The general conjecture remains open.

By the [653-member result](weighted.md), the [minimal counterexample reduction](proof-zh.md) and the above inputs, a smallest counterexample with at most 684 members may be taken to contain the empty set and to have
$$
 653\le m\le M=683,\qquad m\text{ odd},\qquad n\ge16.
$$
Minimize the number of distinct rows first and the number of columns second. All columns are distinct and nonzero. Use natural logarithms throughout.

A [later proof of 685](seventh.md) uses [seven edges on fifteen columns](stopped.md) to avoid the fifteen-point exclusion.

## 1. Two mass bounds for the all-zero event

Use the [row inequality](proof-zh.md) with weights supported on inclusion-maximal columns. For a row $A$ with score $s=s(A)$ write $F(s)=\exp(-1.78s-3.27s^2)$. Take independent inputs $X,Y$ with law $\nu(A)=F(s)/(mh)$ and write $\pi$ for the law of $Z=X\cup Y$. All positive-weight columns have input probability $p$. Write $q=1-p$, $W=\mathbb E_\nu s^2$. For a prefix list $I$ of at most three columns put
$$
 H_I=H(X_I),\qquad \lambda=\phi q,\qquad G_I=H(Z_I)-\lambda H_I,\qquad x=\Pr(X_I=0).
$$
Write $G$ for the gain on the full list. Independence gives $\Pr(Z_I=0)=x^2$.

Suppose $I$ contains at least two distinct positive-weight columns. Choose a set $L$ of other columns. Suppose at least $N$ rows are contained in $L$, counting the empty row. Write $\mathcal A$ for the nonempty ones. Each mark $M_j$ contains all positive-weight columns except possibly $j$. Hence $\mathcal A$ omits every mark and also the top row. Each of its rows supplies the ordinary slack $g(s)=c_0-J(s)\ge0$. For $x\le x_+$,
$$
 \sum_{A\in\mathcal A} F(s(A))\le Mh_+x_+-1,\qquad
 \sum_{A\in\mathcal A} m\pi_A\le Mx_+^2 .
$$
The first estimate removes the input mass of the empty set. The second uses none of its divergence.

For $v,t'\ge0$ choose $0\le b_*\le\min_s(V(s)+g(s)+t'F(s))$, where $V=e^P$ is the reference value. Write $D(a,b)=a\log(a/b)-a+b$. Its supporting line at $a=e^{-v}b$ gives
$$
 D(m\pi_A,V)+g\ge(1-e^{-v})(V+g)-vm\pi_A
 \ge(1-e^{-v})(b_*-t'F)-vm\pi_A.
$$
Write $R_*$ for the sum of $D(\pi_A,V/m)$ over all nonempty rows. The total slack $mD_J$ also includes the marks and the degree term. The unused terms are nonnegative, so
$$
 M(R_*+D_J)\ge m(R_*+D_J)\ge
 (1-e^{-v})\{(N-1)b_*-t'(Mh_+x_+-1)\}-vMx_+^2 .\tag{1}
$$

A free set contains no nonempty row. If $L$ contains no free eight, the [internal counts](../free/trace.md) supply the following lower bounds. The size hypothesis of at most 900 rows holds here.

| $\lvert L\rvert$ | $N$ | $x_+$ used in this argument |
|---:|---:|---:|
| 13 | 126 | .200 |
| 14 | 364 | .420 |

For an earlier use of internal counts see [Long's argument on twelve columns](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601/count.md). The two bounds used here come from the deletion certificates in this repository.

`Cell.zeros` uses a score mesh of denominator 200, $t'=.25,.50,\ldots,12$ and $v=.1,.2,\ldots,3$. Use the lower bound on $V$ with the curvature correction, `mj` minus the local upper bound on `J` for $g$, and the lower input density times $h_+$ for $F$. A single successful pair of parameters suffices. Whenever (1) is used, it pays the whole target. No suffix estimate is added to it.

## 2. Which prefix requires an eighth free column?

Use the [three-column comparison](triples-zh.md) with the following adjustment, building on the [prefix correction](weighted.md). The empty list is always available with value zero. For the designated triples set
$$
 G_I^*=G_I-d(H_0-H_I)_+-c\,\mathbf1_{\{x\ge.200\}},\qquad d=.00132 .\tag{2}
$$
Here $c>0$ is local to a comparison, separate from the row constant. The diameter deletion argument uses the unadjusted value $G_I$ on pairs and $H_0=1.500$ on triples. The signed comparisons use $H_0=1.650$ on every triple, including repetitions. Only lists with a longest distance above $C$ need to be considered. For the diameter test all three distances must be above $C$ on the tested triples. Thus each nonempty candidate contains at least two distinct positive-weight columns.

Choose a list maximizing $G_I^*$ before ordering any remaining coordinates. In the signed pointwise test we can use $\max(0,G_I^*)$ because the empty list is available and the left side is nonincreasing in the nonnegative budget. Use the earlier bound on the input entropy tangent to handle the first deduction. With distances $d_1,d_2,d_3$ and triple intersection probability $y$ we have
$$
 x=1-d_1-d_2-d_3-y.
$$
Deduct the full $c$ in the affine lower bound whenever the box upper bound on $x$ reaches $.200$, including equality. To use a wider range of the mean, first certify the parent comparison and then decrease the quadratic coefficient by the [extension rule](triples-zh.md). These steps use the same upper bound $\max_I G_I^*$.

Let $T_*$ be the target returned by `env`. This is an upper bound on $-M$ times the part of the row inequality already bounded from below. We need
$$
 M\{G-G_I+R_*+D_J+(G_I-G_I^*)\}>T_* .\tag{3}
$$
When $T_*<0$ this is immediate. One can always use [seven free positions](../free/README.md) for the full target. For the stronger test use the following alternatives.

1. For an empty prefix choose a free eight among any 16 columns.
2. For an unadjusted pair, $p\ge.380$ and its distance $D>C\ge.200$, so $x=q-D\le.420$. Choose 14 columns outside the pair. Use a free eight or conclude by (1).
3. For a triple with $x<.200$ choose 13 columns outside the prefix. Use a free eight or conclude by (1).
4. For a triple with $x\ge.200$ choose seven free columns. The last term in (3) already supplies $Mc$, so run the [previous suffix test](weighted.md) at target $T_*-Mc$.

For positive `charge` the checker verifies the full eight-position target, the reduced seven-position target and (1) on 13 columns. If an unadjusted pair is allowed it also checks (1) on 14 columns. When $T_*<9$ the checker can forgo the improvement and use seven positions alone. A `charge` of $-1$ always uses seven positions for the full target.

## 3. Two special cases without new triple tests

**Mode 1.** Index 1206 has zero `charge`. Use the [triangle-free second-moment correction](advance.md). For diameter $D\le.230$ use the empty prefix, since the pair gain and moment correction can both be set to zero on that grid segment. Otherwise use a diameter pair. The checker verifies $.380\le p\le.445$, so $x\le.420$ and $H_I\ge.930$. This branch needs eight positions or (1).

**Mode 0.** At indices 1746 and 1752, $p\ge.476$ and $B\le10$. Write $T$ for a random distance between two independent weight samples, $\mu=p-W$. For $D\le.465$ use $\mathbb E T^2\le.465\mu$. Otherwise select a diameter pair. The input diagonal mass is $1-2D\le.070$. Each output off-diagonal cell has mass $y=q^2-(q-D)^2$. Since $1/2\le q\le.524$ and $.465\le D\le1/2$, we have $.490\le2y\le.550$. Grouping the diagonal and off-diagonal cells gives
$$
 H_I\le h_2(.070)+\log2<.948,\qquad
 H(Z_I)\ge h_2(2y)+2y\log2>.688+.490\cdot.693.
$$
As $\lambda<.848$, this gives $G_I>.0875\ge B\mu(D-.465)$ using $\mu\le p(1-p)\le1/4$. By $\mathbb E T^2\le D\mu$, we can use $.465$ in place of $p_+$ in the crude price in both cases. The program subtracts a downward approximation of
$$
 MB(p_+-.465)(p_--W_+)
$$
from the previous target. Both boxes are then excluded directly.

## 4. Suffix estimates and finite checks

Use the [previous thresholds](weighted.md) for seven positions. For eight use
$$
 (.036,.035,.034,.033,.032,.031,.030,.026).
$$
Once the suffix length $k$ is fixed, choose the lightest qualifying position at each step from the end. The method used to bound the sum may depend on the resulting low count $r$. The eighth line of the [high-entropy recursion](advance.md) uses $(115,2550,165)$ for $Q=1-p_+\ge.585$ and $(135,2550,162)$ otherwise, in thousandths. Its local tests include all integers $2\le t\le2^8$.

Use $16-3-k$ middle positions in the [prefix argument](weighted.md). The entropy coefficient $a$ is zero or $.830$ and $Md\ge a$. For (2),
$$
 M(G_I-G_I^*)\ge a(H_0-H_I)+Mc\,\mathbf1_{\{x\ge.200\}} .
$$
If three extra middle positions cannot supply $aH_0$ for an empty prefix, use zero coefficient. For an unadjusted pair under the small-support comparison, if one extra middle position cannot supply $a(1.500-.930)$, lower $H_0$ to $.930$ for this estimate. Retain the weighted entropy bound, mergers of complete edges, mark accounting and total weight partition from the previous stage. The two additional methods 6 and 7 use mesh denominator 500, $T=9$ and the same weight partition, with $\lambda_*$ for $r=4,5,6,\ge7$ respectively
$$
 (.400,.650,.950,1.350),\qquad (.500,.700,1.100,1.550).
$$
Use zero below four. All methods use the price for $r=7$ also at $r=8$.

`eighth.json` selects 574 original indices. The other boxes use the [653-member rules](weighted.md) over the new range of sizes. Start with 1,797 boxes, keeping the subdivision of index 368 into five. Split 1558 into three and 1603 into two. At these last two indices and at 1521 raise the lower endpoint of $W$ using $W\ge p^2$, rounding down to a multiple of $.001$. `casesAt` checks these intervals. New comparisons used in the range 604 through 631 are supplied in `rates`. At index 10 decrease both endpoint values of $a(p)$ by $.00050$. For 13 and 14 use the [earlier amendments](advance.md) and for the rest use original rows. Recheck every required comparison under (2), including the parents used before extending a mean interval.

The [triple transcript](eighth-exact.txt) has 59 tests. Its columns are index, $1000H_0$, $10^6c$, nodes visited and maximum depth. The [suffix transcript](eighth-suffix.txt) covers 1,804 boxes. There are 539 direct exclusions, 747 seven-only boxes, one mode 1 box using eight, and 517 boxes using both lengths. Twelve of the latter include the unadjusted pair option. This gives $1+517+12=530$ all-zero checks and
$$
 747\cdot8+9+517\cdot(8+9)=14774
$$
suffix checks, all strict. Parity excludes all sizes through 684. The [third-degree deletion argument](proof-zh.md) gives $2c_3+1\ge685$, hence $c_3\ge342$.

**Verification scope.** Selected proofs in Lean cover [the all-zero event](../formal/Frankl/ZeroEvent.lean), [the internal-row bound](../formal/Frankl/ZeroTrace.lean), [extreme distances and prefix adjustments](../formal/Frankl/ZeroPrefix.lean). The three numerical log bounds for the extreme pair are checked separately by the program. The combinatorial counting certificates, row estimates, interval arithmetic, and the complete implication from the stated hypotheses still require independent review. See [reproduction](verification.md#extension-to-685) for shared dependencies.
