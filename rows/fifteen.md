# A 653-member bound without a fifteen-point exclusion theorem

[Preprint · Hexagon 2612.10096v1](https://hexagonmath.org/2612.10096v1) · [PDF](../docs/frankl-653-v1.pdf) · [BibTeX](../docs/frankl-653-v1.bib) · [RIS](../docs/frankl-653-v1.ris)

**AI research draft without independent human peer review.** [中文证明](fifteen-zh.md) · [Reproduction](verification.md#the-fifteen-column-interval) · [Row and triple checks](fifteen.cjs) · [Suffix checks](suffix.cpp) · [Lean lemmas](../formal/Frankl/FeedbackEntropy.lean)

**Theorem.** In a finite union-closed family with nonempty union, if all degrees are strictly below half the family size then there are at least **653 members** and at least three distinct nonzero incidence columns of degree at least **326**.

A [later proof of 685](seventh.md) uses [seven edges on fifteen columns](stopped.md) to avoid the fifteen-point exclusion.

This gives another route to the [weighted bound](weighted.md). The calculation on fifteen columns only needs to exclude minimum counterexamples through size 651. It leaves larger cases on that ground open. Our [701-member argument](lift.md) still invokes Long's conditional fifteen-point proof. The unrestricted conjecture remains open.

## 1. Order of the argument

Assume there is a strict counterexample of size at most 652. First minimize the number $m$ of rows, then the number $n$ of columns. By [minimality](README.md) include the empty row, merge duplicate columns and take $m$ odd with $2n+1\le m$. The arguments [through thirteen](small.md) and [through fourteen](fourteen.md) give $n\ge15$. Those two arguments use minimality within their own ground-size ranges. Here we always use the global minimum, so the [direction lemma](directions-zh.md) applies.

| Columns | Odd sizes excluded | Inequalities and computation |
|---|---|---|
| 15 | 31 through 559, 561 through 599 | [Range checks](range.md), stages 0 and 1 |
| At least 16 | 33 through 617, 619 through 639 | The same, stages 2 and 3 |
| At least 16 | 641 through 651 | [Weighted suffix](weighted.md) |
| 15 | 601 through 651 | Sections 2 to 4 below |

The third line uses the estimates for $n\ge16$ only in that case. No blanket assumption of $n\ge16$ is needed. Likewise we take the inequalities and parameters from the [empty-row adjustment](lift.md) and the [zero-event argument](eighth.md). None of the four lines takes the 653-, 685- or 701-member conclusion as a premise. Some numerical parameters came from [Long's packages](upstream.md). The [verification guide](verification.md) describes direct checks of the inequalities needed here.

## 2. Choosing six or seven final positions

Fix $n=15$ and $601=m_0\le m\le M=651$. Use the [row functions](README.md) with numerator $L=1.46$ on the empty row and $F(s)=\exp(-1.78s-3.27s^2)$ on each other row. Let $X,Y$ be independent inputs, $Z=X\cup Y$ the output, $p$ the marginal on a positive-weight column, $h$ the average numerator and $W$ the second moment of the score under the input distribution. Charge the marks and power terms for exactly 15 columns, with zero further dimension credit. Apply [correction (2)](lift.md) in forming the target $T_*$.

Choose a prefix $I$ maximizing the adjusted gain $G_I^*$ over the permitted lists of at most three columns. Let $x=\Pr(X_I=0)$. The target inequality is [equation (3)](lift.md). When $T_*<0$, nonnegativity of all remaining terms gives the contradiction. Otherwise the [free-set theorem](../free/README.md) gives six free positions among any twelve columns and seven among any thirteen. Choose them outside the prefix. The zero history at any such final position can only come from the empty row.

* A box requiring only six positions uses twelve columns outside the prefix. Discard any possible extra $Mc$.
* In modes 0 and 1 there are at most two distinct prefix columns, so take seven free positions. In boxes testing both lengths, also use seven when the maximizing list is empty or an unadjusted pair.
* For an [adjusted triple](eighth.md), if $x\ge.200$, take six positions at target $T_*-Mc$. If $x<.200$, select twelve columns outside the prefix. Take seven free positions at target $T_*$ if possible. Otherwise there are [at least 186 internal rows](../free/trace.md), including the empty row.

In the last case the prefix contains at least two distinct positive-weight columns, so the nonempty internal rows exclude the marks and the top. By the [zero-event estimate](eighth.md), if $0\le b_*\le V(s)+g(s)+t'F(s)$ throughout the score interval and $v,t'\ge0$, then
$$
 M(R_*+D_J)\ \ge\
 (1-e^{-v})\{185b_*-t'(.200Mh_+-L)\}-.040Mv .
$$
The right side alone can be made strictly larger than $T_*$ in every box requiring the test. No simultaneous suffix charge is made in this case.

Use $15-3-k$ middle positions for $k=6,7$. Empty lists and unadjusted pairs leave extra middle positions for the [compensation tests](weighted.md) with $a=.830\le .00132M$. Count 15 marks. A repeated column in a list consumes only one position.

## 3. Testing total entropy again

Select the low positions backwards. The thresholds are $.038,.037,.036,.035,.032,.027$ for six and $.037,.037,.037,.036,.035,.032,.026$ for seven. Retain the order. Write $r$ for the number of low positions and $b_j$ for their conditional entropies. Put
$$
 H_-=\log(m_0h_-)+1.78p_-+3.27W_--\frac{L\log L}{m_0h_-},
 \qquad C=h_2(p_+).
$$
Since $p_+\le1/2$, each of the other $15-r$ positions has marginal entropy at most $C$. Whenever $b_j\le y_j$ hold simultaneously, the chain rule gives
$$
 H_-\le H(X)\le(15-r)C+\sum_{j=1}^r y_j .\tag{1}
$$
Initially take $y_j=\theta_j$, the original thresholds.

Fix one output fraction and one interval for the total weight of the low positions. Use the [individual ceiling argument](lift.md). Let $B$ be the branch target, $A$ the separate fixed lower bound and $z_i$ the simultaneous individual lower bounds. Suppose the total available is at most $B$. Using the direct expression $D_j$ at position $j$ gives
$$
 D_j\le B-A-\sum_i z_i+z_j .
$$
On a cell containing the actual weight, if $v_j+Ms_jb_j\le D_j$ and $s_j>0$, then
$$
 b_j\le\min\left(y_j,\frac{B-A-\sum_i z_i+z_j-v_j}{Ms_j}\right).
$$
Take the maximum over surviving cells and round upwards to replace $y_j$. All updates use the same supposition, so previously established bounds still hold together. If no cell survives, the branch is already impossible. The $z_i$ can still be updated as in the original argument. Complete the first pass in full. On later passes stop early only if the sum already exceeds the target.

**Retest (1) after every completed pass.** If the new right side is strictly below $H_-$ the supposition fails. The program returns the positive difference $H_--(15-r)C-\sum_j y_j$ as an excess for this test. Only the sign is used. This difference is never added to a payment estimate. All intervals of total weight have to pass for the chosen method, possibly for different reasons.

## 4. Calculation and conclusion

Start with the [1,815 boxes](lift.cjs) and use the following prefix deductions in twelve boxes. Box and comparison indices start at zero. Take $H_0=1.500$ for comparison 7 and $1.650$ for the other listed comparisons. For boxes 284 and 401 check the parent, mean interval and quadratic coefficient under the established extension rule. Comparisons 134, 135, 143 and 150 reuse earlier parameters. Check the other eight by [exact division](fifteen-exact.txt) and [split products](fifteen-split.txt).

| Box | Comparison | Applied row | $10^6 c$ |
|---:|---:|---:|---:|
| 199 | 20 | 20 | 1,400 |
| 215 | 105 | 105 | 1,300 |
| 248 | 150 | 150 | 1,100 |
| 253 | 143 | 143 | 1,100 |
| 263 | 121 | 121 | 1,400 |
| 284 | 134 | 315 | 1,250 |
| 290 | 95 | 95 | 1,700 |
| 293 | 122 | 122 | 1,400 |
| 312 | 151 | 151 | 1,300 |
| 401 | 135 | 325 | 2,430 |
| 413 | 96 | 96 | 1,600 |
| 798 | 7 | 7 | 1,900 |

In the [transcript](fifteen-suffix.txt), 579 boxes pass directly, 554 use six only, 8 use seven only and 674 use both lengths. In the last group 7 targets for length six are already strictly negative. This gives
$$
 554\cdot7 + 8\cdot8 + 674\cdot8+667\cdot7 = 14003
$$
low-count tests. Initial total entropy suffices for 682 tests. Of the 212 that reach the individual ceiling methods, 76 use the updated (1) on at least one interval of total weight. There are 674 separate zero-event tests. The [rational audit](fifteen-audit.txt) checks the empty-row adjustments and entropy floors for all 1,815 boxes.

This excludes the last 26 odd sizes for fifteen columns. The entire table in Section 1 is now excluded, giving at least 653 members in any strict counterexample. By the [deletion argument for the third-largest degree](proof-zh.md#7-结论与度数), $2c_3+1\ge653$, so $c_3\ge326$.

**Scope.** [FeedbackEntropy](../formal/Frankl/FeedbackEntropy.lean) checks the single-step and finite iterations under joint and local hypotheses, the entropy test and the combination of branches and ranges. The full combinatorial and entropy derivations, the correspondence of the numerical checks to their mathematical hypotheses and the complete proof still require independent verification.
