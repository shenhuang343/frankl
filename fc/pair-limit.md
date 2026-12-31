# How many prescribed rows above a pair can fail?

**AI research draft without independent human peer review.** [中文](pair-limit-zh.md) · [Necessary tests](../formal/Frankl/PairDualEquivalence.lean) · [Construction](../formal/Frankl/PairObstructions.lean) · [Limit](../formal/Frankl/PairLargest.lean) · [Checks](verification.md#the-fixed-pair-limits)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-fixed-pair.html) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1) · [PDF](../docs/fc-fixed-pair-v1.pdf)

Let $V=W\sqcup\{p,q\}$, $p\ne q$, $n=|V|$. We count the internal unions of a prescription $P$ that contain both $p,q$, deleting the pair after taking the unions. Denote the resulting family by $A\subseteq 2^W$. A failure means there is a finite union-closed extension of $P$ in which **each element of $V$ occurs in fewer than half the rows**. The extension may use arbitrarily many further elements. A failure of this kind does not disprove Frankl's conjecture.

**Results.** There is an explicit number $L$ with
$$
 0.844744041715625600724382725848<L<0.844744041715625600724382725849.
$$
For **every** $n\ge5$ there is a failure with exactly $\lfloor L2^{n-2}\rfloor$ rows above the pair. Together with [the upper bound](pair-433.md) this gives sharp counts through twelve marks.

| Marks $n$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| Largest failure | 6 | 13 | 27 | 54 | 108 | 216 | 432 | 865 |
| Least sufficient count | 7 | 14 | 28 | 55 | 109 | 217 | 433 | 866 |

The largest possible failure fraction $|A|/2^{n-2}$ is nondecreasing in $n$. Its limit $R$ satisfies
$$
 L\le R\le433/512,\qquad 0\le R-L<0.0009591 .
$$
The [sharp threshold proof](pair-optimum.md) gives $R=L$ and exact counts for every dimension.

## 1. A smaller weight criterion

First prescribe exactly $P_A=\{X\cup\{p,q\}:X\in A\}$ with arbitrary $A$ on $W$. For an increasing family $D$ on a cube, write $u=1-\Pr(D)$ and
$$
 d_j=\Pr(D,j\in X)-\Pr(D,j\notin X),\qquad s(D)=\sum_j d_j,\qquad C_w(D)=\sum_j w_j d_j.
$$
All probabilities are uniform. In an auxiliary test at $i$ use the cube on $W\setminus\{i\}$ and write $A_{i1}=\{X\setminus\{i\}:i\in X\in A\}$.

If $P_A$ is Frankl-complete on $V$, then there are nonnegative weights on $W$ satisfying
$$
 \begin{aligned}
 C_w(D)&\ge75u &&(D\supseteq A\text{ increasing}),\\
 (3+t)w_i&\le75(1-t)+C_w(E)
 &&(E\supseteq A_{i1}\text{ increasing},\ t=1-\Pr(E)).
 \end{aligned} \tag{1}
$$
Conversely, these tests suffice if all the auxiliary missing fractions $t$ are at most $1/3$. This holds in particular when $|A|\ge(5/6)2^{|W|}$, since each upper section then misses at most a third.

**Proof.** Take a [single-face certificate](README.md#1-the-criterion) for $P_A$ with weights $f$ of total mass one. Put $F=f_p+f_q$. In the test at $p$, take the whole lower face and, in the upper face, require $q$ and membership in $D$ on $W$. Its score inequality is $(1+u)f_p\le(1-u)f_q+C_f(D)$. Adding the test with $p,q$ exchanged gives $Fu\le C_f(D)$. In the test at $i$ take the whole lower face and require both $p,q$ and membership in $E$ on the upper face. This gives $(3+t)f_i\le F(1-t)+C_f(E)$. Taking $E$ full shows $3f_i\le F$ for every $i\in W$, so $F>0$. Set $w_i=75 f_i/F$.

In the reverse direction take weights $270$ at $p,q$ and $\max(135,540w_i/75)$ at $i\in W$. Since $w_i\le25$ they are at most 180 on $W$. The right sides involving directional sums can only increase under the lower cutoff. If the cutoff raises the tested coordinate, use $s(E)\ge2t$ to obtain
$$
 (3+t)135\le540(1-t)+135s(E)\qquad (t\le1/3).
$$
The [two sufficient tests](pair-density.md#1-two-inequalities-on-the-smaller-cube) now apply. This proves the equivalence under the stated bound.

[Single-face substitutions](../formal/Frankl/PairFixedCosts.lean) · [Necessity](../formal/Frankl/PairDualCuts.lean) · [Rescaling](../formal/Frankl/PairDualScale.lean) · [Sufficiency](../formal/Frankl/PairDualEquivalence.lean)

## 2. A triple forces three weights

Suppose every row of $A$ meets $J\cup\{i\}$ where $J=\{j,k\}$ and $i,j,k$ are distinct. In the first test take the family of all sets meeting this triple. Its missing fraction is $1/8$, its three corresponding $d$ values are $1/8$ each and the others vanish. Hence $w_i+w_j+w_k\ge75$. All three weights are exactly 25.

For a direction $\ell$ outside the triple use the family meeting the same triple in its auxiliary test. Then $(3+1/8)w_\ell\le75(7/8)+75/8$, so $w_\ell\le24$. At $i$ we have therefore proved the necessary condition
$$
 100t\le24s(E)+d_j(E)+d_k(E) \tag{2}
$$
for every increasing $E\supseteq A_{i1}$. This argument uses only necessity in (1).

[Triple calculation](../formal/Frankl/PairTripleWeights.lean) · [Obstruction](../formal/Frankl/PairNeeded.lean)

## 3. Failures on a binary segment

Let $d=n-3\ge2$ and label $W\setminus\{i\}$ by the bit positions $0,\ldots,d-1$ with $j,k$ the two least significant positions. For $0\le b\le2^d$ take
$$
 \begin{aligned}
 A_{i0}&=\{X:X\cap J\ne\varnothing\},\\
 A_{i1}&=E=\{X:\textstyle\sum_{\ell\in X}2^\ell\ge b\}.
 \end{aligned}
$$
Both sections are increasing. Unions involving an upper row stay in the upper section, so $A$ is union-closed. Prescribe $P_A$ and the empty set. There are exactly $7\cdot 2^{d-2}-b$ internal unions above the pair. Adding the empty row preserves failure, since it can be added to a witnessing extension.

Define $F(b)$ as the sum of the numbers of one-bits of $0,\ldots,b-1$ and $\Phi_d(b)=db-2F(b)$. Here $2^ds(E)=\Phi_d(b)$ by summing the zero-minus-one imbalances in the missing initial segment. Complete periods of bit $\ell$ cancel, giving $2^dd_\ell(E)\le2^\ell$. Thus (2) implies $100b\le24\Phi_d(b)+3$. Whenever
$$
 G_d(b)=25b-6\Phi_d(b)>0, \tag{3}
$$
the integer $4G_d(b)$ is at least 4, contradicting (2). In particular $d=9,b=31$ gives $\Phi_9(31)=129$ and $G_9(31)=1$, enough by one unit in the unscaled test $100b\le24\Phi_d(b)+3$.

[Union closure](../formal/Frankl/PairChoiceRows.lean) · [Two low bits](../formal/Frankl/PairSegmentCost.lean) · [All dimensions](../formal/Frankl/PairObstructions.lean) · [Exact counts through twelve](../formal/Frankl/PairExactTwelve.lean)

## 4. Computing the first strict point

Let $b_d$ be the least $b$ with $G_d(b)>0$, which exists since $G_d(2^d)>0$. Grouping even and odd integers in $F$ gives
$$
 G_{d+1}(2b)=2G_d(b),\qquad
 G_{d+1}(2b+1)=G_d(b)+G_d(b+1)-6 .
$$
Put $p_d=G_d(b_d)>0$ and $q_d=G_d(b_d-1)\le0$. Start at $(b_0,p_0,q_0)=(1,25,0)$. With $z=p_d+q_d-6$ take
$$
 (b_{d+1},p_{d+1},q_{d+1})=
 \begin{cases}
  (2b_d-1,z,2q_d)&z>0,\\
  (2b_d,2p_d,z)&z\le0 .
 \end{cases}
$$
All earlier points are nonpositive by the two identities, including every odd point between two nonpositive neighbors. No monotonicity of $G_d$ is required.

The intervals
$$
 [L_d,H_d]=\left[\frac78-\frac{b_d}{2^{d+1}},\ \frac78-\frac{b_d-1}{2^{d+1}}\right]
$$
are nested with length $2^{-d-1}$. Define $L$ to be their common point. It is strictly inside every interval. Otherwise from some step on one endpoint would stay fixed forever. With the upper endpoint fixed, $p$ decreases by at least six each step, impossible. With the lower endpoint fixed, $p$ doubles and $q$ changes by $p-6$ each step, eventually becoming positive. This too is impossible.

Consequently $7\cdot2^{d-2}-b_d=\lfloor L2^{d+1}\rfloor$ for all $d\ge2$. The thirty decimal places above follow from the interval at $d=128$. The exact lower numerator with denominator $2^{129}$ is $574903003914706116764186660732578768276$.

[First point](../formal/Frankl/PairGridGreedy.lean) · [Nested intervals](../formal/Frankl/PairBinaryLimit.lean) · [Strict endpoints](../formal/Frankl/PairGridStrict.lean) · [Rounding and digits](../formal/Frankl/PairLimitDigits.lean)

## 5. The extremal limit

Let $M_m$ be the largest possible number of internal unions above the pair in a failure with $m=|W|$. The number lies between zero and $2^m$. Zero is possible using just the empty row. Restricting to prescriptions $P_A$ with $A$ union-closed gives the same maximum. Indeed, given a failure, take all internal unions above the pair and discard every other prescription. The same extension witnesses failure, and this face is already closed under union.

Any such failure can be doubled by admitting both values of a new mark on every prescribed pair row. To see this, suppose the larger prescription had a certificate. It must assign positive total weight to the old marks. Otherwise the family consisting of the empty set and all rows meeting the old marks has negative score. Testing products of old test families with the two choices on the new mark would then give a certificate on the old marks, a contradiction.

Thus $M_{m+1}\ge2M_m$ and the bounded sequence $M_m/2^m$ increases to its supremum $R$. A fraction above $R$ guarantees completeness. For every $c<R$ and every sufficiently large $m$ some failure has fraction greater than $c$. The construction in Section 4 gives $R\ge L$, and [433/512](pair-433.md) gives the other bound.

[Reduction](../formal/Frankl/PairLimitClass.lean) · [Product](../formal/Frankl/PairLimitProduct.lean) · [Limit of the maxima](../formal/Frankl/PairLargest.lean) · [Independent script](check_pair_limit.py) · [Output](check_pair_limit.txt)
