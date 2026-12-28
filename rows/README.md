# A conditional 619-member lower bound

[From 701 to 731 by lifting pairs and retaining divergence](band.md) · [中文证明](band-zh.md) · [Checks](verification.md#extension-to-731)

[Matching holes to new incidences](matching.md) · [局部配对定理](matching-zh.md) · [Lean](../formal/Frankl/LabelExtension.lean) · [Checks](verification.md#labelled-matchings)

[From 653 to 701 in one interval on fifteen columns](bridge.md) · [十五列只算一个区间](bridge-zh.md) · [Checks](verification.md#one-interval-on-fifteen-columns)

[Deleting any two columns on sixteen points](double.md) · [中文证明](double-zh.md) · [Checks](verification.md#two-deleted-columns)

[701 without the fifteen-point theorem](ten.md) · [Fifteen edges](orders.md) · [Rank tails](boolean.md) · [Checks](verification.md#rank-tails-and-fifteen-edges)

[A 653-member proof avoiding the fifteen-point theorem](fifteen.md) · [中文证明](fifteen-zh.md) · [Proof through fourteen points](fourteen.md) · [十四点的另一证明](fourteen-zh.md) · [Extension to 701](lift.md) · [中文证明](lift-zh.md) · [Extension to 685](eighth.md) · [中文证明](eighth-zh.md) · [Extension to 653](weighted.md) · [From the fourteen-point theorem to 641](range.md) · [Increment to 641](advance.md) · [中文增量证明](advance-zh.md) · [Certificate output](advanced.txt)

**AI research draft without independent human peer review.** [Full proof in Chinese](proof-zh.md) · [Verification details](verification.md) · [Checker](check.cjs) · [Run output](checked.txt)

**Statement.** Assume the external results specified below. Let $\mathcal F$ be a finite union-closed family of distinct finite sets with nonempty union. If every element occurs in strictly fewer than half the members, then $|\mathcal F|\ge619$. Also the third-largest degree among its distinct nonzero incidence columns is at least 309.

The incremental step excludes a minimum counterexample of odd size **601 through 617**. The unrestricted conjecture remains open.

[Directional derivation](directions-zh.md) · [Three-column proofs and arithmetic](triples-zh.md) · [Lean comparison theorems](../formal/Frankl/TriangleBits.lean)

## Assumptions and contributions

We use [Long, version 10](https://hexagonmath.org/pdf/2612.01184v10), Theorems 1 and 2, for the starting size and column bounds. We use the structural conclusions of Lemmas 4 and 11 and the comparisons on up to three active columns in Sections 5 to 7 and the accompanying tables. The numerical inputs are from the pinned [521](https://github.com/long-mathematics/frankl-union-closed-sets/tree/18258f3fbf294ec1a6cb84071dc7559620c16998/research/finite521) and [601](https://github.com/long-mathematics/frankl-union-closed-sets/tree/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601) packages, including the intermediate 551 refinements. We use the binary entropy inequality of [Chase and Lovett, Corollary 3.2](https://arxiv.org/abs/2211.11689).

The local input proved separately in this repository is that [every 13 columns contain a free seven](../free/README.md) at these sizes. A set of columns is free when it contains no nonempty member. This gives seven free positions after any prescribed list of at most three columns, even when there are just 16 columns.

We keep Long's tilt, score prices, small-edge inequality and joint entropy argument. We change how the final seven positions are handled.

* A low-entropy position can use its own marked row already in the test that bounds its entropy. Iterating the resulting upper bound allows a different certified gain for each position and weight interval.
* We allow a negative coefficient on the input entropy after splitting the gain. The newly obtained upper bound on that entropy pays the negative part.
* We keep a lower bound on the number of nonempty exterior traces in the cube boundary calculation.
* For an unpaired omission, we trade its contribution to input mass against the divergence of the **same** row over the whole range of its possible scores. This works after projecting off one low-entropy direction as well.

## 1. Reduction to a residual gain

Take a counterexample minimizing the number $m$ of members, then the number $n$ of points, under the assumption $m\le618$. Removing an inclusion-minimal member rules out even $m$. Replacing such a member by the empty set if needed gives $\varnothing\in\mathcal F$. The normalized example is still minimal and has distinct columns. Thus $m=2d_*+1$, $601\le m\le617$, $n\ge16$, and all degrees are at most $d_*$. For each $i$ mark the union $M_i$ of all rows omitting $i$. These are distinct nonempty proper rows. A maximal column occurs in all but its own mark and in the top, so $n\le d_*$.

Use the notation of Long's Sections 3 and 4. Let $F(s)=\exp(-1.78s-3.27s^2)$, give nonnegative weights summing to one to the maximal columns, and write $s(A)$ for the sum on a row. Choose weights minimizing the uniform average of $\int_{s(A)}^1 F(t)\,dt$. Set $h=\mathbb E_U F(s)$ under uniform sampling, $\nu(A)=F(s(A))/(mh)$, $p=\mathbb E_\nu s$, $q=1-p$, $W=\mathbb E_\nu s^2$ and $\lambda=\phi q$ for the golden ratio $\phi$. The directional derivatives give all $\nu$-marginals at most $p$, with equality on positive-weight columns. Also $p<1/2$, $h>.07$ and $p^2\le W\le p$.

For independent $X,Y\sim\nu$ write $Z=X\cup Y$, $\pi$ for its law, $G=H(Z)-\lambda H(X)$ and $G_I$ for the same gain on a list of columns. We use natural logs. For a bit with conditional input and output entropies $b,b'$ the increment $\Delta=b'-\lambda b$ is nonnegative by conditioning on both input histories, applying Chase and Lovett to the product of the conditional absence probabilities, and averaging. Write $T$ for the half-disagreement probability on two independent indices sampled with the column weights. Then $\mathbb E T=p-W$.

With the parameters in [inputs.json](inputs.json), take $P,V=e^P,J,c_0,c_2,\xi_j,Q_m$ as defined in [Section 2 of the proof](proof-zh.md#2-熵与行上的余量). In particular $J$ is the row function after subtracting the tilt terms and the linear term $ts$ from $V$. The two caps bound $J(s)$ and $J(s)-r_0(1-s)$. Let $D(x,y)=x\log(x/y)-x+y$. Write $R=\sum_A D(\pi_A,V(s(A))/m)$, $D_J=Q_m-\mathbb E_U(J(s)+ts)$. Long's equation (10) gives

$$
\begin{aligned}
 0\ge{}&1+\lambda(\log(mh)+1.78p+3.27W)-\log m+c+A(2p-p^2)\\
 &-B(p^2+2qW)-h^2\sum_j\beta_j\xi_j-h(z+up+vW)-Q_m\\
 &+G+R+D_J-B\mathbb E T^2.
\end{aligned}
$$

Choose $I$ maximizing $G_I$ over lists of at most three active columns, including the empty list. The triple input lower bounds $G_I-B\mathbb E T^2$ by $-BC(p-W)-a(p)$ with tabulated $B,C$ and affine $a$. The simpler modes use $\mathbb E T^2\le(\max T)(p-W)$ and either zero gain or the gain on a maximizing pair. Details of where these estimates apply are in [verification.md](verification.md).

Remove the empty contribution from $R$ to form $R_*$. Since $m\pi_\varnothing=1/(mh^2)$, a supporting line gives $m(R-R_*)\ge (1-e^{-v})V(0)-v/(601h_-^2)$ for every $v\ge0$. The envelope bounds all terms except $G-G_I+R_*+D_J$. In units multiplied by $M=617$ we need this last expression to exceed the computed target.

## 2. Bits and marked edges

Put the free seven last, reading $I$ first. At a position let $d$ be the probability that the input history forces absence. Put $Q=1-p_+$ and $d_0=1/(Mh_+)$. All seven positions have $d\ge d_0$ by the zero history. For $\alpha_0=.38196$, each certified pair $(c,k)$ gives
$$
 \Delta\ge b\{\alpha_0 d'+c(Q-d')-kb\},\qquad 0\le d'\le\min(d,Q).
$$
Here $c$ is local to the scalar inequality. Use $a(x)=h_2(x)/x$ and $a(x^2)\ge a(x)(\phi+c-ka(x))$ in the two Jensen steps of Long's Lemma 9, as detailed in the Chinese proof.

Choose positions backwards. At each step take a lightest eligible position, where eligibility means $b<\theta$ given all other columns outside the already chosen suffix. Stop when none qualifies. The $r$ selected weights are nondecreasing since eligibility can only be lost. The other positions can be ordered arbitrarily before them and give the certified high-entropy payment each.

At selection $j$ counted from the end, if $u$ is the weight upper endpoint, the selected weight so far is at most $\tau=\min(ju,j/r)$. Let $\mathcal H(a,b)=(a+b)\log(a+b)-a\log a-b\log b$. By the omission argument of Long's equation (25),
$$
 d\ge Q-\frac{b}{\mathcal H(1,\exp(-8.32\tau+3.27\tau^2))}-.722(j-1)\theta.
$$

A marked lower endpoint $M_i$ has score $1-w_i$ and slack $\ell(w_i)=c_2+r_0w_i-J(1-w_i)$. Use a local lower bound $l$ on this slack. To certify a trial payment $t_0$, either $M\Delta+l\ge t_0$ or, for every known positive slope $\Delta\ge zb$,
$$
 b\le (t_0-l)/(Mz).
$$
Start at $b\le\theta$ and alternate slope and entropy updates. With the last slope we have
$$
 \Delta\ge\alpha b+\eta b',\qquad \alpha=(1-\eta)z-\eta\phi(1-p_-).
$$
For negative $\alpha$ use the latest upper bound on $b$. Otherwise count all complete edges in this direction, since conditioning on every other bit can only reduce input entropy.

The positions requiring the edge estimate can form any subset of the $r$ positions. Their conditional output entropies sum to at least their joint entropy given the complement. In each nonempty fibre write $a_i=m\pi_i$, $v_i=V(s_i)$, $A=\sum a_i$ and $p'=1/(1-\eta)$. Relative entropy against $v_i^{p'}/\sum v_j^{p'}$ gives

$$
 \sum_i D(a_i,v_i)+\eta\left(A\log A-\sum_i a_i\log a_i\right)
 \ge \sum_i v_i-\|v\|_{p'}+D(A,\|v\|_{p'}).
$$

The fibre over the zero exterior is omitted since it consists only of the empty row. The norm drop $g(a,b)=a+b-\|(a,b)\|_{p'}$ is increasing, homogeneous and superadditive. After $k$ directional collapses each block norm is at least $2^{-k\eta}$ times its original sum. Average over orders to count the original edges with discount $\rho_r=r^{-1}\sum_{k=0}^{r-1}2^{-k\eta}$. The last divergence remains available on the projection.

For a complete edge of weight $w$ with ordinary lower score $s$ count at least
$$
 E(s,w)=
 \frac{\alpha_+}{h_+}\mathcal H(F(s),F(s+w))
 +\rho_r g(V(s),V(s+w))+\frac{c_0-J(s)}r .
$$
The last term splits row slack over at most $r$ directions. For a marked base replace the last term by its full mark slack, counted once. No other mark can be a base in that direction since adding the direction would still omit the index of the other mark. The nonnegative terms use $M\ge m$ and a possible negative input term uses $M$ throughout.

By Long's Lemma 4 there are at least five edges per direction, including the marked one. Put $\sigma=\sum_i w_i(d_*-\deg(i))$. In addition to the row allowances, $mD_J$ contains $t\sigma$. When there are five or six edges, Lemma 11 gives four distinct ordinary bases with
$$
 s(B)+s(C)-(s(A)+s(D))/2+\sigma/2\ge1-w.
$$
For $0\le\kappa\le2t/r$ let $A_0,A_+,A_-$ lower bound $E,E+\kappa s/2,E-\kappa s$. If at least $e$ edges are known and $e=5,6$, count beyond the mark
$$
 \min\{6A_0,\max((e-1)A_0,\,2A_++2A_-+\kappa(1-u))\}.
$$
Here $u$ is the upper endpoint of the weight interval. This spends at most $\kappa\sigma/2$ per direction. If at least $e\ge7$ edges are known just use $(e-1)A_0$. All uses of the two structural lemmas involve a minimum by size. Their directional proofs work with the current size range.

## 3. Fewer than two selections

When $r=1$ project off the selected direction and identify duplicates, losing $e$ members. When $r=0$ do nothing and put $e=0$. The $k=7-r$ remaining positions have a high-entropy payment in any order. In one of them we seek rows missing the position whose enlargement by that position is absent. Every subrow of such an unpaired omission is unpaired too.

Group by the coordinates outside the original seven. The empty exterior occurs only in the empty member. There are at least nine nonempty exteriors. Indeed, projection to the outside preserves the distinction and nonvanishing of all outside columns. The corresponding distinct marks together with the top give at least ten exterior traces, even if one mark is empty.

For a fibre of size $a$, slice a $k$-cube into two halves to bound the internal edge count by $E_k(a)$, with $E_0(0)=E_0(1)=0$ and
$$
 E_k(a)=\max_{i+j=a}(E_{k-1}(i)+E_{k-1}(j)+\min(i,j))
$$
over feasible slice sizes. Minimize the sum of $ka-2E_k(a)$ over at least nine positive fibre sizes summing to $m-1-e$. Call the result $B_*$. A direction of degree $d'$ and $u$ nonempty unpaired omissions has boundary $2u+2d'-(m-1-e)$. The degree cap is $d_*$ without projection and $d_*-2$ after projection by the proof of Long's Lemma 4. Thus a direction exists with at least $\lceil B_*/14\rceil$ omissions before projection or $\lceil(B_*+6(4-e))/12\rceil$ afterwards. Put that direction last among the unselected ones.

Take the first $l$ nonempty unpaired omissions in increasing cardinality. On the $j$-th choose a lift of minimum score $s$. Write $f=F(s)$ and $g_2=\exp(-1.78s-3.27s^2/2)$. The output probability times $m$ is at most

$$
 U_j(s)=\frac{1}{601h_-^2}
 \begin{cases}
 2jf+f^2+(j-1)(j-2)g_2,&e=0,\\
 4(2j-1)f+4f^2+4(j-1)(j-2)g_2,&e>0.
 \end{cases}
$$

There are at most $j-1$ nonempty proper subrows. A pair of proper subrows producing this row must be distinct and nonempty, and the score sum of their lifts is at least $s$. Each nonempty projected row has at most two lifts. The empty row has only one. These counts give the two formulas.

The projected reference in the remaining divergence is at least $V(s)$. If no norm drop was needed, use the log-sum inequality and the sum of references. The forced absence probability gains at least $f/(Mh_+)$ from this row. Thus for an interval $x\le b\le y$ and a line $(c,k)$ with positive base coefficient, the bit gain plus retained divergences in scaled units is bounded below by

$$
 Mx\left(\alpha_0d_0+c(Q-d_0)-ky\right)+L_l(x(\alpha_0-c)),
$$
$$
 L_l(\rho)=\sum_{j=1}^l\min_{s\in[0,1]}
 \left(\rho F(s)/h_++\max_{v=0,.05,\ldots,6}
 \{(1-e^{-v})V(s)-vU_j(s)\}\right).
$$

Indeed $D(a,b)\ge(1-e^{-v})b-va$. The groups are distinct. The lower probability substituted for $d$ is at most $(l+1)/(Mh_+)<Q$. Also use the ordinary high-bit bound and the ambiguity bound separately. For two positions of bounded total weight, the latter applies with the entropy of the final low bit bounded above by $\theta$.

For no selection, above a trial weight cutoff take the high bit's mark slack, below it the enhanced high-bit bound. For one selection, above a cutoff on the low weight use the selected bound restricted to those weights. Below it use either the mark of a heavy high bit or the enhanced bound when the two weights are jointly small. `one` tries several cutoffs. On each edge count the minimum over these exhaustive cases is valid. The ordinary edge bound for at least $e$ edges can stop the search whenever that bound alone suffices for all larger counts.

## 4. Conclusion

Of 1,803 boxes, 579 have a strictly negative target. On the remaining 1,224 the comparisons succeed for each of $r=0,\ldots,7$. This contradicts the envelope inequality and, under the stated inputs, proves the size assertion.

For the degree consequence use Long's deletion argument. If $c$ is the third-largest degree, delete a minimal row through a point of current degree greater than $c$ as long as one exists. Closure survives since a union representation would require a smaller row through that point. The sum of degree excesses above $c$ decreases by at least one each time. The initial top two degrees sum to less than $m$, leaving at least $2c+1$ rows. Delete minimal rows to reach $2c+1$. The remaining family still violates Frankl and has nonempty union, so $2c+1\ge619$.

### Run

~~~sh
node rows/check.cjs
~~~

The offline checker verifies the incremental step given the listed inputs. The optional `node rows/rebuild.cjs` checks the provenance of the numerical data. The separate checker in [triples.cjs](triples.cjs) recomputes the underlying 104 comparisons. See [verification.md](verification.md) for exact coverage, tests and the limits of the computation.
