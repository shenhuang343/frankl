# A mean size criterion with additive constant 71/47

**AI research draft without independent human peer review.** [中文证明](truncation-zh.md) · [Lean conclusion](../formal/Frankl/FullCriterion.lean) · [Verification](verification.md#truncation-and-integer-scores)

[Level sets and parity](levels.md) improve the additive constant to $8/5$ for both counting conventions.

Let $\mathcal F$ be a finite family of distinct finite sets, closed under union, with at least one nonempty member. Call its members rows. Put $w=\sum_{X\in\mathcal F}|X|$ and let $m=|\mathcal F|$. Logarithms are binary, with $J(x)=x\log x$ and $J(0)=0$.

**Theorem.** If
$$
 \frac{w}{m}\le\frac12\log m+\frac{71}{47},
 \tag{1}
$$
an element occurs in at least half the rows of $\mathcal F$. The same conclusion holds if we take $m=|\mathcal F\cup\{\varnothing\}|$ in (1). With either convention the test is equivalent to
$$
 2^{94w}\le m^{47m}2^{142m}.
 \tag{2}
$$
There is no restriction on the number of rows or elements. The constant $71/47=1.510638\ldots$ is added to Reimer's mean size bound. The general conjecture remains open.

The [previous criterion](minimum.md) used $7/5$ and counted only nonempty rows. We now use several truncations of the generator weights on the same upper face. Rounding the bounds on this face before induction makes room for the empty set.

## 1. Internal rows

For every nonempty finite ground $S$, define
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}\quad(i\in S).
$$
A family in which every element has frequency strictly below one half satisfies
$$
 6\min_{i\in S}|U_i(S)|<2^{|S|}\quad\text{for every nonempty }S. \tag{3}
$$
Otherwise group the rows by their parts outside a violating $S$. Each group of traces is closed under union with the internal rows. The [rank argument](../rows/boolean.md) forces each group's mean trace size to be at least $|S|/2$, contradicting strict failure after summation. This implication is [proved in Lean](../formal/Frankl/InsideDensity.lean).

We will prove the stronger internal statement
$$
 2w\ge J(m)+\tfrac{142}{47}m \tag{4}
$$
for every union-closed family satisfying (3) with at least five rows, including any empty row in $m$. The condition passes to all subfamilies. In induction on $|S|$ we apply the statement to $\mathcal F\cap2^S$, writing $m,w$ for its count and weight.

Take $i$ minimizing $|U_i(S)|$, let $V=S\setminus\{i\}$, $n=|V|$, $N=2^n$ and write
$$
 A=\mathcal F\cap2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
Let $a=|A|,b=|B|,h=|\uparrow B|$ in $2^V$, and $T=2w(B)-nb$. Then $m=a+b,w=w(A)+w(B)+b$. We have $h=|U_i(S)|$, $3h<N$, and $ah\le bN$ by the [union image inequality](README.md#1-size-of-a-family-of-unions). Indeed $B$ is union-closed and stable under union with $A$.

## 2. Truncating the transfer

Use the complements of the rows of $B$ in $V$. For a point $y$ in their down-closure $K$ let $x(y)$ be the intersection of the complemented rows containing $y$. Each class $G_X=\{y:x(y)=X\}$ has size $j_X\ge1$, with $\sum_X j_X=h$. Give $y$ weight $v(y)=1/j_{x(y)}$, zero off $K$. This is decreasing by the [injection of generator classes](classes.md#2-level-sets-of-the-generator-weights). Let $F(j)$ be the number of ones in the binary expansions of $0,\ldots,j-1$, and $o(j)=2F(j)/j$ for $j\ge1$.

The generator weights and truncations here build on [Aguilera, Section 7.3](https://hexagonmath.org/pdf/2612.08211v1) and [Long, version 2, Lemmas 3–5 and Proposition 6](https://hexagonmath.org/pdf/2612.08301v2). We recall the argument to fix the signs, the normalization and the hypotheses. For any decreasing nonnegative weight $f$ supported on $K$, set
$$
 D(f)=\sum_{k\in V}\sum_{y\subseteq V}(f(y)-f(y\cup\{k\})),\qquad
 M(f)=\sum_{y\in K}f(y)|x(y)\setminus y|.
$$
Summing differences gives $D(f)=\sum_y(n-2|y|)f(y)$. In particular $T=D(v)-2M(v)$.

Suppose $6h\ge N$ and put
$$
 z=N/h,\qquad \gamma=\max\left(\frac z{2(z-1)},\frac2{z-1}\right).
$$
Here $3\le z\le6$, $0\le\gamma\le1$. For any $t\ge0$, let
$$
 v_t=(v-t)_+,\quad p_t=\min(v,(2v-t)_+),\quad f_t=\min(v,t),\qquad
 \tau(u)=\min(1,(2-u)_+).
$$
Then $p_t=v\tau(tj_X)$ on $G_X$. The [transfer inequality](../audit/density-zh.md#3-从生成元到截断转移引理-4) bounds $D(v_t)$ below by twice the sum, over $k\in V$, of the upper endpoint weights $p_t$ on edges entering the following event on the $k$-absent face,
$$
 E_k=\{y\subseteq V\setminus\{k\}:\text{no row of } A\cup B
     \text{ containing } k\text{ is disjoint from }y\}.
$$
On $K$ in that face this event is exactly $k\in x(y)\setminus y$. A disjoint witness in $A$ can be united with a disjoint row of $B$.

The event is increasing. Its density on the face is at most $1-h/N$, by projecting $U_k(S)$ along $i$ with multiplicity at most two. By [Section 2 of the minimum-shadow proof](minimum.md#2-two-lower-bounds-for-the-upper-face), the normalized edge boundary satisfies $\phi(u)\ge\gamma u$ through $u=1-h/N$. The [directed entry inequality](../audit/density-zh.md#2-进入递增事件的代价引理-3) applied to $p_t\mathbf1_{E_k}$ now gives $D(v_t)\ge2\gamma M(p_t)$. This uses the monotonicity of $p_t$, so its positive increments after restriction occur only on entering edges.

Every positive level set of $f_t$ is a downset of size at most $h$, so $\phi(u)\ge2u$ there. Summing in the height gives $D(f_t)\ge2\sum_y f_t(y)=2\sum_X\min(1,tj_X)$. Within $G_X$ the omissions $X\setminus y$ form a downset, giving $\sum_{y\in G_X}|X\setminus y|\le F(j_X)$. Use this last bound only after checking $1-\gamma\tau(tj_X)\ge0$. Since $v=v_t+f_t$ we obtain, for every $t\ge0$,
$$
 T\ge\sum_X\left[2\min(1,tj_X)-(1-\gamma\tau(tj_X))o(j_X)\right].
 \tag{5}
$$
See [CutTransfer](../formal/Frankl/CutTransfer.lean), [CutEntry](../formal/Frankl/CutEntry.lean) and [CutCost](../formal/Frankl/CutCost.lean).

For any $h$ the untruncated class estimate also gives
$$
 T\ge\beta b-O,\qquad O=\sum_X o(j_X),\qquad
 O\le(d-1)b+h/2^d,\qquad O\le b(n-\log q)
 \tag{6}
$$
for $d=0,1,\ldots$ and positive integer $q$ with $qh\le bN$. We may take $\beta=2$ always, $\beta=3$ when $6h\le N$, and $\beta=13/5$ when $26h\le5N$. For the last choice, use $\phi(u)\ge3u$ through $1/6$ and $\phi(u)\ge1/2$ from $1/6$ to $5/26$, as in the [edge bounds](minimum.md#2-two-lower-bounds-for-the-upper-face).

## 3. A finite calculation for all class sizes

We claim
$$
 \ell b-T\le\psi_\ell N,\qquad
 (\psi_3,\psi_2,\psi_1,\psi_0,\psi_{-1})=
 \left(\frac13,\frac5{36},\frac{23}{500},\frac1{80},\frac1{192}\right).
 \tag{7}
$$
For $\ell=3$ use (6) with $\beta=2,d=0$. For $6h\le N$ use $\beta=3,d=4-\ell$ for each remaining index. Otherwise take a weighted average of (5), dividing each row of weights below by its sum.

| $\ell$ | $t=1$ | $1/2$ | $1/4$ | $1/8$ | $1/16$ | $1/32$ | $1/64$ | $0$ | Sum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 6 |
| 1 | 12 | 5 | 7 | 8 | 8 | 0 | 0 | 0 | 40 |
| 0 | 0 | 0 | 6 | 8 | 9 | 11 | 12 | 2 | 48 |
| −1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 2 | 4 |

Write $B_\ell(x,y)$ for the corresponding weighted mean of
$$
 \ell-2\min(1,tx)+(1-\gamma\tau(tx))y .
$$
It suffices to show $B_\ell(j,o(j))\le\psi_\ell zj$, since $\sum_X j_X=h$. Here is a finite test.

* By the [binary estimate](classes.md#5-integer-increments), on $[2^k,2^{k+1}]$ replace $o(j)$ by $k-1+j/2^k$. This can only increase the expression. The replacement is exact at both endpoints. Each cap and each $\tau$ is affine on this interval, and the last product is convex because its factors are affine with nonnegative slopes. Hence endpoint tests suffice.
* From $j=128$ on, use $o(j)\le6+j/128$. The caps and multipliers are then constant, and the slope is at most $1/128\le\psi_\ell z$. Thus it suffices to test $j=2^k$ for $0\le k\le7$.
* In $\gamma$ the expression is decreasing. Use the three lower tangents
$$
 \gamma\ge\max((16-z)/18,(14-2z)/9,(5-z)/2).
$$
These follow by clearing positive denominators and using $(z-4)^2\ge0$ and $(z-3)^2\ge0$. Substitution leaves piecewise affine comparisons. The vertices $(z,\gamma)$ of this lower bound are $(3,1),(17/5,4/5),(4,2/3),(6,5/9)$.

For each of these four vertices the minimum slack $\min_{0\le k\le7}(\psi_\ell z2^k-B_\ell(2^k,k))$ is as follows.

| $\ell$ | $3$ | $17/5$ | $4$ | $6$ |
|---:|---:|---:|---:|---:|
| 2 | 0 | 2/45 | 5/36 | 5/12 |
| 1 | 1/125 | 7/625 | 1/375 | 1043/9000 |
| 0 | 1/120 | 11/300 | 1/720 | 29/5760 |
| −1 | 1/2 | 1/15 | 0 | 7/72 |

The [128 margins](truncation.txt) can be checked with [exact fractions](truncation.py). The [Lean proof](../formal/Frankl/CutTables.lean) independently uses the tangent inequalities symbolically, followed by [interpolation](../formal/Frankl/CutMix.lean).

## 4. Keeping the empty row

For dimension $s$ bound the row count by $M$ and the five scores $(s+L)m-2w$ by $S_L$, with $L=4,3,2,1,0$. At dimension zero start with $(M,S_4,S_3,S_2,S_1,S_0)=(1,4,3,2,1,0)$, allowing the empty set. At $s=n+1$, the score splits into
$$
 (n+L+1)a-2w(A)+(L-1)b-T .
$$
Use (7) and round down since the upper-face contribution is integral. In order, the next six bounds are
$$
 \begin{aligned}
 &M+\lfloor N/3\rfloor,\quad S_4+M+\lfloor N/3\rfloor,\quad S_4+\lfloor5N/36\rfloor,\\
 &S_3+\lfloor23N/500\rfloor,\quad S_2+\lfloor N/80\rfloor,\quad S_1+\lfloor N/192\rfloor .
 \end{aligned} \tag{8}
$$
At $s=8$ this gives $(82,162,97,53,28,15)$. Consequently for all $s\ge8$,
$$
 3m\le2^s,\qquad (s+L)m-2w\le D_L2^s,\quad
 (D_4,D_3,D_2,D_1,D_0)=
 \left(\frac23,\frac{29}{72},\frac{4039}{18000},\frac{533}{4500},\frac{8903}{144000}\right).
$$
Indeed (8) preserves these bounds, with $D_L=(D_{L+1}+\psi_{L-1})/2$ for $L<4$.

When $m>0$, set $p=2^s/m$. Then $2w/m-\log m\ge\log p+L-D_Lp$. For $p\le32$ use $L=3,2,1,0$ on $[2,4],[4,8],[8,18],[18,32]$, respectively. Concavity reduces each comparison to its endpoints, using $\log18\ge25/6$. The least of the eight certified margins above $142/47$ is $59/211500$, at $32$.

**Small cases.** There are at most four rows on at most four points by (8). If $m\ge5$, the top row therefore has size at least five. Each nonempty row has size at least three by applying (3) on that row. Hence $w\ge3m-1$, enough for $m=5,6$ using $\log5\le5/2$ and $\log6\le13/5$.

For $s\le7$ and $m\ge7$, (8) gives $m\le40$ and
$$
 2w\ge\max(8m-15,9m-27,10m-48).
$$
For $m=7$ use $\log7\le17/6$. For $8\le m\le40$ use the chord bound $J(m)\le(k+2)m-2^{k+1}$ on $[2^k,2^{k+1}]$ with $k=3,4,5$ respectively. This proves (4) in these cases.

## 5. Sparse families

Finish by induction on $s$. We have dealt with $m=5,6$ and $s\le7$ as well as $s\ge8$ and $2^s\le32m$. In the remaining case $m\ge7$ and $32m\le2N$. If $b=0$ apply induction to $A$. For $b>0$ we first prove
$$
 2(w(B)+b)\ge J(a+b)-J(a)+\tfrac{142}{47}b. \tag{9}
$$

**When $26h\le5N$.** Set $q=\max(a,5b)$, so $qh\le bN$. By (6),
$2w(B)\ge b(\log q+13/5)$. Shift the increment of the convex function $J$ from $a$ to $q$ and use the chord on $[q,6q/5]$ to obtain
$$
 J(a+b)-J(a)\le b\log q+6b\log(6/5).
$$
Since $6^{441}<2^{116}5^{441}$, we have $6\log(6/5)\le232/147$. The remaining margin in (9), divided by $b$, is at least $2+13/5-232/147-142/47=17/34545$.

**When $26h\ge5N$.** Set $q=\max(a,3b)$, again with $qh\le bN$. We have $\gamma\ge13/21$. Taking $t=0$ in (5) gives $T\ge-8O/21$, hence
$$
 2w(B)\ge b\left(\frac8{21}\log q+\frac{13}{21}n\right).
$$
We claim
$$
 J(a+b)-J(a)\le b\left(\frac8{21}\log q+\frac{13}{21}\log(a+b)+\frac{29}{20}\right).
 \tag{10}
$$
After subtracting $\frac{13}{21}b\log(a+b)$, the left side is a convex combination of $J(a+b)-J(a)$ and $a\log(1+b/a)$, the latter zero at $a=0$. Both are nondecreasing in $a$. Replace $a$ by $q$ and use
$$
 (q+8b/21)\log(1+b/q)
 \le\frac{501}{500}(q+3b/8)\log(1+b/q)
 \le\frac{501}{500}\frac{13}9 b\le\frac{29}{20}b.
$$
The first step uses $q\ge3b$. The second is [the short logarithm bound](minimum.md#5-the-sparse-case), obtained from $\ln(1+u)\le u/(1+3u/8)$ for $0\le u\le1/3$ by comparing derivatives. Now $n-\log m\ge4$ and $2+4(13/21)-29/20-142/47=97/19740>0$, proving (9).

If $a\ge5$, add (9) to (4) for $A$. If $a\le4$, we use
$$
 2w(A)\ge J(a)+4(a-1),\qquad 2(w(B)+b)\ge J(b)+(4+\log3)b .
$$
The first follows by checking $a=0,1,2,3,4$ using minimum nonempty size three and top size at least four when there are at least two distinct nonempty members. The second follows from (6) at $q=3b,\beta=2$. Since $J(m)-J(a)-J(b)\le m$ by the binary entropy bound, the surplus over (4) is at least
$$
 4(a-1)+(4+19/12)b-(1+142/47)(a+b)\ge0
$$
for $a\le4,a+b\ge7$. This closes the induction. An alternative [induction excluding the empty row](../formal/Frankl/CutInduction.lean) works for every positive number of nonempty rows.

## 6. Passing to Frankl's conjecture

A strict counterexample has at least five rows. Otherwise every degree is at most one, yet the union of all rows is a member and contains every active point. This leaves room only for that member and possibly the empty set, giving an abundant point. Thus (3) and (4) apply. Equality in (4) would force
$$
 m^{47m}2^{142m}=2^{94w}.
$$
Then $m=2^k$ and $47km+142m=94w$, so $47\mid m$, impossible. This proves (1). Adjoining the empty set preserves union closure, total size and strict failure, giving the augmented version.

Here are necessary lower bounds on $w$ for a strict counterexample with the indicated original row count. In the last column we adjoin the missing empty set before testing.

| Rows | $7/5$, empty present | $7/5$, empty missing | $71/47$, empty present | $71/47$, empty missing |
|---:|---:|---:|---:|---:|
| 64 | 277 | 282 | 289 | 294 |
| 128 | 622 | 628 | 642 | 648 |
| 731 | 4494 | 4501 | 4582 | 4589 |
| 1024 | 6547 | 6554 | 6667 | 6675 |

The [Lean proof](../formal/Frankl/FullCriterion.lean) uses no counterexample row-count bound beyond the elementary five-row observation. The general row threshold is studied [separately](../rows/band.md). The [limiting examples](minimum.md#6-a-limit-of-the-internal-condition) still preclude a coefficient above $1+\tfrac12\log3$ from (3) and union closure alone.
