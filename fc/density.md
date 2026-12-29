# Frankl-completeness at internal density 17/60

**AI research draft without independent human peer review.** [中文证明](density-zh.md) · [Lean](../formal/Frankl/SeventeenSixtieths.lean) · [All unions](../formal/Frankl/UnionDensity.lean) · [Lower examples](../formal/Frankl/SevenObstruction.lean) · [Reproduction](verification.md#internal-density)

Let $P$ be any finite family of finite sets, called rows. For a finite set $V$ of marked elements, or columns, write $\mathrm{FC}(V,P)$ if every finite union-closed family $H$ containing $P$ has some $i\in V$ occurring in at least half its rows. The extension can use arbitrarily many other elements. Write $\langle P\rangle$ for all unions of subfamilies of $P$, including the empty union.

**Theorem 1.** If $n=|V|\ge2$ and
$$
 \boxed{\quad 60|\langle P\rangle\cap 2^V|\ \ge\ 17\cdot 2^n,\quad} \tag{1}
$$
then $\mathrm{FC}(V,P)$. In fact some $i\in V$ occurs in at least $|H\cup\{\varnothing\}|/2$ rows of $H$. The majority is strict if $H$ omits the empty set.

One may count just the given rows in $2^V$, or use (1) on any subset of two or more columns. Rows meeting the outside do not contribute through their projections. The proof also gives an explicit weight vector once a minimal subset satisfying the test is found.

The theorem concerns a marked element in **every extension**. The [density test for Frankl's conjecture](../density/proof-zh.md) has a different conclusion about a given union-closed family on its full support. For example, $\{\varnothing,\{1,2,3\}\}$ already has all three columns at half, yet it fails FC on those columns. Section 6 gives larger examples.

## 1. Identifying the columns

First ignore the union operation in (1) and use $P\cap 2^V$. Restrict to an inclusion-minimal $W\subseteq V$ with $|W|\ge2$ still passing that test. Use just $P\cap 2^W$ and rename this family and ground $P,V$. When $n=2,3$, one of the rows must have size one or two. A singleton forces its column to be abundant by adjoining it to each row missing it. A pair forces one of its two columns to be abundant because union with the pair injects the rows missing both into the rows containing both.

For $n\ge4$ put $M=2^{n-1}$. Let $r_i$ and $r_{ij}$ count the rows meeting $\{i\}$ and $\{i,j\}$, respectively. Deleting one or two columns leaves an internal count below the threshold in the smaller cube. Thus
$$
 x_i:=r_i/M\ge 17/60,\qquad r_{ij}/M\ge17/40\quad(i\ne j). \tag{2}
$$
Indeed the three counts, in units of $M$, compare with $17/30,17/60,17/120$, respectively.

**Theorem 2.** For $n\ge2$ and $P\subseteq2^V$, (2) alone implies $\mathrm{FC}(V,P)$. A valid weight on column $i$ is
$$
 q_i=c+x_i,\qquad c=7/40 .
$$
The Lean [face test](../formal/Frankl/SeventeenSixtieths.lean) uses $M q_i$. Integer weights are $7M+40r_i$. This test takes just counts of single columns and pairs.

Given Theorem 2, apply the argument also to $\langle P\rangle$ and $H\cup\{\varnothing\}$ to prove Theorem 1. Adding the empty set changes no column count. Neither theorem needs a numerical certificate.

## 2. Space outside a cut

Use the [one-face criterion](README.md). For each $i$, write $U=V\setminus\{i\}$. Test every increasing family $A\subseteq2^U$ whose members intersect every prescribed row containing $i$. Put
$$
 a=|A|/M,\quad h=1-a,\quad
 \Delta_j=\frac{2|\{Y\in A:j\in Y\}|-|A|}{M}\quad(j\in U).
$$
Here $\Delta_j$ counts edges entering $A$ in direction $j$, divided by $M$. Each undirected edge is counted once. The required inequality is
$$
 B:=\sum_{j\in U}q_j\Delta_j\ \ge\ (c+x_i)(1-h). \tag{3}
$$
Complements of the $r_i$ rows containing $i$ lie outside $A$, so $h\ge x_i$. Those avoiding $j$ also contain $j$ **after** complementation. There are only $M(h-\Delta_j)/2$ positions available there. Their number is $r_{ij}-r_j$ and is at least $r_i-r_j$. Hence, writing $x=x_i$ and $K=17/40$,
$$
 q_j\ge c+\max(K,x)-h/2+\Delta_j/2 .
$$
With $S=\sum\Delta_j$ and $T=\sum\Delta_j^2$ this gives
$$
 B\ge(c+\max(K,x)-h/2)S+T/2,\qquad B\ge(11/24)S. \tag{4}
$$
[Complement injection](../formal/Frankl/OppositeRows.lean) · [Clearing denominators](../formal/Frankl/ScaledBill.lean)

## 3. Two moment bounds

Take $D=\max\Delta_j$ and $V_h=h(1-h)$. Then
$$
 T\le DS,\qquad S+2T\ge4V_h,\qquad S+4T\ge4V_h+D. \tag{5}
$$

Here is a direct proof of the middle bound. On a cube with uniform probability let $E(f)$ be the sum of squared edge differences divided by the number of vertices. Write $L(f)=\sum_j(\mathbb E[(2X_j-1)f])^2$. For every real function on the cube,
$$
 E(f)\ge2\operatorname{Var}(f),\qquad E(f)+2L(f)\ge4\operatorname{Var}(f).
$$
Induct on dimension, starting with a constant. For the two sections let $g=(f_1+f_0)/2$, $b=(f_1-f_0)/2$. The energy is $E(g)+E(b)+2\mathbb E b^2$, the variance is $\operatorname{Var}(g)+\mathbb E b^2$, and $L(f)=L(g)+(\mathbb E b)^2$. The first inequality uses the first estimate on $g$ and $E(b)\ge0$. The second uses the second estimate on $g$ and the first on $b$. For the indicator of $A$, $E=S$ and $L=T$. [Lean induction](../formal/Frankl/CubeEnergy.lean)

Split along a direction attaining $D$. The two sections have missing proportions $v=h-D$, $w=h+D$, so $0\le D\le h$. If their boundary totals are $s_v,s_w$ and squared totals $t_v,t_w$, then
$$
 S=D+(s_v+s_w)/2,\qquad T\ge D^2+(t_v+t_w)/4 .
$$
The latter follows by squaring the average of two nonnegative directional boundaries. Using the middle bound of (5) in both sections gives the last bound. [Lean sections](../formal/Frankl/SectionMoments.lean)

## 4. Edge profile and the two targets

Write $\phi(k/2^r)=(rk-2F(k))/2^r$, where $F(k)$ counts the ones in the binary expansions of $0,\ldots,k-1$. By [cube edge isoperimetry](../audit/density-zh.md) we have $S\ge\phi(h)$, $s_v\ge\phi(v)$, $s_w\ge\phi(w)$. We use the following elementary estimates at dyadic arguments.

| Range of $z$ | Lower bound on $\phi(z)$ |
|---|---|
| $[0,2/3]$, $[0,1/3]$, $[0,1/6]$ respectively | $z,\ 2z,\ 3z$ respectively |
| $[0,1/4]$ | $\min(4z,1/4+z)$ |
| $[1/6,5/6]$ | $1/2$ |
| $[7/24,11/24]$ | $5/8$ |
| $[17/60,7/24]$ | $z+8/25$ |
| $[11/20,9/16]$ | $3/5$ |

For clarity, $\phi(1-z)=\phi(z)$ and $\phi(z)=z+\phi(2z)/2$ for $z\le1/2$. The first two lines follow from [the earlier bounds](../formal/Frankl/HalfProfile.lean). Reflect the plateau there to obtain the third. On $[1/4,1/2]$ the recursion twice gives $\phi(z)=1/2+\phi(4z-1)/4$, which implies the fourth. For the fifth, apply the last identity at $z$ and $8z-2$, with the doubling recursion at $4z-1$. The final argument $32z-9$ lies in $[1/15,1/3]$ and has profile at least $4/15$ by the first two lines. This gives $\phi(z)\ge z+77/240$. For the last line use $\phi(z)=1-z+\phi(2z-1)/2$ and $\phi(2z-1)\ge3(2z-1)$. [Lean bounds](../formal/Frankl/RatioProfile.lean)

**If $h\ge1/2$**, then $S\ge1-h$. By (4) and (5),
$$
 B\ge(c+\max(K,x)-h/2-1/4)S+h(1-h).
$$
If the coefficient of $S$ is nonnegative, we obtain (3) since $h/2-1/4\ge0$. Otherwise $h>2/3$ and $c+x<3/4$. Now $S\ge2(1-h)$ so the second estimate of (4) suffices.

**If $h\le1/2$**, put $y=\min(h,K)$. We only need to pay for $c+y$ using the first estimate of (4) with $\max(K,x)$ set to $K$. Indeed $x\le h$ and when $x>K$ the remaining term $(x-K)S$ suffices because $h>K>1/3$ gives $S\ge1-h$. By the two lower bounds in (5), **either** of the following proves (3).
$$
 (7/20-h/2)S\ge(y+c-h)(1-h), \tag{I}
$$

$$
 (19/40-h/2)S+D/8\ge(y+c-h/2)(1-h). \tag{II}
$$
[Lean reduction](../formal/Frankl/MomentCost.lean)

## 5. Checking the targets

On $[17/60,7/20]$ the first target follows from the profile alone. On each interval the indicated value of $S$ suffices.

| Interval for $h$ | $S$ lower bound | Left minus right in (I) at that bound |
|---|---|---|
| $[17/60,7/24]$ | $h+8/25$ | $(9-20h)(25h-7)/1000$ |
| $[7/24,5/16]$ | $5/8$ | $(7-22h)/160$ |
| $[5/16,1/3]$ | $2h$ | $(-40h^2+35h-7)/40$ |
| $[1/3,7/20]$ | $1-h$ | $(1-h)(7-20h)/40$ |

Suppose $7/20\le h\le1/2$ and (I) fails. By (5), $2h(1-h)\le(D+1/2)S$. Hence
$$
 2h(7/20-h/2)<(D+1/2)(y+c-h).
$$
Throughout this interval $y+c-h\le3h(7/20-h/2)$, so $D>1/6$. Also $w=h+D\ge11/20$. For $h\le K$ this uses $c(21/20-h)\le2h(7/20-h/2)$, and for $h\ge K$ it follows from $D>1/6$. Both quadratic inequalities follow by concavity of the difference on each side of $K$.

**Case $v\ge1/12$.** We have $v\le1/3$ and $\phi(v)\ge\max(1/4+v,2v)$. Split the boundary as in Section 3.

| Condition on $w$ | $\phi(w)$ lower bound | Consequence for $S$ |
|---|---|---|
| $w\ge2/3$ | $2(1-w)$ | $S\ge9/8-h+v/2\ge7/6-h$ |
| $9/16\le w\le2/3$ | $5/8$ | $S\ge h+5/16$ |
| $11/20\le w\le9/16$ | $3/5$ | $S\ge h+3/10$, with $h\le2/5$ |

All three give (I). For the first two substitute the bound on both sides of $K$ separately. The resulting differences are concave quadratics except for $(60h^2-91h+28)/120$ in the first row below $K$, decreasing there. Endpoint checks suffice. In the last row the difference is $(2-5h)(20h-7)/200$.

**Case $v\le1/12$.** Now $\phi(v)\ge4v$, so $S\ge h+v+\phi(w)/2$. The following bounds give $S\ge L+v$.

| Interval for $h$ | $\phi(w)$ lower bound | $L$ | Difference in (II) at $(S,D)=(L,h)$ |
|---|---|---|---|
| $[7/20,3/8]$ | $2(5/8-h)$ | $5/8$ | $(8h-3)(20h-13)/320$ |
| $[3/8,K]$ | $7/8-h$ | $7/16+h/2$ | $(8h-3)(20h-7)/640$ |
| $[K,9/20]$ | $3-6h$ | $3/2-2h$ | $(2h-1)(20h-9)/80$ |
| $[9/20,1/2]$ | $13(1-2h)/4$ | $13/8-9h/4$ | $(2h-1)(20h-11)/64$ |

In the first row $w=2h-v\ge9/16$. Use $5/8$ up to $w=17/24$ and $2(1-w)$ above. In the middle rows use $1/2$ up to $5/6$ and $3(1-w)$ above. In the last row $0\le1-w\le1/4$, so $\min(4(1-w),1/4+1-w)$ suffices. Since $19/40-h/2\ge1/8$, adding $v$ to $L$ compensates for $D=h-v$. This proves (II), completing both theorems.

[Lean polynomial comparisons](../formal/Frankl/ProfileTargets.lean) · [Section cases](../formal/Frankl/ProfileSides.lean)

## 6. Obstructions and finite checks

Use labels $1,\ldots,7$. Take the empty row and the 27 rows containing both $6,7$ whose mask on the first five labels is at least 5, with label 1 the low bit. The family is union-closed. To see that it fails FC, take the seven [restricted tests](../formal/Frankl/MorrisTests.lean). At label $i$ include every row omitting $i$ and all supersets of prescribed rows through $i$. Against the positive vector $(66,66,69,69,69,103,103)$ their scores are
$$
 (-2,-2,-21,-16,-16,-1,-1).
$$
Each test has nonnegative balances away from its own label. For any proposed nonzero nonnegative weights choose a largest ratio of proposed weight to the displayed weight. The corresponding test still has strictly negative score, contradicting the [face criterion](README.md). Here the universe of available labels may be infinite so every required finite extension can be realized.

Take all $2^k$ extensions of each **nonempty** prescribed row by $k$ fresh columns and include just one empty row. This still fails FC. Indeed any certificate on the product must put positive total weight on the old columns, by testing all rows meeting the old block together with the empty row. On products of old tests with the new cube the new labels have zero balance. The old weights would therefore certify the old system. See [the projection argument](../formal/Frankl/TraceFC.lean) and [the full Lean construction](../formal/Frankl/SevenObstruction.lean). Thus on $7+k$ columns there are non-FC systems with $27\cdot2^k+1$ rows.

The separate [exhaustive program](check_density.py) gives maximum row counts $2,4,7,14$ on $3,4,5,6$ columns, with $1,1,3,2$ isomorphism types at the maxima. The seven-column construction gives a lower bound only. The [verification notes](verification.md#internal-density) explain completeness of the enumeration. Its outputs are independent of the proof of (1).
