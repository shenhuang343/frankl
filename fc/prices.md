# Frankl-completeness at internal density 5/18

**AI research draft without independent human peer review.** [中文证明](prices-zh.md) · [Equality](equality.md) · [Identities](identities.md) · [Lean theorem](../formal/Frankl/FiveEighteenths.lean) · [Verification](verification.md#piecewise-prices)

For a finite family $P$ of finite sets, let $\langle P\rangle$ consist of all unions of subfamilies, including the empty union. Call the sets rows and the elements columns. Fix a finite marked set $V$ of $n\ge2$ columns. An extension $H$ is any finite union-closed family of finite sets containing $P$. It may have arbitrarily many other columns.

**Theorem 1.** Suppose
$$
 \boxed{\quad 18|\langle P\rangle\cap 2^V|\ \ge\ 5\cdot2^n.\quad}
$$
Then every extension has a column in $V$ occurring in at least $|H\cup\{\varnothing\}|/2$ rows. In particular the conclusion is a strict majority when $H$ omits the empty row.

The count uses rows lying entirely in $V$. One may use just the prescribed rows, or apply the theorem on a smaller set of two or more marks. For comparison the [linear weights](density.md) give the threshold $17/60$. The [equality theorem](equality.md) shows that if the internal density of the **extension** lies in $[5/18,1/2)$ then a marked column always has a strict majority, even when the empty row is present.

## 1. A certificate depending on column counts

**Theorem 2.** Suppose $P\subseteq 2^V$. Put $M=2^{n-1}$, $r_i=|\{X\in P:i\in X\}|$, and let $r_{ij}$ count rows meeting $\{i,j\}$. It suffices for Frankl-completeness on $V$ that
$$
 x_i=r_i/M\ge 5/18,\qquad r_{ij}/M\ge5/12\quad(i\ne j).
 \tag{1}
$$
In fact the following positive weights pass the [one-face criterion](README.md#2-the-networks-and-their-cuts).
$$
 q_i=Q(x_i),\qquad Q(x)=\min\{30,\max\{9+48x,72x\}\}.
 \tag{2}
$$
Thus in every extension the weighted average of the marked column counts is at least half the row count. Multiplication by $M$ makes all weights integral. [Lean](../formal/Frankl/PriceFaces.lean)

To deduce Theorem 1, choose an inclusion-minimal $W\subseteq V$ with at least two columns still meeting its density test. Work with $\langle P\rangle\cap 2^W$, renaming the ground and family $V,P$. In dimension 2 or 3 there must be a row of size 1 or 2. Adjoining a singleton pairs rows missing it with distinct rows containing it. For a pair the same operation sends rows missing both to distinct rows containing both. In either case some marked column reaches half.

In dimension at least 4, deleting any one or two columns leaves fewer than $5/18$ of the smaller cube. In units of $M$ the whole family has at least $5/9$ rows, while the deletions leave at most $5/18$ and $5/36$. Subtraction gives (1). Apply Theorem 2 in the extension with the empty row inserted. This contains all unions and insertion changes no column count.

## 2. Estimating the cost of a cut

Fix $i$ and put $U=V\setminus\{i\}$. Consider an increasing family $A\subseteq2^U$ each of whose members meets every row of $P$ containing $i$. Define
$$
 h=1-|A|/M,\qquad
 \delta_j=\frac{2|\{X\in A:j\in X\}|-|A|}{M}\quad(j\in U).
$$
The numerator counts edges entering $A$ in direction $j$. Put
$$
 s=\sum_j\delta_j,\qquad t=\sum_j\delta_j^2,\qquad d=\max_j\delta_j,\qquad z=\sum_j q_j\delta_j .
$$
The criterion requires $z\ge q_i(1-h)$ for every such cut. We prove the stronger estimate $z\ge Q(h)(1-h)$.

Complementing the prescribed rows through $i$ gives $r_i$ distinct points outside $A$. Thus $h\ge x_i$. Exactly $r_{ij}-r_j$ of these points contain $j$ and there are $M(h-\delta_j)/2$ positions for them. In particular $\delta_j\le h$ and (1) yields
$$
 x_j\ge 5/12-(h-\delta_j)/2.
$$
Substitution in (2) gives three lower bounds on $q_j$,
$$
 67/3,\qquad 29-24h+24\delta_j,\qquad 30-36h+36\delta_j.
$$
The last two are at most 30. Write $v=h-d$ and $w=h+d$. Use the middle bound throughout, then replace it by the last one at a direction attaining $d$. Finally use the first bound off that direction. This gives
$$
\begin{aligned}
 z&\ge (29-24h)s+24t,\\
 z&\ge (29-24h)s+24t+(1-12v)d,\\
 3z&\ge67s+(23-108v)d.
\end{aligned}\tag{3}
$$
We also have $3z\ge67s$. [Lean summation](../formal/Frankl/PriceSum.lean)

## 3. A bound from the Boolean derivative

Write $\phi$ for the normalized binary edge profile of [the linear proof, Section 4](density.md#4-edge-profile-and-the-two-targets). On a cube the edge boundary of any family of density $x$, divided by the cube size, is at least $\phi(x)$. At dyadic arguments
$$
 \phi(1-x)=\phi(x),\qquad \phi(x)=x+\phi(2x)/2\quad (0\le x\le1/2).
$$
Split the cut in a maximizing direction. The two missing proportions are $v,w$, so $0\le d\le\min(h,1-h)$. Edges in the splitting direction contribute $d$, giving
$$
 s\ge d+(\phi(v)+\phi(w))/2,\qquad s\ge\phi(h),\qquad t\le ds .
 \tag{4}
$$

Let $f$ be the indicator of $A$ and write $f_0,f_1$ for the sections. On the smaller cube $f_1-f_0$ is the indicator of the points where the flip changes membership. Its density is $2d$. Let $y$ be its edge boundary divided by the size of that cube. We claim
$$
 y\ge\phi(2d),\qquad 4h(1-h)+y/4-d+2d^2\le s+2t .
 \tag{5}
$$
The first inequality uses isoperimetry for arbitrary families. The flip indicator need not be increasing.

For any real function $g$ on a uniform cube let $E(g)$ be the sum of squared differences on undirected edges divided by the number of vertices and $L(g)=\sum_j(\mathbb E[(2X_j-1)g])^2$. The [two-level estimate](density.md#3-two-moment-bounds) says $D(g)=E(g)+2L(g)-4\operatorname{Var}(g)\ge0$. With $a=(f_1+f_0)/2$ and $b=(f_1-f_0)/2$ the section identities give
$$
 D(f)=D(a)+E(b)-2\operatorname{Var}(b).
$$
Here $E(f)=s$, $L(f)=t$, $E(b)=y/4$ and $2\operatorname{Var}(b)=d-2d^2$. This proves (5). [Lean for arbitrary indicators](../formal/Frankl/IndicatorEnergy.lean) · [The derivative term](../formal/Frankl/DerivativeProfile.lean)

## 4. Three quadratic comparisons

Set $q=Q(h)$, $r=q-48h$ and
$$
\begin{aligned}
 A_0&=(17-24h)s+3y-12d+24d^2-r(1-h),\\
 B_0&=A_0+(1-12v)d,\\
 C_0&=67s+(23-108v)d-3q(1-h).
\end{aligned}
$$
By (3) and (5), $z-q(1-h)$ is at least each of $A_0,B_0,C_0/3$.

If $h\ge2/3$, the profile gives $s\ge2(1-h)$. The bound $3z\ge67s$ suffices and gives strict inequality when $h<1$. Below we have $5/18\le h\le 2/3$ and $\alpha=17-24h>0$.

**Small directions.** If $d\le1/6$, then $y\ge4d$ by $\phi(x)\ge2x$ for $x\le1/3$. Thus $(1/2+d)s\ge 2h(1-h)+d^2$ by (4) and (5). We have
$$
 r\le 10,\qquad 2h\alpha-r/2\ge5/6.
$$
Indeed on the successive intervals with endpoints $5/18,3/8,5/12,2/3$ the values of $r$ are $9,24h,30-48h$. For the second inequality check the endpoints of each concave quadratic. Since $\alpha+24(1/2+d)\ge30(1-h)+1/3$, we obtain
$$
\begin{aligned}
 (1/2+d)A_0
 &\ge (1-h)(2h\alpha-r/2-rd)+(\alpha+24(1/2+d))d^2\\
 &\ge 30(1-h)(d-1/6)^2+d^2/3>0 .
\end{aligned}
$$
[Lean](../formal/Frankl/SlopeTargets.lean)

**Large directions.** We need only the domain $1/6\le d\le\min(h,1-h)$. On each of the three $h$ intervals above, substitute affine lower bounds for $\phi(v),\phi(w),\phi(2d)$ in (4) and (5). This reduces $A_0,B_0,C_0$ to quadratic lower bounds. The [18 identities](identities.md) express a positive combination of one or two such bounds in each cell as a nonnegative constant plus nonnegative products of distances from endpoints. The full domain is covered by successive binary splits. The three blocks have [7](../formal/Frankl/SmallPrice.lean), [4](../formal/Frankl/MediumPrice.lean) and [7](../formal/Frankl/CappedPrice.lean) cells.

For example, in the middle block with $1/6\le d\le3/16$ and $v\ge1/12$ we have $v\in[3/16,1/4]$, $w\in[13/24,29/48]$. Use the lower bounds $1/2,w+1/16,1-2d$ in that order. With $s_*=d+(1/2+w+1/16)/2$ the resulting lower bound for $A_0$ is exactly
$$
 \frac1{96}+284(5/12-h)(v-3/16)+224(5/12-h)(1/4-v)
 +48(1/4-v)^2+24(1/4-v)(29/48-w).
$$
In the full table only C6 has zero constant. It includes the positive multiple $168(1/2-d)^2$. Thus one comparison is strict unless $d=1/2$, when necessarily $h=1/2$. This proves Theorems 1 and 2 and gives the following rigidity. [Lean comparison](../formal/Frankl/ColumnPrices.lean)

**Equality for a nonempty cut.** If $z=q_i(1-h)$ for $A\ne\varnothing$, then $d=1/2$. In the maximizing direction every edge enters $A$. Hence $A$ consists of all subsets containing one fixed $j\in U$. Every prescribed row through $i$ must also contain $j$. [Consequences for extensions](equality.md)

The search for the subdivisions used floating-point optimization. The Lean argument checks only exact inequalities. The separate [rational checker](check_prices.py) tests every polynomial identity and every supporting line.
