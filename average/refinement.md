# The exact mean gap under the internal condition

**AI research draft without independent human peer review.** [中文证明](refinement-zh.md) · [Lean theorem](../formal/Frankl/SharpGlobal.lean) · [Tables and checks](check_refinement.py) · [Verification](verification.md#refinement)

[Preprint and citation](https://shenhuang343.github.io/frankl/frankl-internal-mean.html) · [Hexagon 2612.11167v1](https://hexagonmath.org/2612.11167v1) · [PDF](../docs/frankl-internal-mean-v1.pdf)

Let $P\subseteq 2^S$ be a finite union-closed family of distinct sets, called rows. Put $s=|S|$, $m=|P|$, $w(P)=\sum_{X\in P}|X|$, $J(t)=t\log_2 t$ with $J(0)=0$, and $G(P)=w(P)/m-\tfrac12\log_2m$. Throughout, logs are binary and decimals are exact. Assume the **internal condition**
$$
 6\min_{i\in V}|U_i(P,V)|<2^{|V|},\qquad
 U_i(P,V)=\{Y\subseteq V:\exists X\in P,\ i\in X\subseteq Y\}
 \quad(\varnothing\ne V\subseteq S). \tag{1}
$$

**Theorem.** For $m\ge10$, without any restriction on density,
$$
 G(P)>\frac{C_*}{2}=\frac{14}{15}+\frac12\log(16/5)=1.77236928589\ldots .
 \tag{2}
$$
This is the exact infimum for every fixed minimum row count $m_0\ge10$. No family attains it. Nine rows do not suffice.

The [examples of density $5/16$](profile.md) approach the bound with unbounded $m$. They have an abundant element. The [nine-row example](triples.md) has weight 30 and gap $10/3-\log 3<7/4$. Thus the task is to prove the strict lower bound. The [internal row lemma](truncation.md#1-internal-rows) makes (1) necessary for strict failure of Frankl's conjecture. A strict counterexample would have additional column-frequency restrictions, used for example in the [stronger $11/6$ test](adjacent.md). The theorem determines exactly what the hypotheses here alone can yield. The general conjecture remains open.

The [Lean proof](../formal/Frankl/SharpGlobal.lean) assumes [90 local inequalities](../formal/Frankl/BlockCharts.lean) with 5,069 certificate leaves. The reduction of these inequalities to finite calculations and the two checks of those certificates are external to Lean. The block lemmas, the examples and the failure at nine rows have no such dependencies.

## 1. Passing class sizes between faces

Delete a coordinate $i$ minimizing $|U_i(P,S)|$, leaving $V=S\setminus\{i\}$. Write
$$
 A=P\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in P\}.
$$
In general a pair on $V$ is stable if $B$ is union-closed and $A\vee B\subseteq B$, where $\vee$ takes unions of one member of each family. Write $\uparrow F$ for the up-closure of $F$ in its own cube.

For $X\subseteq V$ let $[X]_F$ consist of all $W\subseteq V$ containing exactly the same $F$-rows as $X$. On $\uparrow F$ this amounts to equality of the largest contained row when $F$ is union-closed. For each positive integer $k$ put
$$
 T_k(F)=\{X\in\uparrow F:|[X]_F|\le k\},\quad
 t_k(F)=|T_k(F)|/2^{|V|},\quad h_F=|\uparrow F|/2^{|V|}.
$$
In particular $T_1(F)$ is the [largest increasing part](quarter.md#2-the-split-and-the-certificates) $I(F)$ for union-closed $F$. Write $x_F=t_1(F)$.

**Lemma.** For every stable pair on the same cube and every $k$,
$$
 T_k(A)\vee B\subseteq T_k(B),\qquad
 t_k(A)h_B\le t_k(B). \tag{3}
$$
Indeed, if $Y\in B$ then every $W\in[X\cup Y]_B$ contains $Y$. Map such a $W$ to $W\setminus(Y\setminus X)$. This is injective since the deleted set is fixed and always present. For $R\in A$ we have $Y\cup R\in B$, so
$$
 R\subseteq W\ \Longleftrightarrow\ R\subseteq X\cup Y.
$$
Requiring in addition that $R$ avoid $Y\setminus X$ gives $R\subseteq W\setminus(Y\setminus X)$ exactly when $R\subseteq X$. This proves the class-size comparison and hence the inclusion. Apply the [union image inequality](README.md#1-size-of-a-family-of-unions) to obtain the product bound. Taking $X\in\uparrow B$ and $Y\subseteq X$ also shows $[X]_B\subseteq[X]_A$.

For the full family $P$ obtained from the two faces,
$$
 2t_{2k}(P)\ge t_k(A)+t_{2k}(B). \tag{4}
$$
For a lower point $X$ its class projects after deleting $i$ into $[X]_A$, with at most two lifts per point. For an upper point above $X\in\uparrow B$, the class contains only upper points and projects injectively into $[X]_B$. The two contributions in (4) are disjoint. See [the formal injections](../formal/Frankl/ClassRefinement.lean) and [the identification with the complementary generator classes](../formal/Frankl/BlockLevels.lean).

## 2. Local estimates

For any $F$ on an $n$-point ground set use
$$
 p_F=|F|/2^n,\quad S_F(u)=((n+u)|F|-2w(F))/2^n .
$$
The split satisfies $2S_P(L)=S_A(L+1)+S_B(L-1)$. A minimum split is stable, has $h_B<1/3$ by (1), and satisfies $2|U_j(A\cup B,V)|\ge2^{|V|}h_B$ for $j\in V$ by projection. All local estimates below assume only stability, this projection condition and $h_B\le1/3$.

Use the [50 estimates](signed.md#5-the-remaining-local-estimates) for the signed bound, including the earlier five and nineteen, and the [seven estimates from P21 through Z28](endpoint.md#1-an-upper-score-at-115). They account for $2737+332$ leaves. For P11 we already have $.2\,\mathrm{Q2}+.8\,\mathrm{Q9y}$, yielding $.0994<.1$ under $x_B\le1/9$. This implication is [proved in Lean](../formal/Frankl/DenseGap.lean).

Add the following 33 estimates for an upper face $F$. The letters B and D record the intended use in Section 3. In the table
$$
 l\le h_F\le r,\quad t_1(F)\ge a h_F,\quad
 t_2(F)\ge z h_F,\quad t_1(F)\le v
 \quad\Longrightarrow\quad S_F(u)\le c . \tag{5}
$$
For $a=z$ the second lower bound follows from the first.

| Rule | $u$ | $l$ | $r$ | $a$ | $z$ | $v$ | $c$ | Leaves |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B17a | 117/100 | 0 | 1/3 | 0 | 0 | 1 | 99/5000 | 291 |
| B17b | 117/100 | 0 | 1/3 | 1/40 | 23/400 | 1 | 33/2000 | 57 |
| B17c | 117/100 | 0 | 1/3 | 33/1000 | 7/100 | 1 | 23/2000 | 62 |
| B17d | 117/100 | 0 | 1/3 | 1/25 | 17/200 | 1 | 1/200 | 43 |
| B17e | 117/100 | 0 | 1/3 | 43/1000 | 19/200 | 1 | 1/500 | 55 |
| B17n | 117/100 | 1/64 | 1/3 | 23/500 | 1/10 | 1 | 0 | 62 |
| B17q | 117/100 | 0 | 1/3 | 9/250 | 3/40 | 1 | 39/5000 | 75 |
| B17t | 117/100 | 0 | 1/3 | 3/100 | 13/200 | 1 | 13/1000 | 86 |
| D17 | 217/100 | 0 | 1/3 | 3/25 | 3/25 | 23/200 | 73/800 | 24 |
| D17a | 217/100 | 0 | 1/3 | 0 | 0 | 23/200 | 47/500 | 58 |
| D17r | 217/100 | 0 | 1/4 | 0 | 0 | 1 | 9/125 | 12 |
| D17s | 217/100 | 0 | 3/10 | 0 | 0 | 1 | 79/1000 | 62 |
| D17t | 217/100 | 0 | 1/5 | 0 | 0 | 1 | 1/25 | 54 |
| D17v | 217/100 | 0 | 23/100 | 0 | 0 | 1 | 57/1000 | 12 |
| B40n | 7/5 | 1/64 | 1/3 | 11/100 | 11/100 | 1 | 0 | 21 |
| B40q | 7/5 | 0 | 1/3 | 6/125 | 1/10 | 1 | 79/5000 | 109 |
| B40r | 7/5 | 0 | 1/3 | 11/200 | 11/100 | 1 | 119/10000 | 88 |
| B40t | 7/5 | 0 | 1/3 | 39/1000 | 2/25 | 1 | 19/1000 | 60 |
| D40b | 12/5 | 0 | 1/3 | 0 | 0 | 3/50 | 129/1000 | 35 |
| D40r | 12/5 | 0 | 6/25 | 0 | 0 | 1 | 79/1000 | 14 |
| D40s | 12/5 | 0 | 3/10 | 0 | 0 | 11/50 | 23/200 | 18 |
| D40t | 12/5 | 0 | 11/40 | 0 | 0 | 11/50 | 13/125 | 26 |
| D40v | 12/5 | 0 | 8/25 | 0 | 0 | 11/50 | 51/400 | 37 |
| D40y | 12/5 | 0 | 1/3 | 0 | 0 | 11/50 | 67/500 | 37 |
| B60l | 8/5 | 0 | 1/3 | 7/200 | 2/25 | 1 | 33/1000 | 81 |
| B60n | 8/5 | 0 | 1/3 | 39/500 | 27/200 | 1 | 13/500 | 34 |
| B60q | 8/5 | 0 | 1/3 | 13/250 | 13/250 | 1 | 3/100 | 401 |
| B60s | 8/5 | 0 | 1/3 | 13/100 | 13/100 | 1 | 17/2500 | 26 |
| B60w | 8/5 | 0 | 1/3 | 1/8 | 17/100 | 1 | 17/2000 | 17 |
| D60q | 13/5 | 0 | 6/25 | 0 | 0 | 1 | 103/1000 | 7 |
| D60s | 13/5 | 0 | 3/10 | 0 | 0 | 9/40 | 4/25 | 7 |
| D60v | 13/5 | 0 | 1/3 | 0 | 0 | 11/100 | 859/5000 | 19 |
| D60y | 13/5 | 0 | 1/3 | 0 | 0 | 9/40 | 9/50 | 10 |

Here is the change to the [finite calculation](quarter.md#2-the-split-and-the-certificates) using the [delayed transfer inequality](../layers/README.md#4-the-score-and-five-certificates) and the minimum shadow order of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). For a shadow interval $[\ell,q]\subseteq[l,r]$ keep the monotone level sizes $t_1,\ldots,t_H$ with $H\ge2$ and impose
$$
 a\ell\le t_1\le\min(v,q),\qquad z\ell\le t_2,\qquad
 t_1\le t_2\le\cdots\le t_H\le q .
$$
These inequalities relax (5). Add $a\ell,z\ell,\min(v,q)$ to the common grid. On each piece of the affine objective, a maximal block of equal off-grid coordinates can move in either direction together until reaching a knot or another block. Choose a direction of nondecreasing objective. Repeating gives a grid maximum. The [trees](refinement/) subdivide with common endpoints retained on both sides. The [outward-rounded](projected.py) and [exact rational](projected_exact.py) calculations both give strict comparisons at [all 2,000 new leaves](check_refinement.txt).

We also use two [analytic supplements](../formal/Frankl/BlockScores.lean).

* For $h_F\le1/64$ and $x_F\ge.04h_F$, the full-height [boundary estimate](levels.md#2-bounding-the-boundary-by-height) gives $(2w(F)-n|F|)/2^n\ge6p_F-O/2^n$, with total class cost $O$. The [linear cost estimate](../formal/Frankl/OmissionCost.lean) at four gives $O/2^n\le3p_F+h_F/16$. Since $h_F\le25p_F$, $S_F(1.4)\le0$. This extends B17n and B40n to zero shadow.
* For $x_F\ge.115$, the [singleton estimate](endpoint.md#1-an-upper-score-at-115) gives
$$
 S_F(2.17)\le .585 h_F-.415x_F-\max(0,\min(x_F/2,1/4-x_F))
 \le73/800 .
$$
For the last step take $h_F\le1/3$ and split at $1/6$ and $1/4$. Thus D17 and D17a extend to all singleton densities.

## 3. Three lines from two successive deletions

Assume $s\ge7$. Make the minimum split into $A,B$, then split $A$ at its own minimum into $C,D$. Put
$$
 x=x_C,\quad h=h_D,\quad y=x_D,\quad a=x_A,\quad z=t_2(A).
$$
By the [increasing-part estimate](inside.md#1-how-the-two-faces-interact), (3) and (4),
$$
 hx\le y\le h\le1/3,\qquad 2a\ge hx+y,\qquad 2z\ge x+y. \tag{6}
$$
For a B rule it suffices by (3) to reach its two thresholds with $a,z$. For a D rule its lower threshold on $x_D/h_D$ is guaranteed by the same threshold on $x$, also valid after cross multiplication at $h_D=0$.

The [discrete estimates](levels.md#4-parity-and-the-dense-range) and [increasing-part bound](inside.md) give
$$
 p_C\le\min(1/3,7/30+x/2),\quad
 S_C(4)+\max(0,\min(1/30,19/240-x/2))<2/3.
$$
For the second inequality use $S_C(4)<2/3$ and the [first two alternatives](spectrum.md#2-from-the-singletons-to-the-original-family) at dimension at least six, since $5/16-p_C\ge19/240-x/2$. In dimension five, $32S_C(4)\le\min(21,12+|C|)$. Up to eight rows this is at most 20. From nine rows use [$32x\ge5$](../formal/Frankl/DenseSix.lean). Thus for $L\ge2$,
$$
 S_C(L+2)<L/3-\delta_L(x),\qquad
 \delta_L(x)=\max(0,\min(1/30,19/240-x/2))+(L-2)(1/10-x/2)_+ .
 \tag{7}
$$

The following are the three calculations. Each gives
$$
 S_D(L)+2S_B(L-1)\le r+\delta_L(x),\qquad
 S_P(L)<(L/3+r)/4=Q. \tag{8}
$$
The strict sign comes from (7) since $4S_P(L)=S_C(L+2)+S_D(L)+2S_B(L-1)$.

| $L$ | $r$ | $Q$ | Lean |
|---:|---:|---:|---|
| 2.6 | .232 | 103/375 | [five cases](../formal/Frankl/BlockLine60.lean) |
| 2.4 | 19/120 | 23/96 | [seven cases](../formal/Frankl/BlockLine40.lean) |
| 2.17 | 73/800 | 391/1920 | [five cases](../formal/Frankl/BlockLine17.lean) |

To reproduce the first inequality of (8), supplement the table with the following bounds. Interpolate $S_D(2.2)\le.1$ and $S_D(3)\le1/3$ to get $(7L-13)/24$ at 2.4 and 2.6. For B use $S_B(1.4)\le.0276$ from Q5 and P, $S_B(1.6)\le.03684$ from P and A18, and $S_B(1.6)\le.0255$ for $a\ge.11$ from H3x and A18.

Here is a finite subdivision independent of the Lean case splits. Partition $[0,1/3]^2$ for $h,y$ at every D upper bound. Drop boxes with $y_0>h_1$, using subscripts $0,1$ for left and right endpoints. Set $l'=\max(h_0,y_0)$ and $Y(x)=\max(y_0,l'x)$. For each B rule with thresholds $i,j$ take its two tests $2i\le l'x+Y(x)$ and $2j\le x+Y(x)$. Subdivide $[0,1/3]$ in $x$ at D lower thresholds and all the possible changes in these tests,
$$
 (2i-y_0)/l',\quad i/l',\quad 2j-y_0,\quad 2j/(1+l')
$$
omitting divisions by zero and cuts outside the interval. On each resulting $[x_0,x_1]$ take the least applicable bounds $b,d$ for B and D at $x_0$, using $h_1,y_1$ for D upper tests. They hold throughout by (6). Check $2b+d\le r+\delta_L(x_1)$ since the loss is nonincreasing. The [rational checks](check_refinement.py) cover 123, 141 and 210 boxes respectively. The minimum slack is zero for each line.

For instance at $L=2.17$, $.2\le h\le.23$, D17v and B17a give $d+2b=.0966$. For $x\le.155$ the loss covers $.0966-.09125$. For $x\ge.155$, (6) gives $a\ge.031$ and $z\ge.093$. B17t gives $d+2b\le.083$. This is also the logic of the [formal assembly](../formal/Frankl/BlockAssembly.lean).

The middle line has a useful refinement. If $y\ge.22$, then $a\ge.11$ by (6), so $S_B(1.4)\le0$ from B40n. If $y\le.22$, the 106 boxes in this range have slack at least $1/1875$. Therefore $r$ can be replaced by $79/500$ in that branch. In particular
$$
 S_B(1.4)\le0\qquad\text{or}\qquad S_P(2.4)<479/2000.
$$
This alternative is used in the [quantitative stability theorem](concentration.md).

## 4. Interpolation and induction

Let $R=2^s/m$ and $E(P)=2w(P)-J(m)$. We want $E(P)>C_*m$. The [density one fifth argument](endpoint.md) covers $R\le5$ and all families on six points with $m\ge10$. The [discrete bounds](levels.md#4-parity-and-the-dense-range) exclude smaller dimensions. For $5\le R\le39/5$ apply (8) in table order on consecutive intervals with endpoints
$$
 5,\quad57/10,\quad32/5,\quad39/5 .
$$
Then $E(P)/m>\log R+L-QR$, a concave function on each interval. At $32/5$ both incident expressions equal $C_*$ exactly. At the other three endpoints use the respective lower bounds $65/28,118/47,649/219$ for the logs. They follow by integer powers and suffice for $709/200>C_*$, using $(16/5)^{87}<2^{146}$. See [the endpoint checks](../formal/Frankl/BlockKnots.lean).

For $R\ge39/5$ write $a=|A|,b=|B|$ anew. Then
$$
 E(P)-E(A)\ge(709/200)b . \tag{9}
$$
For $b=0$ this is exact. For $R\ge16$ or $h_B\le1/11$ the [sparse estimates](signed.md#4-uniform-estimates-for-sparse-faces) give $4b$. Otherwise $a/b\le1/h_B\le11$ by the union image bound. On each of the [fifteen intervals](signed.md#5-the-remaining-local-estimates) with right endpoint $v$, use the applicable bound $D$ at $u=3/2$. As in [the adjacent-row argument](adjacent.md#3-bounds-at-a-deletion), check
$$
 5/2+\log R-v\log(1+1/v)-D(1+v)R/2\ \ge709/200
$$
at $R=39/5,22$. This suffices by concavity, $S_B(3/2)\le D$ and monotonicity of $t\log(1+1/t)$. See [the formal calculation](../formal/Frankl/BlockTail.lean).

Induct on $s$. For $10\le m\le12$ use [$w\ge4m-5$](triples.md) and integer powers. If $a\ge10$, apply induction to $A$, then (9). When $a\le9$ and $m\ge13$ we have $a/b\le9/4$. For $39/5\le R\le8$ the last calculation with $v=9/4,D=.03$ and $\log(13/9)\le8/15$ gives $3.87b$ at both endpoints. From $R=8$ on use [the signed rate](adjacent.md#3-bounds-at-a-deletion) $3.87b-.074a$. In either case
$$
 E(A)+3.87b-.074a>(709/200)(a+b).
$$
Indeed the difference increases with $b$, so set $b=13-a$. Use $E(A)\ge4(a-1)$ for $a\le4$ and $E(A)\ge8a-12-J(a)$ for $5\le a\le9$, from the [small counts](quarter.md). It suffices by concavity to check $a=0,4,5,9$ using $\log5\le7/3$ and $\log9\le3.17$. This [closes the induction](../formal/Frankl/BlockBase.lean).

In integers (2) is equivalent to
$$
 (16m)^{15m}2^{28m}<5^{15m}2^{30w(P)}.
$$
[SharpGlobal](../formal/Frankl/SharpGlobal.lean) proves this form, the lower bound, the exact infimum on finite families of subsets of the natural numbers, nonattainment and the nine-row obstruction.
