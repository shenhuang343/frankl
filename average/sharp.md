# An exact six-row minimum and a mean size criterion with constant 1.71

**AI research draft without independent human peer review.** [中文证明](sharp-zh.md) · [Verification scope](verification.md#the-six-row-minimum) · [Local certificates](faces/) · [Lean reduction](../formal/Frankl/MeanTest.lean) · [Equality cases](../formal/Frankl/MeanMinimum.lean)

The [7/4 criterion](quarter.md) extends the argument and gives [further exact minima](triples.md).

Write $P$ for a finite union-closed family of distinct finite sets, $m=|P|$, $w=\sum_{X\in P}|X|$ and
$$
 G(P)=\frac wm-\tfrac12\log_2 m,\qquad J(x)=x\log_2 x,\qquad J(0)=0.
$$
All logarithms below are binary.

**Criterion.** Assume $P$ has a nonempty row. If
$$
 \frac wm\le \tfrac12\log m+\frac{171}{100},
 \qquad\text{or equivalently}\qquad 2^{100w}\le m^{50m}2^{171m},
 \tag{1}
$$
then some element occurs in at least half the rows. In (1) one can also use $m=|P\cup\{\varnothing\}|$, with the conclusion still referring to $P$.

This improves the [previous $8/5$ criterion](levels.md). The general Frankl conjecture remains open. The proof uses five local estimates checked by exact rational certificates. The Lean proof of (1) takes the local estimates as an explicit hypothesis.

## 1. The minimum under an internal condition

For every nonempty finite $S$, require
$$
 6\min_{i\in S}|\{Y\subseteq S:\exists X\in P,\ i\in X\subseteq Y\}|<2^{|S|}.
 \tag{2}
$$
The [internal row argument](truncation.md#1-internal-rows) gives (2) for every strict counterexample. Condition (2) passes to subfamilies, and every nonempty row has size at least three by applying it on that row.

**Theorem.** For union-closed families satisfying (2) with $m\ge5$,
$$
 \min G(P)=3-\tfrac12\log 6=1.7075187496\ldots
$$
The minimum is attained, up to relabeling and unused points, only by
$$
 \varnothing,\quad 134,\quad 234,\quad 1234,\quad 125,\quad 12345 .
 \tag{3}
$$
For $m\ne6$ in this range one has $G(P)>171/100$. In particular the minimum at cutoff five and the sufficient constant in (1) are different.

We will prove
$$
 2w\ge J(m)+m C(m),\qquad
 C(6)=5-\log3,\quad C(m)=171/50\text{ for }m\ne6 .\tag{4}
$$
The new step is to start the induction on sparse families already at reciprocal density $27/4$. A bound on the upper face with coefficient $3/2$ then pays part of the increase in $J$. This lets two affine estimates suffice over the entire dense range.

## 2. The local estimates

Use the [minimum shadow split](levels.md#1-splitting-at-a-minimum-shadow) of the internal rows in a ground of size $s=n+1$. Write $V$ for the remaining $n$ points, $N=2^n$, $A$ for the lower face and $B$ for the upper face stripped of the selected point. Set
$$
 a=|A|,\quad b=|B|,\quad h=|\uparrow B|,\quad T=2w(B)-nb,\quad
 S(u)=\frac{ub-T}{N}.
$$
Here $m=a+b$, $w=w(A)+w(B)+b$. Both faces are union-closed, $A\vee B\subseteq B$, $3h<N$ and $ah\le bN$ by [the union image inequality](README.md#1-size-of-a-family-of-unions).

The following form suffices for all five estimates. Allow any $A,B\subseteq 2^V$ such that $B$ is union-closed, $A\vee B\subseteq B$, $3h\le N$ and
$$
 2|\{Y\subseteq V:\exists X\in A\cup B,\ j\in X\subseteq Y\}|\ge h
 \quad (j\in V).\tag{5}
$$
Indeed projection onto $V$ identifies at most two points in the original shadow of $j$, which has size at least $h$ by minimality. See [MinimumColumn](../formal/Frankl/MinimumColumn.lean).

| Certificate | $u$ | Interval for $h/N$ | Upper bound on $S(u)$ | Leaves |
|---|---:|---:|---:|---:|
| [M5](faces/M5.json) | $5/2$ | $[0,1/3]$ | $19/100$ | 5 |
| [P](../layers/sections/P.json) | $3/2$ | $[0,1/3]$ | $3/100$ | 481 |
| [M3a](faces/M3a.json) | $3/2$ | $[1/6,1/5]$ | $21/1000$ | 51 |
| [M3b](faces/M3b.json) | $3/2$ | $[1/5,2/9]$ | $51/2000$ | 9 |
| [M3c](faces/M3c.json) | $3/2$ | $[2/9,4/17]$ | $57/2000$ | 10 |

Here is the reduction to the [delayed transfer bound (6)](../layers/README.md#4-the-score-and-five-certificates), following the ordering of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). The empty upper face gives zero. Complement $B$ in $V$ and assign each point of its down-closure to the intersection of all the complemented rows containing that point. For $j\in V$ the event on the zero face of $j$ used in the entry estimate is
$$
 E_j=\{y\subseteq V\setminus\{j\}:\nexists X\in A\cup B,\ j\in X,\ X\cap y=\varnothing\}.
$$
This increasing event has density at most $1-h/N$ by complementing in $V$ and using (5). On the down-closure it says exactly that the assigned row contains $j$ while the generator omits it. In fact the union of the $B$ rows disjoint from $y$ belongs to $B$, and adjoining any disjoint witness from $A\cup B$ preserves that property. This proves the identification in both directions. The [Lean event identity](../formal/Frankl/StopEvents.lean) records this step. All other ingredients of the delayed bound concern only the intersection-closed family and the cube. Thus no assumption about earlier or later sections is needed here.

For clarity, $x_j$ is the proportion of the entire cube in classes of size $j$, and $z_j=\sum_{k\le j}x_k$. At each leaf the indicated integer-weighted mixture of cuts gives the objective [(7) in the layer proof](../layers/README.md#4-the-score-and-five-certificates). Its maximum is taken on the common grid over nondecreasing $z_j$, within all ancestor splits. The two children include their common endpoint. Each term is affine between adjacent knots, and a block of equal non-grid coordinates can move to one of the adjacent knots without decreasing the objective. A common bound on the reward beyond the retained prefix is included. The open tail uses $2\sum_{i<j}\operatorname{popcount}(i)/j\le\log j$. Both the [upward-rounded integer pass](../layers/verify.py) and the [unrounded rational pass](../layers/exact.py) give the table. [Reproduction and exact maxima](check_mean.txt).

## 3. The two dense estimates

Write $R=2^s/m$. For $s\ge6$ we have $R\ge3$, and we claim
$$
 \frac{(s+7/2)m-2w}{2^s}\le\frac{307}{600},
 \qquad \frac{(s+5/2)m-2w}{2^s}\le\frac{13}{48}.\tag{6}
$$
For $L$ in either numerator, the corresponding score is half the lower face score at $L+1$ plus half of $S(L-1)$. The [previous discrete table](levels.md#4-parity-and-the-dense-range) bounds the normalized lower score at $9/2$ by $5/6$ from dimension five on. Indeed the bounds at dimensions five and six are $(21+9/2)/32$ and $(40+19/2)/64$. Subsequently use the bounds $2/3$ at 4 and $1/3$ on the density.

The first bound in (6) is therefore $(5/6+19/100)/2$. The second is $(307/600+3/100)/2$ from dimension seven on. At dimension six the unnormalized score at $5/2$ is at most $(21+12)/2+32(3/100)<17.5$, hence at most 17 by half-integrality. This is sufficient.

If a normalized score at $L$ is at most $D$, then $2w/m-\log m\ge\log R+L-DR$. Use (6) at the respective intervals
$$
 [3,83/20],\qquad [83/20,27/4].
$$
By concavity it suffices to check both endpoints of each. Lower bounds on the logarithms at the three knots are $19/12,41/20,157/57$, respectively, verified by raising to powers. The minimum margin over $171/50$ is at least $29/4800$.

## 4. Sparse increments

For $R\ge27/4$ we show
$$
 2(w(B)+b)\ge J(m)-J(a)+r b,\qquad
 r=\frac{171}{50},\quad\text{or}\quad r=\frac{343}{100}\ \text{if }a\le3b.\tag{7}
$$
Take $b>0$, the other case being immediate. First recall from the [class estimate (8)](levels.md#3-thirteen-rational-mixtures) that, for $qh\le bN$, the sum $O$ of omission bounds is at most $b(n-\log q)$.

* If $6h\le N$, choose $q=\max(a,6b)$, permitted by $ah\le bN$. Then $T\ge3b-O$. Shift the increment of $J$ from $a$ to $q$ by convexity, and bound it by the chord from $q$ to $7q/6$. This gives $J(m)-J(a)\le b(\log q+7\log(7/6))$. The available coefficient is $5-7\log(7/6)>343/100$.
* If $6h\ge N$ and $R\ge64$, take $q=\max(a,3b)$. The [long range calculation](levels.md#5-sparse-induction) gives $T\ge-2O/5$ and $J(m)-J(a)\le b(2\log q/5+3\log m/5+3/2)$. Since $n-\log m\ge5$, this gives $2+3-3/2=7/2$.

For the remaining range use $a\le cb$ and $S(u)\le d$ from the table below. We have
$$
 \begin{aligned}
 J(m)-J(a)&\le b(\log m+c\log(1+1/c)),\\
 2(w(B)+b)&\ge (n+2+u)b-dN,\qquad N/b\le(1+c)R/2 .
 \end{aligned}
$$
The first inequality uses monotonicity of $a\log(1+b/a)$, extended at zero. It remains to check
$$
 1+\log R+u-c\log(1+1/c)-d(1+c)R/2\ \ge r.\tag{8}
$$
For $27/4\le R\le32$ take $u=3/2$.

| $h/N$ | $c$ | $d$ | Upper bound on $\log(1+1/c)$ |
|---|---:|---:|---:|
| $[1/6,1/5]$ | $6$ | $21/1000$ | $51/229$ |
| $[1/5,2/9]$ | $5$ | $51/2000$ | $5/19$ |
| $[2/9,4/17]$ | $9/2$ | $57/2000$ | $20/69$ |
| $[4/17,1/3]$ | $17/4$ | $3/100$ | $18/59$ |
| $a\le3b$ | $3$ | $3/100$ | $5/12$ |

The first four $c$ follow from $ah\le bN$. For $32\le R\le64$ use $u=0$, $d=1/100$ from the [earlier proof](levels.md#3-thirteen-rational-mixtures), and $c=6$ or $3$ in the exceptional case. Use concavity in $R$ and the endpoint bounds in each row, taking $343/100$ for the last row. The minimum margin in the two tables of endpoint tests combined exceeds $1/1000$. This proves (7).

## 5. Initial counts and induction

Let $S$ be the top row, the union of all rows. When $m\ge5$ it has at least five points by the [discrete count bound](levels.md#4-parity-and-the-dense-range). With five rows the total is at least 15. Otherwise some point of $S$ occurs at most twice. The rows avoiding it form a union-closed family of at least three rows, so include a row of size at least four. Indeed the union of two distinct nonempty rows has this size or more. Together with the top row and two more nonempty rows this already gives $5+4+3+3=15$.

For six through eight rows $2w\ge8m-12$ from the same discrete table if $|S|\le7$. Otherwise use $w\ge8+3(m-2)$. In dimension at most five, $m\le9$ and $2w\ge8m-12$ also covers nine. These bounds prove (4) in the stated cases. For $m=6$ both sides of the required numerical comparison are 36.

Now induct on ground size. For $m\ge9$ and $s\ge6$, use Section 3 if $R\le27/4$. Otherwise split at a minimum shadow.

* For $a\le4$ the [small count estimate](truncation.md#5-sparse-families) and the class bound with $q=3b$ give $2w(A)\ge J(a)+4(a-1)$ and $2(w(B)+b)\ge J(b)+(4+\log3)b$. Use $J(m)-J(a)-J(b)\le m$ and $4(a-1)+(4+19/12)b\ge (1+171/50)m$. The worst case of the last comparison is $a=4,m=9$.
* For $a\ge5$ and $a\ne6$, add the induction hypothesis to (7) with $r=171/50$.
* For $a=6$, we have $b\ge3$. The extra $b/100$ in (7) pays the deficit $6(171/50-5+\log3)\le3/100$, using $3^{200}\le2^{317}$.

This gives (4). Equality at coefficient $171/50$ would imply $m^{50m}2^{171m}=2^{100w}$. Thus $m$ is a power of two, and comparing exponents yields $5\mid m$, impossible.

## 6. Identifying the minimizer

At six rows and total size 18 the top row $S$ has size at least five. Since $18<4|S|$ some point has degree at most three. Arguing as in Section 5 gives a distinct row $U$ of size at least four. The top, this row and at least three further nonempty rows already use $5+4+3\cdot3=18$. Consequently $|S|=5$, $|U|=4$ and the remaining rows are the empty set and three triples.

The triples have nine incidences among five points, so some point is missed by two of them, say $X,Y$. Their union has size four and must be $U$. The third triple $Z$ cannot lie in $U$, or there would be five internal rows on four points. Thus $X\cup Z=Y\cup Z=S$, forcing $Z=S\setminus(X\cap Y)$, since the right side has size three. This specifies (3) up to relabeling. Conversely, [the six-row check](inside.md#4-a-separate-obstruction-at-six-rows) proves that (3) satisfies (2), is union-closed and has total size 18. The [Lean classification](../formal/Frankl/SixUnique.lean) at six rows uses no input from Section 2.

## 7. Abundance

A strict counterexample has at least five rows by the [top row argument](levels.md#6-excluding-equality-and-returning-to-the-original-family). It satisfies (2). At six rows every degree would be at most two, so $w\le 2|S|$, while $w\ge|S|+12$. Thus $w\ge24$. At every other count the strict form of (4) suffices. Adjoining a missing empty set preserves strict failure, closure and total size. This proves (1) with both conventions.

The table shows necessary total sizes in a hypothetical strict counterexample. The columns marked missing use the count after adjoining the empty set.

| Original count | $8/5$ present | $8/5$ missing | $1.71$ present | $1.71$ missing |
|---:|---:|---:|---:|---:|
| 64 | 295 | 300 | 302 | 307 |
| 128 | 653 | 659 | 667 | 673 |
| 731 | 4647 | 4654 | 4728 | 4735 |
| 1024 | 6759 | 6766 | 6872 | 6879 |

## 8. A limit on a local shortcut

An [exhaustive check](all_faces.cpp) through dimension six gives $S(3/2)<0$ on every nonempty eligible upper face. This sign fails in dimension eight, even for an actual minimum shadow split of a family satisfying (2).

Take two fixed points and $k$ disjoint triples on the tail. The lower face consists of all unions of whole triples. The upper face contains both fixed points in every row, and on each triple it independently selects the empty set, a designated singleton or the whole triple. Then $n=2+3k$, $h=N/4$ and $b=3^k$. The two faces have the required closure properties. In the original cube the selected point and the two fixed points have shadow density $1/8$. Each triple point has at least this density because the triple itself is a row. Removing the selected point leaves the lower family, which satisfies (2) since a shadow on any subground requires a whole triple or is empty. This proves (2) by the [recursive test](minimum.md#7-exact-infimum-for-increasing-families).

The fixed points contribute two units to $T/b$. A triple contributes $2(0+1+3)/3-3=-1/3$. Thus
$$
 T/b=2-k/3,\qquad S(3/2)=\frac{3^k}{2^{2+3k}}\left(\frac k3-\frac12\right).
$$
At $k=2$ this is $3/512$. In particular even $T/b$ has no finite lower bound over these splits. All members of the example with the selected point contain both fixed points, and it gives no counterexample to Frankl's conjecture.
