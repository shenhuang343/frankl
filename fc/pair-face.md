# Forcing a marked half from 55/64 of a face over a pair

**AI research draft without independent human peer review.** [中文](pair-face-zh.md) · [Lean theorem](../formal/Frankl/PairFiftyFive.lean) · [Grid inequality](../formal/Frankl/PairGridBound.lean) · [Integer checks](check_pair_face.py) · [Scope](verification.md#density-over-a-pair)

Let $p,q$ be distinct marks outside a finite set $W$, and put $V=W\cup\{p,q\}$. For any finite family $P$ of finite sets let $\langle P\rangle$ contain all unions of subfamilies, including the empty union. Count just the rows
$$
 A=\{X\subseteq W:X\cup\{p,q\}\in\langle P\rangle\}.
$$

**Theorem.** If $64|A|\ge55\cdot 2^{|W|}$, then every finite union-closed family $H$ containing $P$ satisfies
$$
 \boxed{\quad \exists i\in V,\qquad 2|\{X\in H:i\in X\}|
               \ \ge\ |H\cup\{\varnothing\}|.\quad} \tag{1}
$$
In particular $P$ is Frankl-complete (FC) on $V$. It suffices to count the given rows alone. For $H$ itself the majority is strict if the empty row is absent, or if no internal row has size one or two. A failed prescription must violate this density test on every choice of the two marks and every subground $W$ disjoint from them in the marked set.

The required rows can occupy just $55/256$ of the whole cube when concentrated over a pair. Rows missing either of the marks are unrestricted. The conclusion can require a mark of $W$. In the eight-mark example in Section 5 both $p$ and $q$ occur in only 879 of 1,776 rows.

**Sharp small cases.** The least sufficient numbers of such rows on two through eight marks are respectively
$$
 1,\ 2,\ 4,\ 7,\ 14,\ 28,\ 55 .
$$
For the matching failures take the empty row and the following intervals of binary row masks on two through seven marks, using the highest two bits for $p,q$.

| Marks | Nonempty rows |
|---|---|
| 2 | none |
| 3 | $7$ |
| 4 | $13,\ldots,15$ |
| 5 | $26,\ldots,31$ |
| 6 | $51,\ldots,63$ |
| 7 | $101,\ldots,127$ |

These are among the [small extremizers](seven-density.md). On $7+k$ marks give every nonempty row of the last family arbitrary subsets of the $k$ extra marks, retaining just one empty row. The [enlargement lemma](../formal/Frankl/SevenObstruction.lean) gives a failure with $27\cdot2^k$ rows over the pair, a fraction $27/32$ of that face. This proves sharpness also for eight marks. The [217/256 criterion](pair-density.md) reduces the gap from this construction to $1/256$ and gives the sharp counts for nine and ten marks. The general Frankl conjecture is open in this work.

## 1. Reduction to increasing families

For an increasing family $D$ in a cube, use uniform probability on that cube. Define
$$
 h=\Pr(D),\qquad d_i=\Pr(D,\ i\in X)-\Pr(D,\ i\notin X),\qquad
 s=\sum_i d_i,\qquad T=\sum_i d_i^2 .
$$
Then $0\le d_i\le\min(h,1-h)$. Use $s(D)$ and $T(D)$ when the family needs specifying. For weights $w$ write $L(D)=\sum_i w_i d_i$ on the varying coordinates.

It suffices by the [single-face criterion](README.md#1-the-criterion) to give one positive vector such that, for each $i\in V$ and each increasing $D\subseteq2^{V\setminus\{i\}}$ containing the prescribed rows through $i$ with $i$ removed,
$$
 L(D)\ge w_i(1-h). \tag{2}
$$
Indeed the corresponding test has the full lower face avoiding $i$. We use only the prescribed rows $X\cup\{p,q\}$ for $X\in A$. Applying completeness to $H\cup\{\varnothing\}$ gives (1). When no internal short row occurs, apply the [strict-majority estimate](atoms.md#1-a-quantitative-strict-inequality).

For $i\in W$ put $v_i=1-\Pr(A\mid i\in X)$, the missing fraction on that half of the face. Our weights are
$$
 w_p=w_q=270,\qquad
 w_i=Q(v_i),\qquad Q(v)=\max(144,\min(180,185-160v)).
$$
The key is to pay more for directions in which the prescribed face is more nearly filled. The proof does not assume that $A$ is increasing.

## 2. An inequality for the first two moments

We give a symmetric function $F$ on $[0,1]$ satisfying
$$
 s+T\ge F(h),\qquad
 F(u)\ge
 \begin{cases}
 31u/8-4u^2 & 0\le u\le1/8,\\
 27/64+15y/4-14y^2,\quad y=u-1/8 & 1/8\le u\le9/64 .
 \end{cases} \tag{3}
$$

**Induction.** Split $D$ in one direction into increasing sections $B\subseteq C$ of densities $x=h-d,\ z=h+d$. The splitting direction has imbalance $d$. Every other imbalance is the mean of the two corresponding imbalances. Hence
$$
 s=d+\frac{s(B)+s(C)}2,\qquad
 T=d^2+\frac{T(B)+T(C)}2-\frac14\sum_j(d_j(C)-d_j(B))^2.
$$
The sum subtracted before multiplication by $1/4$ is at most $\min(2d(1-2d),d)$. Indeed, for $f$ the indicator of $C\setminus B$ of mean $2d$, its components along the orthonormal signs $2\mathbf1_{j\in X}-1$ have exactly this sum of squares. Project either $f-2d$ or $(f(X)-f(\bar X))/2$ on the signs. The first squared norm is the variance, and the second is $d-\mathbb E[f(X)f(\bar X)]/2\le d$. Here $\bar X$ is the complementary input.

Thus induction from $F(0)=F(1)=0$ requires just
$$
 F((x+z)/2)\le \frac{F(x)+F(z)}2
      +\max(3d/4+d^2,d/2+2d^2),\qquad d=(z-x)/2,\quad 0\le x\le z\le1. \tag{4}
$$

**Grid.** For $0\le i\le32$ the integers $a_i$ in order are

```text
   0  358  636  894 1072 1315 1484 1646
1728 1954 2100 2245 2320 2465 2532 2586
2560 2764 2888 3002 3040 3150 3192 3236
3200 3312 3344 3372 3328 3352 3296 3224
3072
```

Put $a_{64-i}=a_i$. Interpolate $P(i)=a_i+40i^2$ linearly between consecutive integers on $[0,64]$. Define
$$
 F(u)=P(64u)/4096-40u^2.
$$
The reflection identity follows since $P(64t)-P(64(1-t))$ is linear with the required values at the nodes. For $i\le8$, $a_i\ge248i-4i^2$. The first bound of (3) follows by chord interpolation of the convex quadratic $248t+36t^2$. For the second bound both endpoints agree with $F$ and the difference is $26y(1/64-y)$.

Put $J(t)=\min(39t^2-96t,38t^2-64t)$. The table satisfies
$$
 \begin{split}
  2P(i)&\le P(i-1)+P(i+1) &&(1\le i<64),\\
  2\big(P(i)+P(j)-P(\lfloor (i+j)/2\rfloor)-P(\lceil (i+j)/2\rceil)\big)
       &\ge J(j-i) &&(0\le i\le j\le64).
 \end{split} \tag{5}
$$
These are 63 and 2,145 integer checks, respectively, proved [in the Lean kernel](../formal/Frankl/PairNodes.lean) and independently checked [here](check_pair_face.py).

**Between grid points.** For real $0\le a\le b\le64$ round both endpoints down after adding the same uniform number in $[0,1)$. The resulting integers $I,J'$ have means $a,b$ and $\mathbb E P(I)=P(a)$, $\mathbb E P(J')=P(b)$. Their difference is a rounding of $b-a$ to its two neighbouring integers. The quadratic defining $J$ switches at 32, so $J$ is convex on each unit interval. Also $P$ is convex by (5). Taking expectations in (5), with the middle two values averaging to $P((I+J')/2)$, gives
$$
  2(P(a)+P(b)-2P((a+b)/2))\ge J(b-a).
$$
Taking $a=64x,\ b=64z$ gives (4). The [formal proof](../formal/Frankl/PairRounding.lean) uses the three possible rounded pairs and their weights directly.

[Projection bound](../formal/Frankl/PairBessel.lean) · [Supporting lines](../formal/Frankl/PairChords.lean) · [Grid estimates](../formal/Frankl/PairGridEnergy.lean) · [Induction](../formal/Frankl/PairGridBound.lean)

## 3. The tests in the two distinguished directions

Test $p$ in (2), splitting $D$ at $q$ into $D_0\subseteq D_1$ on $W$. The cost at $q$ cancels the size of $D_0$, whose other costs are nonnegative. Thus, writing $u=1-\Pr(D_1)$, it suffices to show
$$
 L(D_1)\ge540u.
$$
We have $A\subseteq D_1$, so $0\le u\le9/64$. In the rest of this section $d_i,s,T$ refer to $D_1$. The missing fraction of $D_1$ on $i=0$ is $u+d_i$. The two missing fractions of $A$ sum to at most $9/32$. Hence
$$
 v_i\le9/32-u-d_i,\qquad w_i\ge\min(180,140+160u+160d_i). \tag{6}
$$

For $u\le1/8$ the second argument of the minimum is at most 180. Thus $L\ge144s$ and $L\ge(140+160u)s+160T$. If $s\ge4u$ the first suffices. Otherwise (3) and symmetry give
$$
 L-540u\ \ge\ (20-160u)(4u-s)\ \ge\ 0.
$$

Suppose $1/8\le u\le9/64$. At $d_i=0,u$ respectively the minimum in (6) is $140+160u,180$. Its chord on $0\le d_i\le u$ gives
$$
 uL\ge u(140+160u)s+160(1/4-u)T.
$$
We also have $s\ge4u-1/8$ from the binary edge profile, detailed below. The coefficient of $s$ after replacing $T$ by $(s+T)-s$ is nonnegative. Substituting this bound on $s$ and the second lower bound of (3) for $s+T$ yields
$$
  u(L-540u)\ \ge\ 2880(u-1/8)^3\ \ge\ 0.
$$
The test for $q$ follows by symmetry.

[Conditional counts](../formal/Frankl/PairFinance.lean) · [Clipping and the cubic remainder](../formal/Frankl/PairAdvance.lean)

## 4. The other directions

We recall the needed [binary edge bound](../formal/Frankl/RatioProfile.lean). The normalized boundary at missing fraction $u$ is at least $\phi(u)$, where $\phi(1-u)=\phi(u)$ and $\phi(u)=u+\phi(2u)/2$ for $u\le1/2$, starting at $\phi(0)=0$ on dyadics. Only dyadic inputs occur. We use $\phi(u)\ge u,2u,3u$ up to $1/2,1/3,1/6$ respectively, and $\phi(u)\ge1/2$ on $[1/6,5/6]$. For $1/4\le u<1/2$, two steps give $4\phi(u)=2+\phi(4u-1)$. In particular $\phi(u)\ge3u-1/4$ up to $9/32$ on this interval. One more doubling gives $\phi(u)\ge4u-1/8$ on $[1/8,9/64]$ as used above.

Now test $i\in W$. Split the increasing $D$ into four sections according to $p,q$, with densities $x,y,z,1-u$ in order $00,01,10,11$ and normalized boundaries $r,m,t,s$. Thus
$$
 0\le x\le y,z\le1-u,\qquad 0\le u\le v_i\le9/32,\qquad w=w_i\le Q(u).
$$
Indeed the last section contains the section of $A$ through $i$. The two distinguished directions together contribute $540(1-u-x)$ to four times the cost. The other weights are at least 144. Thus (2) follows from
$$
 (3+u)w\le540(1-u)+(w-540)x+wy+wz+144(r+m+t+s). \tag{7}
$$

If $x\le1/2$, $r\ge x$, and $(w-540)x+wy+wz+144r\ge0$. It remains to check $(3+u)Q(u)\le540(1-u)+144s$. The following lower bounds on $s$ follow by doubling. The last column gives the resulting margin for $Q(u)=185-160u$, except in the first row where $Q(u)=180$.

| $u$ | Lower bound | Margin |
|---|---|---|
| $[0,1/32]$ | $5u$ | $0$ |
| $[1/32,1/16]$ | $3u+1/16$ | $160u^2+187u-6$ |
| $[1/16,1/8]$ | $2u+1/8$ | $160u^2+43u+3$ |
| $[1/8,1/4]$ | $u+1/4$ | $160u^2-101u+21$ |
| $[1/4,9/32]$ | $3u-1/4$ | $160u^2+187u-51$ |

The four quadratics attain their minima on the indicated intervals at the left, left, right and left endpoints respectively, all nonnegative. On the last interval we must also test 144, giving $72-252u>0$.

If $x\ge1/2$ the first three missing fractions lie between $u$ and $1/2$. Each of $r,m,t$ is at least $3u/2$, using $2v$ up to $v=1/3$ and $1/2$ thereafter. Also $s\ge2u$. Since $3w\le540$, the three terms involving $x,y,z$ in (7) are at least $(3w-540)(1-u)$. This leaves a margin at least $(936-4w)u\ge0$. This proves (7) and completes the theorem.

[Profile estimates](../formal/Frankl/PairMargins.lean) · [Price bounds](../formal/Frankl/PairPrices.lean) · [Four sections](../formal/Frankl/PairFourCosts.lean) · [Simultaneous certificate](../formal/Frankl/PairJoint.lean)

## 5. Which mark can reach half?

On eight marks take the empty row and masks 201 to 255. These are exactly 55 nonempty rows over the high pair. For each of the two high bits use four copies of the test containing this family and the full face missing that bit. Give each direction its own three exterior labels. In the four copies omit label masks $1,2,3,4$ of that group, keeping every other label. Give the full exterior label set all 256 rows. These fibres are closed under unions, since omitted masks intersect and each test contains all internal rows.

The result has 1,776 rows with counts
$$
 892,\ 892,\ 892,\ 919,\ 928,\ 928,\ 879,\ 879.
$$
Thus neither of the two fixed columns reaches 888. The [separate script](check_pair_face.py) checks every pairwise union in this example, every allowed test for the prescribed faces with $|W|\le4$, and both moment bounds on all increasing families through dimension six. The [output](check_pair_face.txt) is independent of the Lean proof.

## 6. A shorter proof at 7/8 without an integer table

For $|A|/2^{|W|}\ge7/8$ one may take $w_p=w_q=33$ and $w_i=22-16v_i\in[18,22]$. Here is the alternative moment inequality. For $t=\min(h,1-h)$ set
$$
 G(h)=\min\{37t/8-4t^2,\ 5/16+3t/2+t^2,\ 5/8+t/2\}.
$$
Then $5s/4+T\ge G(h)$. In the induction of Section 2 the required bound becomes
$$
 2G(x)\le G(x-d)+G(x+d)+2\max(d+d^2,3d/4+2d^2)
 \quad(0\le d\le x\le1/2)
$$
by reflection. Put $a=x-d,\ b=1-x-d$. The three pieces of $G$ on the left half change at $1/8,1/4$. Directly $G(v)\ge3v$ on $[0,1/4]$.

* If $d\ge1/4$, use $G(a)\ge3a$. For $b\le1/4$ use $G(b)\ge3b$, leaving a margin at least $4(1/2-d)^2+3/4-d/2-x$. For $b\ge1/4$ use $G(b)=5/8+b/2$, leaving at least $3(x-d)/2+4(d-1/4)^2+3(d-1/4)/2$.
* Assume $d\le1/4$ and $a\ge1/8$. On $[1/8,1/2]$ the function is increasing and 2-Lipschitz. This suffices if $b\ge x$. Otherwise $x\ge3/8$, $b\ge1/4$, and the loss on the right is at most $d/2$. On the left it is at most $d/2+(3/2)\max(1/4-a,0)\le5d/4$.
* Finally $d\le1/4$ and $a\le1/8$. At the point being checked, replace $G(x-d)$ by the first quadratic and $G(x+d)$ by one of the three polynomials or a reflection attaining the minimum there. These replacements majorize $G$ throughout $[0,1]$ and preserve the value at this point. Including $2(d+d^2)$, the new right side is a concave quadratic in $d$ since its quadratic coefficient is at most $-4+1+2$. It suffices to check the original inequality at $0,\min(x,1/4)$. The first endpoint is immediate, and $d=1/4$ was covered above. At $d=x\le1/4$ the margins on the intervals cut out by $1/16,1/8$ are $2x-6x^2$, $(1/8-x)(5/2-14x)$ and zero.

For a distinguished direction, the other prices satisfy $w_i\ge18+16u+16d_i$ with $u\le1/8$. If $s\ge4u$ the floor pays $66u$. Otherwise the moment bound leaves at least $(2-16u)(4u-s)$ above $66u$. In the auxiliary test (7) replace $540,144$ by $66,18$. At $x\le1/2$ it suffices to check $18s\ge40u-16u^2$ for $u\le1/4$, which follows from $\phi(u)\ge\min(4u,1/4+u)$. At $x\ge1/2$ use $r,m,t\ge u$ and $s\ge2u$, leaving at least $(90-4w)u$.

[Curve](../formal/Frankl/PairArc.lean) · [Endpoint cases](../formal/Frankl/PairSecant.lean) · [Induction step](../formal/Frankl/PairBellman.lean) · [Moment bound](../formal/Frankl/PairGradient.lean) · [Lean theorem](../formal/Frankl/PairThreshold.lean)
