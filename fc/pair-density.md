# A 217/256 density criterion over two marked elements

**AI research draft without independent human peer review.** [中文](pair-density-zh.md) · [Lean](../formal/Frankl/PairDensity.lean) · [Arithmetic and flow checks](check_pair_density.py) · [Scope](verification.md#the-217256-bound)

Fix a finite marked set $V=W\cup\{p,q\}$ with $p,q$ distinct and outside $W$. Let $P$ be a finite family of finite sets, possibly using other elements. Count the internal unions containing the fixed pair, with the pair removed,
$$
 A=\{X\subseteq W:X\cup\{p,q\}\in\langle P\rangle\}.
$$

**Theorem.** If $256|A|\ge217\cdot 2^{|W|}$, every finite union-closed family $H$ containing $P$ satisfies
$$
 \exists j\in V,\qquad 2|\{X\in H:j\in X\}|\ge |H\cup\{\varnothing\}|.
$$
Thus $P$ is Frankl-complete on $V$. The conclusion is strict relative to $|H|$ if $H$ lacks the empty set or has no singleton or pair contained in $V$. The same test works on every smaller marked set. It suffices to use the given rows alone in the count.

This lowers the [55/64 bound](pair-face.md) by $3/256$. It gives the following **exact minimum sufficient counts**.

| Number of marks | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| Rows over the pair | 1 | 2 | 4 | 7 | 14 | 28 | 55 | 109 | 217 |

Round $217\cdot 2^{|W|}/256$ up. For failures one below, use the [earlier examples](pair-face.md) and [enlarge](../formal/Frankl/SevenObstruction.lean) the seven-mark example. On $7+k$ marks it has $27\cdot 2^k$ rows over the pair. Failure here concerns the marked set. A union-closed extension can still have a frequent exterior element. The Frankl conjecture remains open in this work.

## 1. Two inequalities on the smaller cube

Use the notation and [moment bound](pair-face.md#2-an-inequality-for-the-first-two-moments) of the preceding proof. For any increasing family $D$ in a cube, let $u=1-\Pr(D)$ under uniform measure. Write
$$
 d_i=\Pr(D,\ i\in X)-\Pr(D,\ i\notin X),\quad
 s=\sum_i d_i,\quad T=\sum_i d_i^2,\quad L(D)=\sum_i w_i d_i .
$$
All sums run over varying directions. We use $0\le d_i\le u$ and the normalized boundary inequality $s\ge\phi(u)$. Here $\phi$ is the [binary profile](pair-face.md#4-the-other-directions).

Take $w_p=w_q=270$ and $135\le w_i\le180$ otherwise. By the [single-face criterion](README.md#1-the-criterion) the following suffice.

1. For every increasing $D\supseteq A$ in the cube on $W$, prove $L(D)\ge540u$.
2. For each $i\in W$ and every increasing $D$ on $W\setminus\{i\}$ containing $\{X\setminus\{i\}:i\in X\in A\}$, prove
$$
 u\le 1/3,\qquad (3+u)w_i\le540(1-u)+L(D). \tag{1}
$$

For the first reduction split a test at $p$ along $q$. The weight of $q$ cancels the lower section's size, leaving the first inequality for the upper section. Interchange the pair for the other test.

For the second reduction let $x,y,z,1-u$ be the densities of the four sections of a test at $i$, ordered $00,01,10,11$ at $p,q$, with $D$ last. Write $r,m,t,s$ for the boundaries. We have $x\le y,z\le1-u$. Four times the test margin is at least
$$
 540(1-u)-(3+u)w_i+L(D)
 +(w_i-540)x+w_i(y+z)+135(r+m+t).
$$
If $x\le1/2$, then $r\ge x$ and the second line of terms contributes at least $(3w_i-405)x\ge0$. If $x\ge1/2$, then $r,m,t\ge3u/2$ and $s\ge2u$ by the profile. Use $L(D)\ge135s$ and $(3w_i-540)x\ge(3w_i-540)(1-u)$ to obtain at least $(135\cdot13/2-4w_i)u\ge0$.

This proves sufficiency. Apply completeness to $H\cup\{\varnothing\}$. All weights are positive, so [the strict-majority estimate](atoms.md#1-a-quantitative-strict-inequality) gives the other assertion.

[Lean reduction](../formal/Frankl/PairRecipe.lean) · [Four sections](../formal/Frankl/PairLiftCosts.lean) · [Test transfer](../formal/Frankl/PairTransfer.lean)

## 2. Choosing one vector for all tests

Write
$$
 v_i=1-\Pr(A\mid i\in X),\qquad K=\max(\{0\}\cup\{v_i:i\in W\}).
$$
The two missing fractions of $A$ at a coordinate sum to at most $39/128$. Hence $K\le39/128$. In the first test, the missing fraction of $D$ on the lower half is $u+d_i$. In the second, its missing fraction is at most $v_i$. Thus
$$
 \begin{aligned}
  &u\le39/256,\qquad v_i\le39/128-u-d_i &&\text{in the first test},\\
  &u\le v_i &&\text{in the second test}.
 \end{aligned} \tag{2}
$$
These statements use no monotonicity of $A$.

The same choice applies to all coordinates, according to $K$. Put $w_i=Q(v_i)$, with $B$ a lower bound for $Q$.

| Case | Range of $K$ | $B$ | $Q(v)$ |
|---|---|---|---|
| I | $[0,93/512]$ | $1647/10$ | $\max(B,\min(180,755/4-160v),R(v))$ |
| II | $(93/512,2/9]$ | $1080/7$ | $\max(B,\min(180,375/2-160v))$ |
| III | $(2/9,39/128]$ | $135$ | $B$ |

Here $R(v)=180-(378/5)v$ up to $1/6$ inclusive and zero afterwards. The three functions are nonincreasing. A large $K$ allows a lower floor since it forces $u$ to be small in the first test.

## 3. The second test

By (2), $u\le K<1/3$, $w_i\le Q(u)$ and $L(D)\ge Bs$. It suffices to show
$$
 540(1-u)+Bs-(3+u)Q(u)\ge0. \tag{3}
$$
In case III use $s\ge2u$. In cases I and II use the following table, stopping at the upper bound for $K$.

| Interval | Lower bound for $s$ | Minimum endpoint for the clipped term in I | In II |
|---|---|---|---|
| $[0,1/32]$ | $5u$ | left | left |
| $[1/32,3/64]$ | $4u+1/32$ | right | right |
| $[3/64,7/128]$ | $3u+5/64$ | right | left |
| $[7/128,1/16]$ | $u+3/16$ | right | right |
| $[1/16,1/8]$ | $2u+1/8$ | left | left |
| $[1/8,1/6]$ | $3u$ | left | left |
| $[1/6,2/9]$ | $1/2$ | right | right |

In the second through fourth rows use $\phi(u)=4u+\phi(1-16u)/16$. At $v=1-16u$ the lower bounds needed are $1/2,v+1/4,3v$, respectively. The other rows follow from the profile by doubling.

For the floor $B$ substitute $\min(3u,1/2)$ for $s$ and check the endpoints including $1/6$. For $R$ use $s\ge3u$ up to $1/6$, giving a margin at least $9u/10+378u^2/5$. For the clipped term, each margin is affine or quadratic. The derivative is nonnegative at the listed left endpoints or nonpositive at the listed right endpoints. Substitution gives nonnegative values. The smallest positive minimum in I is $1/320$ at $1/16$.

[Profile](../formal/Frankl/PairSmallPrices.lean) · [Floors](../formal/Frankl/PairSchedules.lean) · [Remaining terms](../formal/Frankl/PairCharges.lean)

## 4. The first test

**Case III.** From (2), $u<39/128-2/9<1/12$. The profile gives $s\ge4u$, so $L(D)\ge135s\ge540u$.

**Case II.** We have $u<39/128-93/512=63/512$. Since $u+d_i\le2u\le33/128$, (2) gives
$$
 w_i\ge555/4+160u+160d_i.
$$
If $s\ge7u/2$ the floor suffices. Otherwise use the [grid function](pair-face.md#2-an-inequality-for-the-first-two-moments) $F$ to get
$$
 s+T\ge F(u)\ge(983/256-7u/2)u.
$$
In fact with the same piecewise linear $P$ as in that proof, $4P(i)\ge983i+146i^2$ for $i=0,\ldots,7$. Interpolate the convex right side. On $[7/64,63/512]$ the difference $F(u)-(983/256-7u/2)u$ is concave with endpoint values $389/16384$ and $499/524288$. Consequently
$$
 L(D)/160\ge s+T-(17/128-u)s\ge27u/8,
$$
as required.

**Case I.** By (2),
$$
 w_i\ge\min(180,140+160u+160d_i).
$$
For $u\le9/64$ this and the floor $B\ge144$ are exactly the bounds used in [the earlier proof](pair-face.md#3-the-tests-in-the-two-distinguished-directions). For $9/64\le u\le39/256$ one has $v_i\le21/128<1/6$. The extra term $R$ now yields
$$
 L(D)\ge\big(180-(378/5)(39/128-u)\big)s+(378/5)T .
$$
We combine two estimates
$$
 s+4T\ge5u(1-u),\qquad s\ge8u/3+1/16.
$$
The first follows by [reflection](quarter.md#5-a-bound-from-reflection). For the second put $v=8u-1\in[1/8,7/32]$. Doubling and reflection give $8\phi(u)=8u+2+\phi(v)$. We need $\phi(v)\ge5v/3+1/6$. Up to $1/6$ use $3v$. Above it use $\phi(v)=2v+\phi(1-4v)/4$ with $\phi(1-4v)\ge\min(3(1-4v),1/2)$. This gives the desired inequality on both pieces.

Substitute the bound for $T$, then the one for $s$ whose coefficient remains positive. With $a=39/256-u$ the resulting excess over $540u$ is at least
$$
 (1071/10)a^2+(51159/1280)a+7155/131072>0.
$$
This proves the first test and completes the theorem.

[Last interval](../formal/Frankl/PairLastArc.lean) · [Grid comparison](../formal/Frankl/PairMiddleArc.lean) · [Case I](../formal/Frankl/PairTopBills.lean) · [Cases II and III](../formal/Frankl/PairSideBills.lean) · [Independent output](check_pair_density.txt)
