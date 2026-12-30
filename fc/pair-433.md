# A sufficient fraction of 433/512 on the face above two marks

**AI research draft without independent human peer review.** [中文](pair-433-zh.md) · [Lean](../formal/Frankl/Pair433.lean) · [Arithmetic](check_pair_433.py) · [Verification](verification.md#the-433512-bound)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-fixed-pair.html) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1) · [PDF](../docs/fc-fixed-pair-v1.pdf)

Let $V=W\sqcup\{p,q\}$ with $p\ne q$. For a finite prescription $P$ count the internal unions containing both marks, after deleting them,
$$
 A=\{X\subseteq W:X\cup\{p,q\}\in\langle P\rangle\}.
$$

**Theorem.** If $512|A|\ge433\cdot 2^{|W|}$ then every finite union-closed extension $H$ of $P$ has some $j\in V$ with
$$
 2|\{X\in H:j\in X\}|\ge |H\cup\{\varnothing\}|.
$$
In particular $P$ is Frankl-complete on $V$. There is a strict majority in $V$ if $H$ lacks the empty set or has no singleton or pair contained in $V$. Any subfamily of $A$ meeting the numerical condition suffices.

This improves [217/256](pair-density.md) by $1/512$. Rounding the new bound up gives **433 rows on eleven marks and 866 rows on twelve**. The [matching examples](pair-limit.md) use 432 and 865 rows respectively. The conclusion concerns marked elements. The full union-closed sets conjecture remains open here.

## 1. Comparing two different sections

For an increasing family $D$ on a cube, use uniform probability and put
$$
 u=1-\Pr(D),\quad d_i=\Pr(D,i\in X)-\Pr(D,i\notin X),
 \quad s=\sum_i d_i,\quad T=\sum_i d_i^2,\quad L(D)=\sum_i w_i d_i .
$$
Here $0\le d_i\le u$ and $s\ge\phi(u)$ for the [binary edge profile](pair-face.md#4-the-other-directions). We set $w_p=w_q=270$. By the [two inequalities](pair-density.md#1-two-inequalities-on-the-smaller-cube) it suffices to choose $135\le w_i\le180$ on $W$ such that

* every increasing $D\supseteq A$ on $W$ satisfies $L(D)\ge540u$,
* for $i\in W$, every increasing $E$ on $W\setminus\{i\}$ containing $A_{i1}=\{X\setminus\{i\}:i\in X\in A\}$ satisfies, with $t=1-\Pr(E)$,
$$
 t\le1/3,\qquad (3+t)w_i\le540(1-t)+L(E).
$$

We call these the principal and auxiliary tests. The [strict conclusion](atoms.md#1-a-quantitative-strict-inequality) follows from positivity of all the weights.

Write $v_i=1-\Pr(A_{i1})$, $K=\max(\{0\}\cup\{v_i:i\in W\})$, and let $x_i$ be the missing fraction in the **upward closure** of the lower section $A_{i0}$. Put $a=79/256$. Counting omissions gives
$$
 x_i+v_i\le a,\quad t\le v_i,\quad
 u+d_i\le x_i,\quad u\le a/2,\quad u\le a-K. \tag{1}
$$
There is a further relation for each auxiliary test at $i$,
$$
 v_j+(x_i+t)/2\le a\qquad(j\in W\setminus\{i\}). \tag{2}
$$
Indeed, put the upward closure of $A_{i0}$ below $E$ in direction $i$. The resulting family contains $A$ and is increasing in every direction $j\ne i$. Hence on its lower $j$-section it misses at least its average missing fraction $(x_i+t)/2$. Count this together with the upper $j$-section omissions of $A$. The argument works for arbitrary $A$.

[Lower closure calculation](../formal/Frankl/PairLowerHull.lean) · [Combined count](../formal/Frankl/PairCrossCount.lean)

## 2. The weights

Use the row indexed by $K$ for every $i$. In the table $v=v_i$, $x=x_i$.

| Range of $K$ | Weight $w_i$ |
|---|---|
| $K>23/100$ | $135$ |
| $2/9<K\le23/100$ | $150$ |
| $95/512<K\le2/9$ | $\max(1080/7,\min(180,375/2-160v))$ |
| $41/256<K\le95/512$ | $Q(v,x)$ |
| $K\le41/256$ | $\max(Q(v,x),169,180-69v)$ |

Take $Q$ to be the maximum of the following eligible terms.

| Term | Condition |
|---|---|
| $164$ | Always |
| $\min(180,120+240x)$ | Always |
| $675/4$ | $v\le39/250$ |
| $180-81v$ | $v\le45/256$ |

This is a single vector depending only on the prescribed rows. In particular an auxiliary test can improve the *lower* bound used for all the other weights via (2), without changing any weight.

## 3. Auxiliary tests

We have $t\le a<1/3$. Write $s$ here for the boundary of $E$. To check a term $w_i\le P(t)$ given a common lower bound $B$ for the other weights, verify
$$
 540(1-t)+Bs-(3+t)P(t)\ge0. \tag{3}
$$
For a maximum we check all its terms. Use $v\ge t$ for decreasing affine terms. The following table gives the substitutions. In each row the bounds for $s$ apply from zero to the last endpoint in order, with breaks as indicated.

| $B$ | $P(t)$ | Lower bounds for $s$ | Successive right endpoints |
|---|---|---|---|
| $135$ | $135$ | $2t$ | $a$ |
| $150$ | $150$ | $3t,\ 1/2$ | $1/6,\ 23/100$ |
| $1080/7$ | $1080/7$ | $3t,\ 1/2$ | $1/6,\ 2/9$ |
| $164$ | $164$ | $3t,\ 1/2,\ 7/8-2t$ | $1/6,\ 59/320,\ 95/512$ |
| $164$ | $675/4$ | $3t,\ t+5/16$ | $7/48,\ 39/250$ |
| $164$ | $180-81t$ | $3t,\ 1/2$ | $1/6,\ 45/256$ |
| $169$ | $169$ | $3t$ | $41/256$ |
| $169$ | $180-69t$ | $4t,\ 2t+1/8,\ 3t$ | $1/12,\ 1/8,\ 41/256$ |

For the terms involving a minimum take $P(t)=\min(180,180+c(\beta-t))$.

| $B$ | $c$ | $\beta$ | Last endpoint |
|---|---|---|---|
| $1080/7$ | $160$ | $3/64$ | $2/9$ |
| $164$ | $240$ | $883/16000$ | $95/512$ |
| $675/4$ | $240$ | $15/256$ | $95/512$ |

For the second row use $x+t\le2a-2(39/250)$. Otherwise (2) gives $v_j\le39/250$ for every other $j$, so use the third row with $x+t\le a$. These substitutions explain the two breakpoints for $c=240$.

| Interval for $t$ | Lower bound for $s$ |
|---|---|
| $[0,1/32]$ | $5t$ |
| $[1/32,3/64]$ | $4t+1/32$ |
| $[3/64,7/128]$ | $3t+5/64$ |
| $[7/128,15/256]$ | $2t+17/128$ |
| $[15/256,1/16]$ | $1/4$ |
| $[1/16,1/8]$ | $2t+1/8$ |
| $[1/8,1/6]$ | $3t$ |
| $[1/6,\text{last endpoint}]$ | $1/2$ |

For clarity, all profile estimates here and below can be checked by one finite rule. Starting at the given argument, fold $z$ to $\min(z,1-z)$, add the folded value to a running lower bound with factor $2^{-j}$ at step $j=0,\ldots,8$, and double the folded value for the next argument. Finally fold once more and add $2^{-9}\min(2z,1-z)$. This uses $\phi(z)=\phi(1-z)$, $\phi(z)=z+\phi(2z)/2$ for $z\le1/2$, and the [elementary bounds](../formal/Frankl/RatioProfile.lean) on the final interval. All changes of slope lie on the grid of step $1/3072$. Thus checking the two endpoints and each intervening grid point proves each affine lower bound. For (3) split also at $\beta$ and evaluate the quadratic at the endpoints and its vertex if interior and convex. All 41 minima are nonnegative. The smallest positive one is $1/64$.

[Base terms](../formal/Frankl/PairBaseBounds.lean) · [Terms with a cap](../formal/Frankl/PairWeightCap.lean) · [Auxiliary tests](../formal/Frankl/PairOtherTests.lean) · [Rational checks](check_pair_433.py)

## 4. Principal tests and a second moment

Return to $D$ and $u$. Use the following strengthening of the [reflection bound](quarter.md#5-a-bound-from-reflection),
$$
 T\ge m(u,s)=\frac32u(1-u)-\frac3{10}s-\frac{s^2}{30}. \tag{4}
$$
In a nonempty set of directions take $d=\max_i d_i$. Reflection gives $5u(1-u)+d^2\le s+4T$. Since $d^2\ge2ds/3-s^2/9$ and $T\le ds$, this proves (4). In dimension zero it holds by inspection. On $0\le s_0\le s\le1$ we have
$$
 m(u,s)\ge m(u,s_0)-(s-s_0)/2.
$$

If $s\ge4u$ the floor 135 suffices. Hence take $s<4u<1$, so $u>1/12$. The first range of $K$ is impossible by (1). The second gives $u\le3/32$, so $150s\ge150(u+1/4)\ge540u$.

In the third range $u\le63/512$ and (1) yields $w_i\ge1105/8+160(u+d_i)$, since the right side stays below 180. In the last two ranges $w_i\ge\min(180,120+240(u+d_i))$. For $u\le1/8$ we can discard the cap. For $1/8\le u\le17/128$ the chord on $0\le d_i\le u$ gives
$$
 uL(D)\ge u(120+240u)s+240(1/4-u)T.
$$
Substitute (4) and then $s_0=5u-1/4$ for $s$. The excess over $540u^2$ becomes $5(8u-1)^2(44u+7)/8\ge0$.

For $u\ge17/128$, (1) gives $v_i\le45/256$. Thus the term $180-81v_i$ is available, and for $u\ge19/128$ we have $K\le41/256$ so $180-69v_i$ is available as well.

The seven remaining quadratic checks have the form
$$
 L(D)\ \ge\ (w+cu)s+cT\ \ge\ (w+cu)s_0+c\,m(u,s_0)\ \ge\ 540u.
$$
Here $w+cu\ge c/2$ on each listed interval. The table gives the minimum of the last expression minus $540u$. Substitution reduces each line to a quadratic on the indicated interval.

| Range | Interval for $u$ | $w$ | $c$ | $s_0$ | Minimum |
|---|---|---|---|---|---|
| Third | $[1/12,15/128]$ | $1105/8$ | $160$ | $u+1/4$ | $2477/3072$ |
| Third | $[15/128,63/512]$ | $1105/8$ | $160$ | $1/2-u$ | $17/192$ |
| Last two | $[1/12,1/8]$ | $120$ | $240$ | $u+1/4$ | $0$ |
| Last two | $[17/128,9/64]$ | $180-81a$ | $81$ | $3u+1/64$ | $12645/32768$ |
| Last two | $[9/64,19/128]$ | $180-81a$ | $81$ | $8u/3+1/16$ | $8409/163840$ |
| Last | $[19/128,39/256]$ | $180-69a$ | $69$ | $8u/3+1/16$ | $27873/131072$ |
| Last, if $s\ge s_0$ | $[39/256,a/2]$ | $180-69a$ | $69$ | $3u+1/96$ | $65099/2949120$ |

[Reflection](../formal/Frankl/PairReflection.lean) · [Moment substitution](../formal/Frankl/PairMomentCost.lean) · [Intervals](../formal/Frankl/PairPrincipalArcs.lean) · [Weight bounds](../formal/Frankl/PairPrincipalTests.lean)

## 5. The final interval

Suppose $39/256\le u\le a/2$ and $s<3u+1/96$. The profile gives $s\ge s_0=u+81/256$. We need more information about the largest direction $d$ than (4) alone supplies. First,
$$
 ds\ge T\ge m(u,3u+1/96)>(39/400)(3u+1/96).
$$
The minimum excess in the last inequality is $22481/176947200$. Split at this direction. Put $z=u-d$ and $y$ equal to the lower section's boundary. The upper and lower sections have missing fractions $z,2u-z$ and boundaries $r,y$ respectively. Then
$$
 s=d+(r+y)/2,\qquad T\ge d^2+m(2u-z,y)/4.
$$
The second inequality follows by averaging the nonnegative directional terms of the two sections before squaring.

In fact $z\le1/128$. To see this, use $d\ge39/400$ and $s_0\le s<3u+1/96$ to get $z\le15/256$ and $2u-z\ge1/4$. If $z\ge1/128$ the following bounds in the equation for $s$ give $s\ge3u+1/96$ in each case. In the last two rows $2u-z\le13/48$.

| Interval for $z$ | Lower bound for $r$ | Lower bound for $y$ |
|---|---|---|
| $[1/128,3/64]$ | $4z+1/48$ | $2(2u-z)$ |
| $[3/64,7/128]$ | $3z+5/64$ | $4(2u-z)-1/2$ |
| $[7/128,15/256]$ | $2z+17/128$ | $4(2u-z)-1/2$ |

For $z\le1/128$ we have $r\ge7z$. Thus $y\le2(s-u)-5z$ and
$$
 T\ge(u-z)^2+\tfrac14 m(2u-z,2(s-u)-5z).
$$
Substitute this in $(180-69(a-u))s+69T$. Replacing $s$ by $s_0$ decreases the result by the bound following (4), since the second argument lies in $[0,1]$. Write $b=a/2-u$. The excess over $540u$ is now
$$
 \frac{69}{2}(b^2+bz)+\frac{152097}{512}b+\frac{115}4z^2
 -\frac{1725}{1024}z+\frac{139869}{2621440}
 \ \ge\ \frac{105369}{2621440}>0 .
$$
This proves the principal test and the theorem.

[Second split](../formal/Frankl/PairDoubleMoment.lean) · [Largest direction](../formal/Frankl/PairLargeDirection.lean) · [Last inequality](../formal/Frankl/PairPrincipalEnd.lean) · [Selection](../formal/Frankl/PairCasesAll.lean) · [Checks](check_pair_433.txt)
