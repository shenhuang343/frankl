# Frankl’s conjecture at density 1/19 by delaying exit charges

[中文证明](proof-zh.md) · [Prerequisite proofs](../audit/density-zh.md) · [Exit lemma](../boundary/README.md) · [Lean](../formal/README.md) · [Exact arithmetic](verify.py) · [Independent check](exact.py)

OpenAI Codex, 27 December 2026. Research draft pending independent human review. No priority claim is intended.

## Theorem

Set

$$
 \rho=\frac{3497}{67500}=0.0518074074\ldots<\frac1{19}.
$$

Let $\mathcal F$ be a union-closed family of distinct sets on $I=\bigcup\mathcal F$, where $1\le n=|I|<\infty$. If $|\mathcal F\cup\{\varnothing\}|\ge\rho 2^n$, then some point belongs to **strictly more than half** the members, except when $\mathcal F$ consists of all unions of the blocks of a partition of $I$, including the empty union.

For positive weights $V$ nondecreasing under inclusion, normalized by $V(I)=1$, the sufficient condition is $2^{-n}\sum_{X\in\mathcal F}V(X)\ge\rho$. The conclusion is a strict weighted majority, with only the partition algebras of constant weight as exceptions. Each frequency in the exceptions is $1/2$.

The proof uses the ordering of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2) and the [downset inequality of the preceding note](../boundary/README.md). The sufficient densities in Long v2 and the preceding note are $3/50$ and $31079/560000$, respectively. The present change is to use each edge for an exit charge only at levels that it actually crosses. This leaves a larger part of its drop for the transfer. The calculation below includes the reduction in the transfer factor required by two incoming classes.

## 1. Setup

Complement the rows to obtain the intersection-closed family $\mathcal D$ with decreasing weights $W(X)=V(I\setminus X)$, including the empty row of weight 1. Assume that the normalized signs are all nonnegative,

$$
 \alpha=2^{-n}\sum_X W(X),\qquad
 t_i=2^{-n}\sum_X W(X)(2\mathbf 1_{i\in X}-1)\ge0 .
$$

For prefix $A$ and remaining point $i$, use the downset of tails $y\subseteq I\setminus(A\cup\{i\})$ for which some row contains $A\cup y$ and omits $i$. Select a point with minimum downset density if that minimum is below $1/3$, and stop otherwise. Use the order of selection as the numbering. With prefix $[s-1]$ and chosen point $s$, the section $\mathcal E_s$ consists of the tails $x\subseteq I\setminus[s]$ with $[s-1]\cup x\in\mathcal D$. Its shadow consists of all subsets of its rows. The shadow density $\kappa_s$ in the section cube is the chosen minimum. A nonempty section contains the empty tail. Indeed a common tail bit in the intersection would have an empty downset by intersection with section rows.

Use any nonempty weight-level ideal $\mathcal E$ of a section, obtained by keeping weights at least a fixed $u\in(0,1]$ and then giving all retained rows unit weight. This is intersection-closed. Uniform score bounds across ideals pass to the given weights by integration. Write $d=n-s$, let $\mu$ be uniform on the $d$-cube, and let $K=\downarrow\mathcal E$. For each $y\in K$, the intersection of all rows containing $y$ is its closure $X=x(y)$. Write $J_X$ for the size of the class generating $X$, $J(y)=J_X$, $O(y)=X\setminus y$ and $v(y)=1/J(y)$. Off $K$ put $J=\infty$, $v=0$ and $O=\varnothing$. The class size is nondecreasing with inclusion, since adjoining $Z\setminus X$ injects generators of $X$ into those of $Z$ whenever $X\subseteq Z$. Put

$$
 \begin{aligned}
 H_r&=\{J\le r\}, & z_r&=\mu(H_r), & x_j&=\mu\{J=j\},\\
 p_r&=1/(r(r+1)), & R_j&=2f(j)/j, &
 f(j)&=\sum_{l=0}^{j-1}\operatorname{popcount}(l).
 \end{aligned}
$$

The sets $H_r$ are downsets. The normalized variation $\partial v$ is the sum of absolute edge differences divided by $2^d$. The section score is $a$ times normalized mass plus the sum of the section signs, both calculated in the $d$-cube. By summing signs at the generators and then passing to their closures,

$$
 S(a)=a\sum_j x_j/j+2\mathbb E_\mu[v|O|]-\partial v. \tag{1}
$$

At size $j$, the middle contribution is at most $x_jR_j/j$ since each omission gives one internal edge and a class of size $j$ has at most $f(j)$ internal edges. See [the audit, sections 1–5](../audit/density-zh.md) and [the preceding note, section 2](../boundary/README.md) for these elementary identities and the entrance estimate used below.

## 2. Assigning charges to layers

For a downset $H$ let $e_H(y)$ count its exits from $y\in H$ to upper neighbours outside $H$. Put $z=\mu(H)$, $\phi(z)=(d|H|-2f(|H|))/2^d$ and $G_m(z)=2\sum_{i=1}^m(z-2^{-i})_+$. The [exit lemma](../boundary/README.md) gives

$$
 \partial H\ge\phi(z)-G_m(z)+2^{-d}\sum_{y\in H}(m-e_H(y))_+. \tag{2}
$$

Fix an integer $\ell\ge1$. The decreasing functions $U=(v-1/\ell)_+$ and $\min(v,1/\ell)=\sum_{r\ge\ell}p_r\mathbf1_{H_r}$ have variations adding exactly to $\partial v$. Set

$$
 b_j=\min(1/\ell,(1/j-1/\ell)_+),\qquad
 a_{jr}=\min(b_j,1/r)-\min(b_j,1/(r+1)),\quad r\ge\ell .
$$

Then $0\le a_{jr}\le p_r$ and $\sum_{r\ge\ell}a_{jr}=b_j$. On each edge exiting $H_r$ at a point of class size $j$, reserve $a_{jr}$ from the drop in $U$. For an edge with lower and upper class sizes $j\le k$ the total reservation is

$$
 (b_j-1/k)_+,\qquad 1/\infty=0. \tag{3}
$$

Indeed $b_j>0$ implies $j<\ell$ and the crossed layers are $\ell\le r<k$, empty if $k\le\ell$. Formula (3) follows by telescoping. It never exceeds the drop, as also checked in section 3.

The sum reserved on layer $r$ is $2^{-d}\sum_{y\in H_r}a_{J(y),r}e_{H_r}(y)$. Add this to $p_r\partial H_r$ in (2). For each $y$ use $a_{jr}e+p_r(m_r-e)_+\ge m_r a_{jr}$. Thus we may keep $p_r(\phi(z_r)-G_{m_r}(z_r))$ and also deduct $m_r a_{jr}$ per generator, with the usual normalization. All infinite sums here have a constant set and order in the final tail and can be grouped there. The [Lean statements](../formal/Frankl/Allocation.lean) include this layer estimate, the coefficient bounds and (3).

## 3. What remains for the transfer

Group edges with a fixed direction $i$ by upper closure $Z$, then by lower closure $X$. Edges within one class have zero drop and no loss of omissions. If the upper endpoint is outside $K$, (3) leaves the nonnegative amount $(1/j-1/\ell)_+-b_j$. Otherwise, between distinct classes every generator of $X$ yields one such edge, and $i\notin X$. For the group from $X$ put

$$
 j=J_X,\quad k=J_Z,\quad u=j/k,\quad R=k/\ell,\quad
 h=|Z\setminus(X\cup\{i\})|.
$$

The group has $j$ edges. Omissions lost on stepping back down number $h$ per edge. In units of one row, multiplying the remaining drop per edge by $j$ gives

$$
 D(u,R)=(1-Ru)_+-u(1-R)_+-
       \big(\min\{Ru,(1-Ru)_+\}-u\big)_+ .
$$

We prove that at each $Z,i$, the sum of these terms is at least $\sum_X2hu\,\sigma(R)$, where

$$
 \sigma(R)=\min\left\{1,(2-R)_+,
 \left(\frac54-\frac R2+\left(1-\frac{3R}4\right)_+\right)_+\right\}.
 \tag{4}
$$

This function is nonnegative and nonincreasing. It agrees with the earlier factor $\min(1,(2-R)_+)$ outside $(1,3/2)$.

The following counts are proved in [the audit, section 3](../audit/density-zh.md). The sum of the source ratios $u$ is at most one. In each group $2^h u\le1$ by freely adding the $h$ extra coordinates. If $Z\setminus\{i\}$ is absent, adding all the extra coordinates without $i$ gives another $j$ generators of $Z$, so $(2^h+1)u\le1$. Otherwise a direct group with $h=0$ is present.

For $R\le1$ we have $D=1-u$ and $\sigma=1$, as in the original transfer. For $R\ge1$ the formula implies

$$
 D\ge0,\qquad D\ge1-(2R-1)u,\qquad D\ge\min(u,1-Ru).
 \tag{5}
$$

The deducted positive part is at most $(R-1)u$ and at most $((1-Ru)_+-u)_+$. This proves (5). For $R\ge2$ there is nothing more to prove. In the remaining range $1\le R\le2$, consider the following cases.

* For $3u\le1$, (5) gives $D\ge(1-u)(2-R)$, since the difference of the linear expressions is $(R-1)(1-3u)$. This pays every group with $(2h+1)u\le1$ and $h\ge1$. In particular it proves the case with no direct group, using $2^h\ge2h$.
* With a direct group and $M\ge3$ groups altogether, summing (5) gives at least $M-2R+1\ge(M-1)(2-R)$. This suffices because $2hu\le1$ and one group has $h=0$. A lone direct group is trivial.
* With two groups, let the direct ratio be $w$ and the other ratio $u$. We may assume $h\ge1$, so $u\le1/2$ and $u+w\le1$. The case $h\ge3$ is paid by the first bullet since $2^h\ge2h+1$. For the other cases use

$$
 D(w,R)\ge 1-R+Ru .
$$

Indeed for $w\ge1/2$ use the last part of (5). For $w\le1/2$ it suffices to get $1-R/2$. When $w\le1-R/2$ use the second part of (5) and $(R-1)^2\ge0$, and when $w\ge1-R/2$ use the last.

If $h=1$ only $3u>1$ remains. Adding the direct lower bound to $\min(u,1-Ru)$ gives at least $2u(2-R)$. With the first choice inside the minimum the excess is $(R-1)(3u-1)$, and with the second it is $(1-2u)(2-R)$.

If $h=2$, $u\le1/4$. The sum is at least

$$
 1-(2R-1)u+(1-R+Ru)_+
 \ \ge\ \frac54-\frac R2+(1-3R/4)_+
 \ \ge\ 4u\sigma(R).
$$

The first expression is nonincreasing in $u$, so its value at $1/4$ suffices. This explains the third term in (4). The [Lean proof](../formal/Frankl/Delayed.lean) covers the grouped comparison for arbitrary finite intersection-closed families.

To convert the comparison to an omission estimate use $w(y)=v(y)\sigma(J(y)/\ell)$ on $K$ and zero elsewhere. It is decreasing. If $0\le b\le\kappa_s$, choose $0\le c\le1$ with $\phi(z)\ge cz$ for every dyadic $z\le1-b$. As in [the preceding note, (5)](../boundary/README.md), the event forcing an omitted bit in its zero face agrees on the shadow with an increasing event of measure at most $1-b$. The entrance bound (A2) of the audit applied to $w$ times this indicator gives $c$ times its mean. Thus the remaining drop in $U$ pays at least $2c\mathbb E_\mu[w|O|]$ after summing over all directions. This uses (3) only once.

## 4. The score and five certificates

Choose $t\in\{\ell,\ell+1,\ldots\}\cup\{\infty\}$, with $m_r=2$ for $\ell\le r<t$ and $m_r=1$ for $r\ge t$. By telescoping, the additional deduction per generator is $\sum_{r\ge\ell}m_r a_{jr}=b_j+(b_j-1/t)_+$. For $z\le1/3$, $G_1(z)=0$, $G_2(z)=2(z-1/4)_+$. Applying the transfer before bounding the remaining nonnegative omission terms in (1) gives

$$
 \begin{aligned}
 A_j(\ell,t)&=\frac{a+(1-c\sigma(j/\ell))R_j}{j}
     -\frac2{\max(j,\ell)}-b_j-(b_j-1/t)_+,\\
 S(a)&\le\sum_j x_j A_j(\ell,t)\\
 &\quad-\sum_{r\ge\ell}p_r\big(\phi(z_r)-2z_r-\mathbf1_{r<t}G_2(z_r)\big).
 \end{aligned} \tag{6}
$$

Here $\sum_{r\ge\ell}p_r z_r=\sum_j x_j/\max(j,\ell)$. As before $S(a)\le(a-2)\kappa_s$ for $a\ge3$ by choosing $\ell=t=1$ and using $R_j\le j-1$ and $\phi(z)\ge2z$ at $z\le1/3$.

Each of the following caps holds throughout $0\le\kappa_s\le1/3$ and requires no information on a later shadow.

| Table | $a$ | Cap | Intervals | Leaves |
|---|---:|---:|---:|---:|
| [P](sections/P.json) | $3/2$ | 0.030 | 15 | 481 |
| [Q](sections/Q.json) | $1/2$ | 0.0088 | 12 | 108 |
| [U](sections/U.json) | $3/4$ | 0.0115 | 12 | 191 |
| [B](sections/B.json) | $7/4$ | 0.0455 | 13 | 353 |
| [F](sections/F.json) | $11/4$ | 0.261 | 2 | 3 |

The finite reduction follows [the preceding note, section 4](../boundary/README.md). For a shadow interval $[b,h]$, use the minorant $\psi_0(z)=\min(2x,1-x)$, $\psi_{d+1}(z)=x+\psi_d(2x)/2$, $x=\min(z,1-z)$. The recursion depth here is independent of cube dimension. Use $c=\min(1,\inf_{0<z\le1-b}\psi_d(z)/z)$. The knots and the right endpoint suffice. Every ideal of such a section has $z_j\le h$, even if its own shadow density is less than $b$.

In one leaf, average (6) over cuts with given positive integer weights normalized to sum to one. Let $A_j$ be the averaged first-line coefficient and define

$$
 C_j=p_j\Pr(\ell\le j),\qquad B_j=p_j\Pr(\ell\le j<t).
$$

The witness uses $t=0$ to encode infinity. For $t=\infty$ require $\psi_d(z)-2z-G_2(z)\ge0$ on $[0,h]$. Otherwise either $t=\ell$ or $t\le H+1$, with $H$ the number of retained terms. All cases require $\psi_d(z)-2z\ge0$ throughout. These tests allow dropping the corrections beyond $H$, including when a retained correction might be negative. With $M\ge0$ bounding every $A_j$ beyond $H$, set $A_{H+1}=M$ and maximize

$$
 Mh+\sum_{j=1}^H\big((A_j-A_{j+1})z_j
            -C_j(\psi_d(z_j)-2z_j)+B_jG_2(z_j)\big). \tag{7}
$$

The constraints are $0\le z_1\le\cdots\le z_H\le h$ and the splits on the path to that leaf. Both children include the cut point. All split points and all breakpoints are in the grid of [the preceding note](../boundary/README.md), including $1/4$ when in range. The objective is affine on each product of successive grid intervals. An equal block of non-grid coordinates could be moved both ways at a purported vertex, so grid values suffice. For the infinite reward tail use the decreasing upper bound $(a+\log_2 j-2)/j$ beyond the last explicit index, which is greater than or equal to every $\ell$ used. Here $R_j\le\log_2 j$ by [the edge bound](../audit/density-zh.md).

## 5. Summing and rounding

Put

$$
 \lambda=9/8,\qquad
 T=\lambda\alpha+\tfrac58t_2+\sum_{i=3}^n t_i .
$$

Suppose the order is complete. Each row other than the possible top row is assigned by its first missing point. The last two sections are empty since their shadow densities are strictly below $1/3$. The top contributes at most $(n-1/4)2^{-n}$. In section 1, the missing $3/8$ of the second sign costs at most $3/8$ of its mass, giving $a=3/2$. In section 2 we have $a=1/2$. For $s\ge3$ the parameter is $\lambda+5/8+(s-3)-1=s-9/4$.

Use the five table caps $U_s$ in order and $(s-17/4)\kappa_s$ for $s\ge6$. The infinite sum is

$$
 \sum_{s=1}^5 2^{-s}U_s+\sum_{s\ge6}\frac{s-17/4}{3\cdot 2^s}
 =\sum_{s=1}^5 2^{-s}U_s+\frac{11}{384}
 =\frac{3497}{60000}=\lambda\rho .
$$

For $6\le s\le n-2$ the shadow size is at most $\lfloor2^{n-s}/3\rfloor$. Removing the infinite tail from $s=n-1$ saves $(4n-17)/3$ in units of $2^{-n}$. With the top row included this gives, for $n\ge9$,

$$
 2^nT\le\lambda\rho 2^n+\frac{65-4n-R_n}{12},\qquad
 R_n=\sum_{s=6}^{n-2}(4s-17)(2^{n-s}\bmod 3). \tag{8}
$$

The correction is strictly negative at $10\le n\le16$ by direct evaluation and for all $n\ge17$ by $R_n\ge0$. At $n=9$, $R_9=25$, leaving a positive $1/3$. We address that case next.

## 6. Seven to nine points

The following finite statements use the two-cutoff estimate from [the preceding note, (7)](../boundary/README.md), with its own transfer factor. All scores in this section are unnormalized. For a nonempty ideal on $d$ tail bits, enumerate every nondecreasing list $1=j_1\le\cdots\le j_v$ summing to $k\le\lfloor2^d/3\rfloor$. Each class contributes one entry. The singleton class of the empty tail ensures completeness of the enumeration. Use $Z_i=\sum_{l\le i}j_l$, $Z_0=0$ and

$$
 P(y)=dy-2f(y),\quad c=\min\left(1,\min_{1\le y\le 2^d-k}P(y)/y\right),
 \quad P_m(y)=P(y)-2(m-1)(y-2^{d-2})_+ .
$$

For $\ell=1,\ldots,16$, $q\in\{\ell,2\ell-1\}$ and $m=1,2$, take the smallest bound on the sum of signs from

$$
 \sum_i\left((1-c\,\mathbf1_{j_i\le q}\min(1,2-j_i/\ell))R_{j_i}
 -m j_i\min(1/q,(1/j_i-1/\ell)_+)
 -\frac{P_m(Z_i)-P_m(Z_{i-1})}{\max(j_i,\ell)}\right).
$$

This is the earlier estimate telescoped with no discarded terms. Here $k/2^d\le\kappa_s$, and every density on the $(d-1)$-dimensional faces occurs on the $d$-dimensional grid. Round down to the parity of $dv$ since each sign sum is a sum of $2|x|-d$. Add $av$.

* For $d=6$, all 2,714 lists give score at $4/3$ at most $-2/3$, except that three-row lists may give zero.
* For $d=7$, all 259,891 lists give score at $4/3$ at most $2$ and score at $1/2$ at most zero.

In the **first** section on six tail bits the three-row exception is impossible for distinct columns of $\mathcal D$. A zero score requires rows $\varnothing,X,Y$ with $|X|+|Y|=7$. They cannot be disjoint. Intersection closure forces comparability and the shadow size at most 21 forces sizes three and four. If $X$ is the triple, its intersection with any row of the entire family lies in the ideal, since the intersection omits bit 1 and has weight at least $W(X)$. It must be $\varnothing$ or $X$. The three columns coincide. If the score is negative, its parity already gives the asserted bound. Every weight level in the first section is nonempty, since the original empty row has weight one.

For seven and eight points use $T'=(7/6)\alpha+(5/6)t_2+\sum_{i=3}^n t_i$ as in [the preceding note, section 5](../boundary/README.md). At seven points, sections 2 through 4 contribute at most zero and section 5 at most one. At eight points, section 2 is nonpositive by the six-bit bound at the larger parameter $4/3$, sections 3 and 4 contribute at most zero, and sections 5 and 6 at most two each. The zero bounds for dimensions five, four and three follow because a shadow of size at most $10,5,2$ respectively has at most one triple, pair, singleton respectively and no larger row. The empty tail offsets its possible positive score. Therefore

$$
 2^7 T'\le7+1-2/3<2^7(7/6)\rho,\qquad
 2^8 T'\le8+2+4<2^8(7/6)\rho .
$$

At nine points the second section has seven tail bits, and its score at $1/2$ is nonpositive. Replacing its table cap by zero saves $128(0.0088)>1/3$ in (8). This proves that a complete order with distinct columns is impossible at $\alpha\ge\rho$ for every $n\ge7$.

## 7. Rigidity and an implication for sixteen points

Use the full induction in [the preceding note, section 6](../boundary/README.md), merging duplicate columns **before** testing for the top row. Such a projection doubles density, reflects inclusion and preserves nonnegative signs. Adding a missing top with sufficiently small positive weight preserves distinct columns and makes all signs positive, so the order must be complete. The distinct-column exclusion just proved is therefore sufficient. All later uses of a complete-order exclusion in the induction also have distinct columns. The cases of a row missing one or two coordinates, a nonempty stopped suffix, and dimensions at most six use only that density is preserved or increased on normalized projections. This proves the weighted result. Adjoining a missing empty set in the unweighted version would make all complemented signs strictly positive if no point originally had a strict majority. That excludes the exception and proves the unweighted version.

In a strict counterexample, put $N=|\mathcal F\cup\{\varnothing\}|$ and let $\epsilon=1$ for odd $N$, $2$ for even $N$. Then $2^n t_i\ge\epsilon$ and the order is complete. For $n\ge10$, (8) applies even with duplicate columns, giving

$$
 N\le \rho 2^n+
 \frac1\lambda\left(\frac{65-4n-R_n}{12}-\epsilon(n-11/8)\right).
$$

At $n=16$, $R_{16}=299$. Rounding to the correct parity gives **3,359** for odd $N$ and **3,346** for even $N$. These results leave the general conjecture open.

## 8. Verification

Run in the repository root with Python 3.10 or later and, for the enumeration, a C++20 compiler with 128-bit integer support.

```sh
python3 -IBS layers/verify.py
python3 -IBS layers/exact.py
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined \
  layers/edges.cpp -o /tmp/frankl-layers
/tmp/frankl-layers
```

* [First program](verify.py) and [small dimensions](cases.py) use a forward maximum, rounding rewards and positive coefficients up and subtracted coefficients down in units of $10^{-13}$ before telescoping. The directional rounding follows from $x_j,\psi_d(z_j)-2z_j,G_2(z_j)\ge0$. See the [transcript](verify.txt).
* [Second program](exact.py) uses the same JSON only. It counts digits by periods, implements (4) piecewise, uses a backwards maximum with exact fractions, and enumerates the small lists in reverse order. It checks the finite sums directly through $n=17$. See the [transcript](exact.txt).
* The [edge test](edges.cpp) enumerates shadows first and tries every choice of the non-maximal rows in each. It directly compares drops, crossed-layer assignments, forced omissions and the score on all intersection-closed systems of shadow density at most $1/3$ through dimension five. The [transcript](edges.txt) includes 601,180 cutoff pairs and 837,125 destination comparisons in dimension five. Counts include repetitions for different parameters. This is a finite test for mistakes.
* See [the formalization guide](../formal/README.md) for the precise scope of the Lean proofs. The ordering and induction above and the evaluation of the tables remain outside Lean.
