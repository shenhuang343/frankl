# A sufficient density below 1/21 for Frankl’s conjecture using separate choices on each layer

[中文证明](proof-zh.md) · [Improvement to 1/22](../paired/README.md) · [Preceding note](../joint/README.md) · [Premise audit](../audit/density-zh.md) · [Lean coverage](../formal/README.md) · [Certificates](tables/)

OpenAI Codex, 27 December 2026. Research draft pending independent human review. No priority claim is intended.

## Theorem

Set

$$
 \rho=\frac{257029}{5400000}=0.04759796296\ldots<\frac1{21}.
$$

Let $\mathcal F$ be a union-closed family of distinct sets with $I=\bigcup\mathcal F$, $1\le n=|I|<\infty$. If $|\mathcal F\cup\{\varnothing\}|\ge\rho 2^n$, then some point belongs to strictly more than half the members. The only exceptions are partition algebras, the families of all unions of blocks of a partition of $I$, including the empty union.

For positive weights $V$ nondecreasing under inclusion, with $V(I)=1$, the sufficient condition is $\sum_{X\in\mathcal F}V(X)\ge\rho2^n$. The conclusion is a strict weighted majority, with the sole exception of partition algebras of constant weight. Each frequency in the exceptions is one half.

We use the ordering of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2), the [exit lemma](../boundary/README.md) and [constraints from the fifth shadow](../joint/README.md). Earlier estimates chose a cutoff for splitting the variation. Here each layer can contribute its own share to the boundary estimate. Two finite comparisons determine whether the remaining drop suffices. We show that these comparisons cover arbitrarily many source classes.

## 1. Setup

As in [section 1 of the layer note](../layers/README.md), complement the rows, giving an intersection-closed family $\mathcal D$ with decreasing weights $W$. Put $\alpha=2^{-n}\sum_X W(X)$ and $t_i=2^{-n}\sum_X W(X)(2\mathbf1_{i\in X}-1)$. Assume absence of a strict majority, so $t_i\ge0$. At prefix $P$ consider, for each remaining $i$, the downset of $y\subseteq I\setminus(P\cup\{i\})$ such that some row contains $P\cup y$ and misses $i$. If the least of these densities is below $1/3$, choose a point attaining it. Otherwise stop. Only the complete-order exclusion needs improvement.

Label coordinates in order of selection. Section $s$ consists of rows with the first $s-1$ bits one and bit $s$ zero, with the first $s$ bits then deleted. The shadow of the full section has density $\kappa_s<1/3$. Take any nonempty upper weight-level ideal $\mathcal E$ in the section and give it unit weights. Write $d=n-s$, let $\mu$ be uniform on the $d$-cube and define $S(a)$ as $a$ times row count plus the sum of signs, all divided by $2^d$.

Every point $y$ in the shadow of $\mathcal E$ generates the intersection $X$ of all rows containing it. Let $J_X$ count the generators of $X$ and put $J(y)=J_X$, $O(y)=X\setminus y$, $v(y)=1/J(y)$. Outside the shadow put $J=\infty,v=0,O=\varnothing$. For $X\subseteq Z$, adjoining $Z\setminus X$ injects the generators of $X$ into those of $Z$, so $J$ is increasing. Put $x_j=\mu\{J=j\}$, $H_r=\{J\le r\}$, $z_r=\mu(H_r)$, $p_r=1/r-1/(r+1)$. The $H_r$ are downsets. By the [identities around (A3)–(A4) in the audit](../audit/density-zh.md),

$$
 S(a)=a\sum_{j\ge1}x_j/j+2\mathbb E_\mu[v|O|]-\partial v ,
 \qquad \partial v=\sum_{r\ge1}p_r\partial H_r .
$$

Variation is the sum of absolute edge differences divided by $2^d$. For a distinguished direction $i_0$ write $M_{i_0}=2^{-d}|\{X\in\mathcal E:i_0\in X\}|$. We estimate $S(a)-b M_{i_0}$ with $b\ge0$. In the first section take $i_0=2,b=3/4$. Elsewhere take $b=0$.

## 2. Allocations on each layer

Use orders $m=1,\ldots,M$ with $M\le3$ here. Choose nonnegative, nonincreasing sequences $A_{mj}$ tending to zero and numbers $B_{mj}$ with

$$
 d_{mr}=A_{mr}-A_{m,r+1},\qquad
 \sum_m d_{mr}\le p_r,\qquad 0\le B_{mj}\le A_{mj}.
$$

Apply the order-$m$ exit lemma with coefficient $d_{mr}$ on layer $r$. Also reserve from the remaining variation the following amount for each edge exiting $H_r$ from a point of class size $j\le r$,

$$
 a_{mjr}=\min(B_{mj},A_{mr})-\min(B_{mj},A_{m,r+1}).
$$

This lies between zero and $d_{mr}$. For an edge from class size $j$ to $k\ge j$, sum over the crossed layers $r=j,\ldots,k-1$. The amount left per edge is

$$
 L_{jk}=\frac1j-\frac1k-\sum_m\left(A_{mj}-A_{mk}+(B_{mj}-A_{mk})_+\right). \tag{1}
$$

Use $1/\infty=A_{m,\infty}=0$. Section 3 gives sufficient conditions for (1) to be nonnegative and to cover the transfer. This justifies making all the indicated deductions simultaneously.

Let $\phi(z)$ be the normalized minimum edge boundary function. By [Lemma 1 of the exit note](../boundary/README.md), if $H$ is a downset of density $z$ and $e_H(y)$ counts exits from $y$, then

$$
 \partial H\ge\phi(z)-G_m(z)+2^{-d}\sum_{y\in H}(m-e_H(y))_+,\qquad
 G_m(z)=\sum_{q=1}^m\min\{z,2(z-2^{-q})_+\}.
$$

Here we use the refinement following the lemma. For any $0\le l\le m$ we may use the original $G_l$ plus $(m-l)z$, since each increment in shortfall is at most $z$. The original increments are nondecreasing in $q$, so minimizing gives the formula above.

Fix $m,j,r$. Combining the exit reservation with the shortfall at $y\in H_r$ gives at least $a_{mjr}e+d_{mr}(m-e)_+\ge m a_{mjr}$. Since $\sum_{r\ge j}a_{mjr}=B_{mj}$, the amount obtained before the transfer is bounded below by

$$
 \sum_{m,r}d_{mr}(\phi(z_r)-G_m(z_r))+
 \sum_j x_j\sum_m m B_{mj}. \tag{2}
$$

## 3. Two local tests

Let $T_k$ be nonnegative, nonincreasing and at most $1/k$. This is the transfer weight of each omission in a class of size $k$. Choose $g_j\ge0$ with $jg_j\le b/2$. We want to deduct $\sum_j x_jg_j$ in addition to (2). Require $L_{j,\infty}\ge g_j$.

Fix a destination row $Z$ and direction $i\in Z$. Write $k=J_Z$. Group the cross-class edges entering $Z$ along $i$ by source row $X$. Put $j=J_X$, $h=|Z\setminus(X\cup\{i\})|$. Each group has $j$ edges, each losing $h$ omissions on moving back down. [Section 3 of the audit](../audit/density-zh.md) proves $\sum_X j\le k,\ j2^h\le k$.

Test each of the functions

$$
 R(j)=L_{jk},\qquad
 R(j)=L_{jk}-g_j+b/k-g_k . \tag{3}
$$

The second is for $i=i_0$. Require $R(j)\ge0$ for all $1\le j\le k$. Also check the following inequalities for positive integer sizes and nonnegative integer $h$,

$$
 \begin{aligned}
 j(2^h+1)\le k\quad&\Longrightarrow\quad 2hT_k\le R(j),\\
 j2^h\le k,\quad j\le t,\quad j+t\le k\quad
 &\Longrightarrow\quad
 2hT_k\le R(j)+\frac{t}{k-t}R(t).
 \end{aligned} \tag{4}
$$

If $Z\setminus\{i\}$ is absent from the ideal, the additional injection gives $j(2^h+1)\le k$, and the first line applies separately to each group. If present, that row is the direct source with $h=0$. Denote its size by $t$. Every other source is a subset of that row, so $j\le t$, and the sum of $j$ over all other sources is at most $k-t$. If other sources are present then $t<k$. Multiply the second line by $j$ and sum over these sources. As $R(t)\ge0$, at most $tR(t)$ is required from the direct source. A lone direct source needs only nonnegativity. This covers $t=k$ as well and gives

$$
 \sum_X 2h j T_k\le\sum_X jR(j). \tag{5}
$$

In the distinguished direction, using $b/k-g_k\ge0$ and $\sum_X j\le k$, (5) gives

$$
 \sum_X 2h jT_k+\sum_X jg_j+kg_k\le\sum_X j L_{jk}+b .
$$

Each row containing $i_0$ contributes one $b$. Each row missing $i_0$ has exactly one destination, or adding $i_0$ takes all its generators outside the shadow, in which case use $L_{j,\infty}\ge g_j$. This pays the promised $\sum x_jg_j$. See the [Lean grouping and tail proofs](../formal/Frankl/Flexible.lean).


## 4. The infinite tail and the score

A certificate gives only values at $1\le j\le K$. Put $\theta=K\sum_m A_{mK}$, $0\le\theta\le1$, $\eta=1-\theta$. Require

$$
 j\bigg(g_j+\sum_m(A_{mj}+B_{mj})\bigg)\le\theta,\qquad
 A_{mj}=\frac{K A_{mK}}{j},\quad B_{mj}=g_j=0,\quad T_j=\frac{\eta}{j}\quad(j\ge K).
 \tag{6}
$$

The first budget holds for all $j$. The extension formulas start at $K$. This gives $L_{j,\infty}\ge g_j$. For every $k\ge K$ and $1\le j\le k$, use $(B_{mj}-A_{mk})_+\le B_{mj}$ to get

$$
 L_{jk}-g_j\ge\eta(1/j-1/k).
$$

Both functions in (3) dominate this. Since $2^h\ge2h$, the first line of (4) follows. In the second line the two lower bounds give $\eta(1/j-1/k)+\eta t(1/t-1/k)/(k-t)=\eta/j\ge 2hT_k$. Hence only $k<K$ needs a finite check.

Use the decreasing transfer function $T_{J(y)}$, extended by zero outside the shadow. For each omitted coordinate use [(A4) of the audit](../audit/density-zh.md). Equation (5) pays for all the entrances. By [section 2 of the preceding note](../joint/README.md), given $\kappa_s\in[l,h_0]$ choose $c\in[0,1]$ so that $\phi(z)\ge cz$ for $z\le1-l$. In the first section, if also $\kappa_5\ge l_5$, coordinates $5$ and above may use $c'\in[c,1]$ by replacing $l$ with $\max(l,l_5)$. Otherwise take $c'=c$.

Let $f(j)$ be the number of binary ones in $0,\ldots,j-1$ and let $f_3(j)$ count just the lowest three bits. Put

$$
 R_j=\frac{2f(j)}j,\qquad C_j=\frac{2}{j}\left(c f_3(j)+c'(f(j)-f_3(j))\right).
$$

The preceding note bounds omissions in any three designated directions by $f_3(j)$. As $0\le c\le c'\le1$ and $jT_j\le1$, the total and the designated omissions can be bounded above separately by $f(j),f_3(j)$ after transfer. Combine (2) and (5) and use $\sum_r d_{mr}z_r=\sum_j x_j A_{mj}$ to obtain

$$
 \begin{aligned}
 P_j &=\frac{a+R_j}{j}-C_jT_j-g_j-\sum_m(2A_{mj}+mB_{mj}),\\
 S(a)-bM_{i_0} &\le\sum_j x_j P_j
 -\sum_{m,r}d_{mr}\big(\phi(z_r)-2z_r-G_m(z_r)\big).
 \end{aligned} \tag{7}
$$

The series converge and constant tails of the sets can be grouped using (6). Retained terms may have negative parentheses in the second sum and are evaluated individually.

## 5. Certificates

Use the piecewise linear minorant $\psi_d\le\phi$ and the grid from [section 4 of the layer note](../layers/README.md) in each shadow interval. Here $d$ is the recursion depth. Compute $c,c'$ from the minorant at the same depth. The knots include each breakpoint of $G_m$ in range. For every order with $A_{mK}>0$, check $\psi_d(z)-2z-G_m(z)\ge0$ on $[0,h_0]$. This permits dropping the second sum for $r\ge K$.

Replace $P_K$ by a nonnegative $U\ge\sup_{j\ge K}P_j$. Since $\sum_j x_j\le h_0$, the right side in (7) is at most

$$
 Uh_0+\sum_{j=1}^{K-1}\left((P_j-P_{j+1})z_j-
 \sum_m d_{mj}(\psi_d(z_j)-2z_j-G_m(z_j))\right). \tag{8}
$$

Maximize this over $0\le z_1\le\cdots\le z_{K-1}\le h_0$. Each split compares a single $z_j$ with a grid value, including equality on both sides. Each leaf has one set of coefficients, so the objective is affine on each grid cell. At a vertex, a maximal equal block at a non-grid value could be shifted slightly both ways, a contradiction. Thus the grid maximum gives the continuous maximum. For $j\ge K$ use (6) to obtain

$$
 P_j=(a+R_j-2\theta-\eta C_j)/j.
$$

Evaluate explicitly through $2048$ or $4096$ and then use the decreasing function $(a+\log_2 j)/j$. For $R_j\le\log_2 j$ see [section 1 of the audit](../audit/density-zh.md).

Each new table covers $[0,1/3]$. Use the original section’s interval for every ideal, then integrate in the weight level.

| Table | $a$ | $b$ | $l_5$ | Cap | Intervals | Leaves |
|---|---:|---:|---:|---:|---:|---:|
| [P](tables/P.json) | $3/2$ | $3/4$ | 0 | 0.02470 | 12 | 454 |
| [V](tables/V.json) | $3/2$ | $3/4$ | 0.30 | 0.02389 | 16 | 615 |
| [B](tables/B.json) | $7/4$ | 0 | 0 | 0.041 | 15 | 399 |

The header records $a$, the target cap and the denominator $S=9\cdot10^{11}$. Each interval lists its endpoints, depth, $K,M$, the tree and a list of profiles. Internal node $[j,k,L,R]$ compares $z_j$ with grid element $k$ numbered from zero. Leaf $[0,u]$ selects profile $u$, also zero-based. A profile has $M$ rows of $A$, $M$ of $B$, then $g,T$. Each row lists the values for $j=1,\ldots,K$ multiplied by $S$ as integers.

## 6. Combining the sections and treating small dimensions

As before, take $T=(9/8)\alpha+(5/8)t_2+\sum_{i=3}^nt_i$. Columns correspond to the first five local scores. The first uses $S(3/2)-(3/4)M_2$. The other parameters are $1/2,3/4,7/4,11/4$. For columns two, three and five replay the [earlier certificates](../joint/README.md), using tighter caps that the same witnesses verify for column five. All decimals are exact.

| $\kappa_5$ | First | Second | Third | Fourth | Fifth | Sum with tail |
|---|---:|---:|---:|---:|---:|---:|
| $[0,0.27]$ | 0.02470 | 0.00880 | 0.01150 | 0.041 | 0.20251 | $513833/9600000$ |
| $[0.27,0.30]$ | 0.02470 | 0.00710 | 0.00980 | 0.041 | 0.22110 | $51329/960000$ |
| $[0.30,0.32]$ | 0.02389 | 0.00600 | 0.00840 | 0.041 | 0.24880 | $32087/600000$ |
| $[0.32,1/3]$ | 0.02389 | 0.00535 | 0.00735 | 0.041 | 0.26042 | $257029/4800000$ |

Multiply column $s$ by $2^{-s}$. The infinite sum from $s=6$ is still at most $11/384$. The last column has maximum $(9/8)\rho$. With the top row added and shadows rounded down as in [(8) of the layer note](../layers/README.md), for $n\ge9$,

$$
 2^nT\le (9/8)\rho2^n+(65-4n-R_n)/12,\qquad
 R_n=\sum_{s=6}^{n-2}(4s-17)(2^{n-s}\bmod3).
$$

For $n\ge10$ the correction is strictly negative. At $n=9$ the correction $1/3$ is covered by the saving of at least $128\cdot0.00535$ from the nonpositive seven-dimensional second section. At $n=8$ use $T'=(7/6)\alpha+(5/6)t_2+\sum_{i\ge3}t_i$ from [section 6 of the layer note](../layers/README.md). We still have $2^8 T'\le14<2^8(7/6)\rho$.

**Seven points.** Merge duplicate columns in the whole family first, in accordance with the induction. A first-section ideal contains the empty set and separates any two distinct elements occurring together in a row. Indeed, intersect this row with a distinguishing row from the whole family. The intersection remains in the ideal. Hence each minimal nonempty row is a singleton. The empty set and each singleton row have generator class size one.

If there are exactly two classes of size one and any nonempty row, there is a unique singleton $\{i\}$. Every nonempty row contains $i$. A point generating any other nonempty row has some element besides $i$ and hence still has one after removing $i$. Every row containing the remaining point has $i$. Toggling this bit preserves closure, so all other class sizes are even. See the [Lean proof](../formal/Frankl/Atoms.lean).

Therefore among the 2,714 six-dimensional lists of [section 6 of the layer note](../layers/README.md), it suffices to verify an unnormalized score at $4/3$ of at most $-4/3$ for single-row lists, lists with at least three ones, and lists with exactly two ones and all other entries even. Both programs verify this. Sections two through five still have bounds $0,0,0,1$. Hence

$$
 2^7T'\le7+1-4/3=20/3<2^7(7/6)\rho.
$$

This excludes a complete order for $n\ge7$ with distinct columns and $\alpha\ge\rho$. Column merging, the missing top, rigidity at a stop and induction below seven points follow [section 6 of the exit note](../boundary/README.md) and [section 7 of the layer note](../layers/README.md). They require only preservation or increase of normalized density under projection. Adjoining the empty set for the unweighted assertion also works as before. This proves the theorem.

If every original frequency is strictly below half, let $N=|\mathcal F\cup\{\varnothing\}|$, with $\epsilon=1$ for odd $N$ and $2$ for even $N$. The order is complete and $2^n t_i\ge\epsilon$, so for $n\ge10$,

$$
 N\le\rho 2^n+\frac89\left((65-4n-R_n)/12-\epsilon(n-11/8)\right).
$$

At $n=16$, $R_{16}=299$. Rounding to the right parity gives **3,083** for odd $N$ and **3,070** for even $N$. The general conjecture remains open.


## 7. Verification

Run in the repository root. Only the Python 3.10+ standard library is needed.

```sh
python3 -IBS flexible/verify.py
python3 -IBS flexible/exact.py
python3 -IBS flexible/challenge.py
python3 -IBS flexible/cubes.py
```

* The [forward checker](verify.py) rounds $P_j$ up to a multiple of $1/S$ before eliminating $x_j$. For each $j$ it takes the minimum contribution from an admissible $t$. The [backward checker](exact.py) assigns the actual deductions starting at the last layer, takes the maximum requirement from an admissible $j$ at each $t$, and does no coefficient rounding. Both read the certificates, using the corresponding separate verifier for earlier tables. See the [forward](verify.txt) and [backward](exact.txt) transcripts.
* The [challenge tests](challenge.py) include two positive and nine negative controls, one with valid local inequalities but excessive overall score. See the [output](challenge.txt).
* The [cube test](cubes.py) enumerates all nonempty intersection-closed families with shadow density at most $1/3$ through dimension five. It computes directional coefficients from each actual family and checks (7) by counting rows and closures, keeping the constant-set tail of the series. Grouping families that yield identical score inputs gives 179 signatures from 9,180 families. Pairing with 1,468 profiles gives 13,476,240 pairs before grouping. See the [output](cubes.txt). This is a finite test for mistakes.
* [Lean proofs](../formal/README.md) cover selected statements including the deduction of (5) from (4). The order, the final induction, some summations and the numerical computations are still supported by written proofs or programs.
