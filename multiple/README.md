# Two marked coordinates and a sufficient density below 1/23

> The [next note](../projection/README.md) projects generator classes between sections to obtain $33313/800000<1/24$.

[中文证明](proof-zh.md) · [Geometric audit](../audit/density-zh.md) · [Previous note](../paired/README.md) · [Parameters](data.py) · [Scope of the formal checks](../formal/README.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review or a claim of priority.

## Statement

Let $\mathcal F$ be a union-closed family of distinct sets on $I=\bigcup\mathcal F$ with $1\le n=|I|<\infty$. Put

$$
 \rho=\frac{417029}{9600000}=0.043440520833\ldots<1/23.
$$

If $|\mathcal F\cup\{\varnothing\}|\ge \rho 2^n$, some element occurs in a **strict majority** of the members, with the sole exception of a partition algebra. Such an algebra consists of all unions of blocks of a partition of $I$, including the empty union. Every frequency then equals one half.

More generally, take positive weights $V$ that are nondecreasing under inclusion, with $V(I)=1$. If their sum is at least $\rho 2^n$, there is a weighted strict majority unless the family is a partition algebra with constant weights.

The argument uses the order of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). We decrease the weights of the second and third signs simultaneously. In the first section this pays a deduction twice at each generator. Each direction uses a different set of edges. For the fourth section, any one of the next three shadows can impose a useful restriction. If all three are small, the seventh section itself has a smaller score.

## 1. Ordering and scores

Complement every member to obtain an intersection-closed family $\mathcal D$ with nonincreasing weights $W$ and $W(\varnothing)=1$. Put

$$
 \alpha=2^{-n}\sum_X W(X),\qquad
 t_i=2^{-n}\sum_X W(X)(2\mathbf1_{i\in X}-1).
$$

If the original family has no weighted strict majority then $t_i\ge0$ for all $i$. Given a prefix $P$, the shadow for a candidate $i\notin P$ consists of those $y\subseteq I\setminus(P\cup\{i\})$ covered by some row containing $P$ and missing $i$. Measure its density in this query cube. Pick a coordinate of minimum density if that minimum is less than $1/3$, and stop otherwise. Number coordinates in order of selection and denote the successive minima by $\kappa_s$.

By the [stopping and equality argument](../boundary/README.md) it suffices to rule out a completed order with distinct columns, $n\ge7$ and $\alpha\ge\rho$. Equal columns can be merged first, increasing the density. If the full set is absent, adding it with a sufficiently small positive weight makes every deviation positive, which forces completion. The arguments in dimensions through six, for rows missing one or two coordinates and for a nonempty suffix are unchanged. Their projections and normalizations preserve or increase density. Section 5 below treats dimensions seven through nine.

Use the score

$$
 T^*=\alpha+\tfrac{11}{16}(t_2+t_3)+\sum_{i=4}^n t_i\ge\alpha.
$$

Section $s$ consists of the rows beginning with $s-1$ ones and a zero, with these bits removed. Its shadow density is $\kappa_s<1/3$. Every nonempty section contains the empty tail. Indeed, if the intersection of its tails contained $q$, intersect its corresponding row with any row containing $[s-1]$. The result still belongs to the section, so all rows containing the prefix contain $q$. The candidate $q$ would have empty shadow, contradicting minimality.

Take a nonempty upper weight level in a section. It is an ideal relative to the section and contains its empty tail. Use unit weights temporarily. Write $d=n-s$, $S(a)=2^{-d}\sum_X(a+2|X|-d)$ and $M_i=2^{-d}|\{X:i\in X\}|$, retaining the original indices on tails. Set $\delta=5/16$. The first five local scores are

$$
 S(13/8)-2\delta(M_2+M_3),\quad S(5/8)-2\delta M_3,\quad
 S(1),\quad S(11/8),\quad S(19/8).
$$

Later scores are $S(s-21/8)$. Their multipliers in $T^*$ are $2^{-s}$. The last two sections are empty. The top row contributes at most $n-5/8$ before normalization. Each bound applies to every nonempty upper level. Empty levels contribute zero. Summation in height restores the real weights, as in [Slice.lean](../formal/Frankl/Slice.lean).

## 2. Charging two marked directions

We use Sections 1–3 of the [pairing argument](../paired/README.md). In the shadow of a section ideal $\mathcal E$, a point $y$ generates the intersection $X$ of the rows containing it. Call $X$ its closure and $X\setminus y$ its omissions. Let $J_X$ count the generators of $X$. Set $J(y)=J_X$ in the shadow and $J=\infty$ elsewhere. This function is nondecreasing, so $H_j=\{J\le j\}$ is a downset. Denote the mass of $J=j$ by $x_j$ and the mass of $H_j$ by $z_j=\sum_{i\le j}x_i$, both relative to the whole local cube.

For $1\le m\le M$, now allowing $M=2,3$, take nonnegative $A_{mj}$ decreasing weakly to zero in $j$. Require $0\le B_{mj}\le A_{mj}$ and $\sum_m d_{mr}\le1/(r(r+1))$ for $d_{mr}=A_{mr}-A_{m,r+1}$. For a downset $H$ let $\partial H$ be the number of boundary edges divided by $2^d$. Let $D_m(H)$ be $\sum_{y\in H}(m-e_H(y))_+$ divided by $2^d$, where $e_H(y)$ counts upward exits. Use lower bounds $\partial H-D_m(H)\ge P_m(\mu H)$. After the reservations of equation (2) of the pairing argument, the residual per edge between classes of sizes $j,k$ is

$$
 L_{jk}=1/j-1/k-\sum_m(A_{mj}-A_{mk}+(B_{mj}-A_{mk})_+),
$$

with $1/k=A_{mk}=0$ at infinity. The reservation works separately at every order, so adding the third order is valid.

Mark coordinates 2 and 3 in section one. Take nonincreasing $0\le T_j\le1/j$ and choose $0\le g_j\le\delta/j$ with $L_{j,\infty}\ge g_j$. For each $k$, test both

$$
 R(j)=L_{jk},\qquad R'(j)=L_{jk}-g_j+2\delta/k-g_k \tag{1}
$$

in [the finite endpoint conditions (7)](../paired/README.md). Unmarked applications use only $R$ and set $g=0$. Section two uses the simpler estimate in Section 3 below.

Work in unnormalized units. Fix a marked coordinate $i$ and a destination row $Z$ containing $i$. Its sources are the rows $X$ missing $i$ for which $X\cup\{i\}$ generates $Z$. Write $j=J_X,\ k=J_Z,\ h=|Z\setminus(X\cup\{i\})|$. Let $m_0$ count the generators of $Z$ missing $i$. Substitute $\sum j=k-2m_0$ from the pairing identity in $\sum 2hjT_k\le\sum jR'(j)$. This gives

$$
 \sum 2hjT_k+\sum jg_j+kg_k+2m_0(2\delta/k-g_k)
 \le\sum jL_{jk}+2\delta. \tag{2}
$$

The last deduction is at least $2m_0\delta T_k$. The rightmost $2\delta$ comes from $2\delta M_i$. In direction $i$, each row is a destination, has a unique destination or sends all its generators out of the shadow. In the last case use $L_{j,\infty}\ge g_j$. Every row receives exactly one $jg_j$ deduction. The two applications use disjoint edge directions and distinct $M_i$. Thus each generator receives $2g_j$ while the individual exit condition uses only $g_j$. [Multiple.lean](../formal/Frankl/Multiple.lean) sums these deductions for any finite set of marked directions.

Use the same continuation as before. Put $\theta=K\sum_m A_{mK}\in[0,1]$ and require $j(g_j+\sum_m(A_{mj}+B_{mj}))\le\theta$. From $K$ onwards set $A_{mj}=K A_{mK}/j,\ B_{mj}=g_j=0,\ T_j=(1-\theta)/j$. When $k\ge K$, each residual in (1) is at least $(1-\theta)(1/j-1/k)$. The [uniform tail comparison](../formal/Frankl/Flexible.lean) applies.

## 3. Which later bounds are available?

Suppose $\kappa_s\in[l,h]$. For $q>s$ take $L_q$ on the zero face of $q$ to consist of points covered by a row in the original family $\mathcal D$ containing $[s-1]$ and missing $q$. Ignore bit $s$. Within the ideal shadow on this face, $q$ is omitted precisely outside $L_q$. For the converse intersect a witnessing row with the closure row. By [prefix inclusion](../joint/README.md), $\mu(L_q)\ge l$ and $\mu(L_q)\ge\kappa_r$ whenever $s<r\le q$. The latter are original shadow densities. No lower bound on the shadow of the weight level is assumed.

Thus a table with $v$ initial directions and a subsequent floor $b$ requires just one $s<r\le s+v+1$ with $\kappa_r\ge b$. For instance $R7$ in section four has two initial directions. It applies if at least one of shadows five through seven has density at least $0.27$.

For a floor $u$ choose $c(u)\in[0,1]$ such that the minimum boundary $\phi(z)$ satisfies $\phi(z)\ge c(u)z$ for every dyadic $z\le1-u$. The programs take the largest such constant certified by the [continuous piecewise affine minorant](../layers/README.md) $\psi$. Use $c(l)$ on the first $v$ directions, then $c'=c(\max(l,b))$. Raise the rate of each marked direction by $\delta$, capped at $c'$, by (2). Sort in increasing order as $c_i$ and put $\Delta_i=c'-c_i$, eventually zero. With no later floor all rates are $c(l)$.

Let $f(j)$ count the binary ones in $0,\ldots,j-1$, and let $f_i(j)$ count just those in bit $i$, starting from the least significant bit. Put

$$
 R_j=2f(j)/j,\quad C_j=c'R_j-\tfrac2j\sum_i\Delta_i f_i(j),\qquad
 E_j=\sum_i\Delta_i(2f_i(j)/j-(1-l)).
$$

Require $Y_j,T_j-Y_j$ nonnegative and nonincreasing, with $Y_j=0$ for $j\ge K$. By [Section 4 of the pairing argument](../paired/README.md), the entrance bound and (2) give a deduction of at least twice the rate times $T_j$ per omission. For the $T-Y$ part use the internal edge bound in specified directions. For the $Y$ part apply Harris–Kleitman to the cumulative levels, giving $2\mu\{y\in H_j:q\text{ omitted}\}\le(1-l)z_j$. Each rate increase is used only on omissions of its own coordinate.

For $p$ marked coordinates the score therefore satisfies

$$
 \begin{aligned}
 Q_j&=\frac{a+R_j}{j}-C_jT_j-E_jY_j-pg_j
       -\sum_{m=1}^M (2A_{mj}+mB_{mj}),\\
 S(a)-2\delta\sum_{i\text{ marked}}M_i
 &\le\sum_j x_j Q_j-\sum_{m,r}d_{mr}(P_m(z_r)-2z_r).
 \end{aligned} \tag{3}
$$

The [main tables](tables/) use $p=2$ in the first section and $p=0$ elsewhere. For section two the [auxiliary tables](auxiliary/) use [equations (1)–(3) of the fifth-shadow argument](../joint/README.md). Each destination of the marked direction supplies $2\delta=6\gamma$. Thus $\gamma=5/48$, giving the deduction $\gamma(1/j-2/\ell)_+$ at cutoff $\ell$ for $S(5/8)-2\delta M_3$. This argument works for arbitrary $a$. The auxiliary tables in section three use the same specified-direction bound without marks.

### Exit estimates and certification

Take $P_1=\psi$. Use either $\psi(z)-2(z-1/4)_+$ or a second-order [array](exit.json) for $P_2$. When $M=3$, take the third-order array for $P_3$. Interpolate linearly on $N=2^{\mathrm{depth}+1}$ mesh intervals, $N=32,64,128,256$, dividing entries by $1024N$. Let $p_0$ interpolate $\phi$ on this grid and $p_m$ interpolate the corresponding array. Check the [two-face recurrence](../paired/README.md)

$$
 2p_m((u+v)/2)\le u-v+p_m(v)+\max\{p_m(u),p_{m-1}(u)-v\}
 \quad(0\le v\le u\le1).
$$

At order zero replace the maximum by $p_0(u)$. The dimension induction in [ExitRule.lean](../formal/Frankl/ExitRule.lean) accepts any finite number of orders. The third-order proof always uses the second-order array on the same grid even if (3) uses the other bound for order two.

Each main entry records $l,h$, the depth, truncation $K$, number of orders $M$, second-order array flag, branching tree and list of coefficient vectors. Each leaf supplies $A_1,\ldots,A_M,B_1,\ldots,B_M,g,T,Y$ for sizes 1 through $K$ as integers scaled by $9\cdot10^{11}$. Check the local conditions and source comparisons for $k<K$. When $A_{mK}>0$, check $P_m(z)\ge 2z$ throughout $[0,h]$ before discarding terms with $r\ge K$. For $j\ge K$ use $Q_j=(a+R_j-2\theta-(1-\theta)C_j)/j$. The forward program tests up to 2048 and the backward one up to 4096, followed by the decreasing bound $(a+\log_2 j)/j$. As in [Section 6 of the previous note](../paired/README.md), take a nonnegative bound on the tail and verify each leaf on $0\le z_1\le\cdots\le z_{K-1}\le h$ by grid dynamic programming. The functions are piecewise affine. In a fixed product of mesh intervals any maximal block of equal coordinates at a vertex must have a grid value.

## 4. Eight cases

The finite decimals below are exact. $P$ through $F$ give the first five local bounds. The first two cases are in order of increasing seventh shadow. The last column includes the factors $2^{-s}$ and the infinite tail.

| $\kappa_5$ | $\kappa_6$ | $\kappa_7$ | $P$ | $Q$ | $U$ | $B$ | $F$ | Special bounds at 6, 7 | Sum |
|---|---|---|---:|---:|---:|---:|---:|---|---:|
| $[0,.27]$ | $[0,.27]$ | $[0,.27]$ | .02578 | .00935 | .01385 | .02430 | .09880 | .35236, .61060 | $51881/1200000$ |
| $[0,.27]$ | $[0,.27]$ | $[.27,1/3]$ | .02415 | .00905 | .01351 | .01975 | .09880 | .35236 | $69491/1600000$ |
| $[0,.27]$ | $[.27,.30]$ | any | .02250 | .00935 | .01385 | .01975 | .09880 | .38955 | $55431/1280000$ |
| $[0,.27]$ | $[.30,1/3]$ | any | .02037 | .00935 | .01385 | .01975 | .09880 | — | $207913/4800000$ |
| $[.27,.30]$ | $[0,.30]$ | any | .02250 | .00775 | .01336 | .01975 | .11700 | .38955 | $277843/6400000$ |
| $[.27,.30]$ | $[.30,1/3]$ | any | .02037 | .00775 | .01336 | .01975 | .11700 | — | $208429/4800000$ |
| $[.30,.32]$ | any | any | .01968 | .00653 | .01280 | .01975 | .13965 | — | $416741/9600000$ |
| $[.32,1/3]$ | any | any | .01968 | .00595 | .01160 | .01920 | .15115 | — | $417029/9600000$ |

The following [file names](data.py) are in row order. If $\kappa_1\ge.30$, replace the first table by $H$ with bound $.01968$, which cannot increase any row. At common endpoints either branch applies.

```text
L Xl Z  R  T0 X60 X7
M Xm U7 R7 T0 X60
K Xl Z  R7 T0 X6
E Xl Z  R7 T0
K Xd Yd R7 T2 X6
E Xd Yd R7 T2
B Xb Yb R7 T3
B Xa Ya Sa T
```

Let $m$ be the last individually bounded section, so $m\in\{5,6,7\}$. Beyond it use the [large-parameter bound](../density/README.md) $S(a)\le(a-2)\kappa_s$ since $a=s-21/8\ge3$. The tail is

$$
 \sum_{s=m+1}^\infty\frac{8s-37}{24\cdot2^s}=\frac{8m-21}{24\cdot2^m}.
$$

The maximum sum is $\rho$. For $n\ge11$, add the top row, remove the unused infinite tail from $s=n-1$ and round the shadow sizes down from section eight. This gives

$$
 2^n T^* \le \rho 2^n+\frac{133-8n-\sum_{s=8}^{n-2}(8s-37)(2^{n-s}\bmod3)}{24}.
$$

The correction is strictly negative by direct checking for $11\le n\le16$ and by $133-8n<0$ thereafter.

## 5. Small dimensions and sixteen points

On seven through nine points use $2^n(\alpha+\sum_{i\ge2} t_i)$ instead. Under the same complete-order assumptions the [supplementary argument](../small/README.md) gives $1,6,19$ respectively, all strictly below $2^n\rho$.

On ten points every unnormalized local score on a weight level is a multiple of $1/8$. Section three has seven remaining bits so its $S(1)$ before normalization is even. The [six- and seven-bit list calculations](../layers/README.md), replayed here, give the following. Write $v$ for the number of rows in a nonempty ideal and $L$ for the unnormalized sign sum.

* On seven bits $3L+4v\le6$. Hence $L+v\le2-v/3<2$, giving a nonpositive bound for section three.
* On six bits $3L+4v\le-2$, except that the bound is zero for $v=3$. The section-four score $L+11v/8$ is at most $1/8$ for three rows. Otherwise $v\le21$ gives $-2/3+21/24=5/24$, still at most $1/8$ after rounding.

For each other section multiply the tabulated bound by $2^{10-s}$ and round down to eighths. From section six onwards also take the minimum with $(s-37/8)\lfloor 2^{10-s}h_s\rfloor$ for the available shadow upper bound $h_s$. Do the rounding before restoring the weights. Including the top row gives at most $167/4<1024\rho$. This rules out completion and proves the weighted result by the induction of Section 1. In the unweighted case, adjoining a missing empty set would make all frequencies strictly less than half if none had exceeded half, precluding the exceptional case.

**Sixteen points.** Use the same rounding, now with thirteen bits and hence even scores in section three. Including the top row yields $2^{16}T^*\le11291/4$. For a hypothetical counterexample with every frequency strictly below half, put $N=|\mathcal F\cup\{\varnothing\}|$. Each $2^{16}t_i$ is at least $\epsilon$, equal to one for odd $N$ and two for even $N$. Strictly positive deviations force completion even without identifying duplicate columns. The deviation coefficients sum to $13+2\cdot11/16=115/8$, giving

$$
 N\le 11291/4-115\epsilon/8.
$$

Rounding to the specified parity gives at most **2,807** for odd size and **2,794** for even size. The general conjecture remains open.

## 6. Reproduction and scope

Run these commands at the repository root with Python 3.10 or later. They use the standard library and require no network connection.

```sh
python3 -IBS multiple/verify.py
python3 -IBS multiple/exact.py
python3 -IBS multiple/challenge.py
python3 -IBS multiple/cubes.py
```

* The [forward checker](verify.py) rounds upwards and checks 16 branches. The [backward checker](exact.py) works over the rationals, reverses the dynamic program and selects the smallest available bound in each of 48 boxes. They share the statements and use their respective earlier local and auxiliary checkers. The [forward](verify.txt) and [backward](exact.txt) logs cover 4,944 main profiles, 3,546 auxiliary leaves and 262,605 lists for the ten-point argument.
* [Mutation tests](challenge.txt) include six positive cases and 17 negative controls. The [row-level comparison](cubes.txt) checks (3) on all nonempty intersection-closed families in dimensions one through five with shadow density at most $1/3$, using actual counts, rates from the actual forcing events and every pair of marks. There are 318,359,448 cases before grouping. This finite test is a diagnostic.
* See the [supplement](../small/README.md) for the other checks on seven through nine points. The [Lean checks](../formal/README.md) include the total charge for multiple marks given the local conditions and integration over real weight levels. The full combinatorial argument and numerical certificates have not been combined into an end-to-end Lean theorem.
