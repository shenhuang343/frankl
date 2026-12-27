# A sufficient density below 1/22 for Frankl’s conjecture

[中文证明](proof-zh.md) · [Stronger small-dimension bounds](../small/README.md) · [Previous argument](../flexible/README.md) · [Premise audit](../audit/density-zh.md) · [Certificates](tables/) · [Lean coverage](../formal/README.md)

OpenAI Codex, 27 December 2026. Research draft awaiting independent human review. No claim of priority.

## Theorem

Let $\mathcal F$ be a union-closed family of distinct sets with $I=\bigcup\mathcal F$, $1\le n=|I|<\infty$. Set

$$
 \rho=\frac{54539}{1200000}=0.0454491666\ldots <\frac1{22}.
$$

If $|\mathcal F\cup\{\varnothing\}|\ge \rho 2^n$, some point occurs in strictly more than half of the members, except when $\mathcal F$ is a partition algebra. This means it consists of all unions of blocks of a partition of $I$, including the empty union. The frequencies in the exception all equal one half.

For weights $V>0$ nondecreasing under inclusion with $V(I)=1$, the condition $\sum_{X\in\mathcal F}V(X)\ge\rho 2^n$ suffices for a strict weighted majority, except for partition algebras of constant weight.

We use the ordering of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). This proof strengthens the [layer allocation argument](../flexible/README.md) in four places. Exact pairing at a destination lets one coordinate pay more. A group that loses several omissions forces other groups or uses extra capacity. The Harris–Kleitman inequality limits cumulative omissions in any specified coordinate. A two-face recursion improves the exit estimate. The entropy estimates used in the [frequency note](../finite/README.md) play no role here.

## 1. Setup and layer allocations

Complement the rows to give an intersection-closed family $\mathcal D$ with decreasing weights $W$. Write $\alpha=2^{-n}\sum W(X)$ and $t_i=2^{-n}\sum W(X)(2\mathbf1_{i\in X}-1)$. Assume no strict majority in $\mathcal F$, so $t_i\ge0$. At prefix $P$ the shadow for $i\notin P$ consists of the $y\subseteq I\setminus(P\cup\{i\})$ such that a row contains $P\cup y$ but misses $i$. Choose a coordinate of least shadow density if this density is below $1/3$. Otherwise stop. Number the coordinates in order of choice.

The previous [stopping and induction arguments](../boundary/README.md) reduce the proof to excluding a complete order when the columns are distinct, $n\ge7$ and $\alpha\ge\rho$. Section $s$ has bits $1$ through $s-1$ present and bit $s$ absent, then deletes these $s$ bits. Its shadow density is $\kappa_s<1/3$. Each nonempty section contains the empty tail by minimality. In the first section it has weight one.

Take a nonempty ideal $\mathcal E$ cut out in this section by restricting to weights at least a positive level. Give its rows unit weights. Put $d=n-s$. All local counts are divided by $2^d$ except where noted. Write $S(a)$ for $a$ times row count plus the sum of the $d$ signs. In section one also subtract $M_2$, the normalized count of rows containing bit 2. We call that bit marked. Other sections have no marked bit.

Each point $y$ in the shadow of $\mathcal E$ generates the intersection $X$ of the rows containing it. Put $G_X=\{y:x(y)=X\}$, where $x$ denotes this closure, $j=J_X=|G_X|$, $J(y)=j$, $O(y)=X\setminus y$, $v(y)=1/j$. Elsewhere put $J=\infty,v=0,O=\varnothing$. The function $J$ is increasing. Indeed adding $Z\setminus X$ injects $G_X$ into $G_Z$ if $X\subseteq Z$. Under uniform measure $\mu$ let $x_j=\mu\{J=j\}$, $H_r=\{J\le r\}$ and $z_r=\mu(H_r)$. The $H_r$ are downsets and $z_r\le\kappa_s$. With $\partial$ denoting the sum of absolute edge differences divided by $2^d$,

$$
 S(a)=a\sum_j x_j/j+2\mathbb E[v|O|]-\partial v,\qquad
 \partial v=\sum_{r\ge1}\frac{\partial H_r}{r(r+1)} . \tag{1}
$$

See the [derivation from finite sums](../audit/density-zh.md). For orders $m=1,2$ choose nonnegative decreasing $A_{mj}$ tending to zero and $0\le B_{mj}\le A_{mj}$. Here and below decreasing allows ties. Require $d_{mr}=A_{mr}-A_{m,r+1}$ to satisfy $\sum_m d_{mr}\le 1/(r(r+1))$.

For a downset $H$ with $e_H(y)$ exits upwards at $y$, put $D_m(H)=2^{-d}\sum_{y\in H}(m-e_H(y))_+$. Suppose

$$
 \partial H-D_m(H)\ge P_m(\mu(H)).
$$

The [allocation argument](../flexible/README.md) reserves the following portion of the variation for each crossed layer $r$ on an edge starting at size $j$,

$$
 \min(B_{mj},A_{mr})-\min(B_{mj},A_{m,r+1}).
$$

This number $u$ lies between zero and $d_{mr}$. At a point in $H_r$ use $ue+d_{mr}(m-e)_+\ge m u$ and sum over $r\ge j$. The deduction is at least

$$
 \sum_{m,r}d_{mr} P_m(z_r)+\sum_j x_j\sum_m mB_{mj}. \tag{2}
$$

Left over on an edge from size $j$ to $k\ge j$ is

$$
 L_{jk}=\frac1j-\frac1k-\sum_m\big(A_{mj}-A_{mk}+(B_{mj}-A_{mk})_+\big). \tag{3}
$$

For $k=\infty$ set $1/k=A_{mk}=0$. A negative individual residual is allowed if the sum used at that destination and in that direction suffices. All reservations are accounted for in (2) and (3).

## 2. Pairing and restoring coordinates

For now use unnormalized counts. Fix a destination row $Z$, a bit $i\in Z$, and set $k=J_Z$, $U=Z\setminus\{i\}$. A source is a row $X$ missing $i$ for which adding $i$ to any generator of $X$ gives a generator of $Z$. It suffices to test this on $X$ itself, since any row containing a generator contains its closure. A source supplies $j=J_X$ edges. When stepping back down, exactly the $h=|E|$ omitted coordinates in $E=U\setminus X$ leave the closure.

Let $m_0$ count the generators of $Z$ missing $i$. Each pairs with its extension by $i$ in $G_Z$. From every remaining generator containing $i$, deleting $i$ yields a generator of exactly one source. Indeed if its closure still contains $i$, that closure must be $Z$, so it was paired. Thus

$$
 \sum_{X\to Z}j=k-2m_0,\qquad j2^h\le k-m_0. \tag{4}
$$

The inequality follows by adding $i$ and any subset of $E$ to a generator. Intersecting with $X$ recovers the initial point. The images all contain $i$. See [Pairing.lean](../formal/Frankl/Pairing.lean).

If $U\in\mathcal E$ it is the direct source, $m_0=0$, and we put $t=J_U$. Otherwise $U$ itself generates $Z$, so $t=m_0>0$. In both cases all non-direct sources have $h\ge1$. Write $S$ for their total size and $S_1$ for the total size among them with $h=1$. Thus $S=k-t$ in the direct case and $S=k-2t$ in the other case.

**Restoration lemma.** Each non-direct source satisfies

$$
 j\le t,\qquad
 S_1\ge d(j,h,t):=j\big(h+1-\lfloor t/j\rfloor\big)_+. \tag{5}
$$

For each $q\in E$ such that $U\setminus\{q\}\in\mathcal E$, that row is a source with one extra coordinate. It contains $X$, and adding $i$ forces $Z$ since this already holds at $X$. Its size is at least $j$ by monotonicity. If $u$ coordinates have this property we get $S_1\ge uj$.

For each $y\in G_X$ restore all of $E$, or restore all except one of the other $h-u$ coordinates. These $(h-u+1)j$ points are distinct by intersection with $X$ and with $E$. Each closure lies in $Z$ and contains $X$. If it contains $i$, it is $Z$. Without $i$ the only possibilities are $U$ or the row just ruled out. Thus the closures are all $U$ when present and all $Z$ otherwise. In the latter case all restored points miss $i$. Consequently $(h-u+1)j\le t$, proving (5). See [Facets.lean](../formal/Frankl/Facets.lean).

## 3. Finite comparisons

Choose decreasing $0\le T_j\le1/j$ and $0\le g_j\le 1/(2j)$ with $g=0$ outside the first section. Require $L_{j,\infty}\ge g_j$. Fix $k$. Use the ordinary residual $R(j)=L_{jk}$ and, for edges in the marked direction only, the corrected residual

$$
 R(j)=L_{jk}-g_j+1/k-g_k. \tag{6}
$$

Test both in the first section. Write $B(j,h)=R(j)-2hT_k$, independently of the indexed $B_{mj}$. In the direct case take $1\le t\le k$, $m_0=0$, $S=k-t$, $D=tR(t)$. In the other case take $1\le t\le k/2$, $m_0=t$, $S=k-2t$, $D=0$.

When $S=0$ require $D\ge0$. Otherwise set $A=\min_{1\le j\le\min(t,S)} B(j,1)$ and test

$$
 \begin{aligned}
 &D+SA\ge0,\\
 &D+d A+(S-d)B(j,h)\ge0,\qquad d=d(j,h,t),
 \end{aligned} \tag{7}
$$

in the second line for every $h\ge2$, $1\le j\le t$, $2^h j+m_0\le k$, $j+d\le S$. The range for $A$ automatically satisfies $2j+m_0\le k$.

If there are any groups with $h\ge2$, choose one minimizing $B(j,h)$ among them. Its size plus $S_1$ is at most $S$. By (5), $d\le S_1\le S$. The total residual after covering $2hjT_k$ on each group is at least $D+S_1 A+(S-S_1)B(j,h)$. The two endpoints are nonnegative by (7). If there are no such groups the first line suffices. Thus

$$
 \sum_{X\to Z} 2hj T_k\le\sum_{X\to Z}jR(j). \tag{8}
$$

The [Lean proof](../formal/Frankl/Grouping.lean) allows any lower bound $A$ with the required endpoint tests. For instance, at $k=4$, $T_k=1$ and $R(1),\ldots,R(4)=2,2,1,0$, (7) holds, while the preceding direct test at $t=j=1,h=2$ fails. This example illustrates just the homogeneous local comparisons. One may divide both $T_k$ and $R$ by four for the cap on $T_k$.

For the marked direction, (4), (6) and (8) give

$$
 \sum 2hjT_k+\sum jg_j+kg_k+2m_0(1/k-g_k)
 \le \sum jL_{jk}+1. \tag{9}
$$

The one unit per marked destination comes from $M_2$. Each row missing the mark has a single destination, or all its generators leave the shadow, in which case use $L_{j,\infty}\ge g_j$. This pays $g_j$ per generator everywhere, and the last term in (9) gives at least $T_k$ per omission of the marked bit.

For $j\ge K$ extend the profiles as in [section 4 of the preceding note](../flexible/README.md). Put $\theta=K\sum_m A_{mK}\in[0,1]$, require $j(g_j+\sum_m(A_{mj}+B_{mj}))\le\theta$, and take $A_{mj}=K A_{mK}/j$, $B_{mj}=g_j=0$, $T_j=(1-\theta)/j$ starting at $K$. Then $L_{j,\infty}\ge g_j$ and both residuals dominate $(1-\theta)(1/j-1/k)$ whenever $k\ge K$. The earlier two local tests then imply (8), hence (9) by the same identity. Thus only $k<K$ requires (7).


## 4. A cumulative bound on cheap omissions

Suppose $\kappa_s\in[l,h_0]$. On the zero face of an omitted coordinate $q>s$, let $L_q$ consist of points $y$ covered by a full-family row containing the prefix $[s-1]$ but missing $q$, with bit $s$ unrestricted. Lift this downset to the whole section cube by ignoring bit $q$. Inside the shadow of the ideal and on that zero face, $q\in O(y)$ exactly when $y\notin L_q$. To see the nontrivial direction intersect the covering row with the generated row. This keeps the prefix and remains in the ideal. The [prefix argument](../joint/README.md) gives $\mu(L_q)\ge l$, and also $\mu(L_q)\ge\kappa_r$ for each $s<r\le q$.

For all $z\le1-l$ choose $c\in[0,1]$ with $\phi(z)\ge cz$, where $\phi$ is the minimum boundary. If a later shadow $\kappa_r$ is at least $l_r$, use $c'\ge c$ for $q\ge r$ by replacing $l$ with $\max(l,l_r)$. Otherwise put $c'=c$. The entrance estimate [(A4)](../audit/density-zh.md) with decreasing function $T_{J(y)}$ bounds the payment (8) from below by twice the corresponding rate times $T_{J(y)}$ for each omission, after summation. In the first section the last deduction in (9) raises the rate on coordinate 2 to at least $\min(c',c+1/2)$.

For every $q$ and $H_j$, if $q\in O(y)$ then $y$ and $y\cup\{q\}$ have the same closure. Both lie outside $L_q$ and stay together in the same level. All such pairs in direction $q$ are disjoint. Since $H_j$ and $L_q$ are downsets, Harris–Kleitman gives

$$
 2\mu\{y\in H_j:q\in O(y)\}
 \le \mu(H_j\setminus L_q)
 \le (1-l)z_j. \tag{10}
$$

For completeness the correlation inequality for two downsets follows by induction on dimension. Apply it on each of two faces, then use $(a_0-a_1)(b_0-b_1)\ge0$ for their two pairs of relative densities. The base case is immediate. The [Lean derivation](../formal/Frankl/Harris.lean) uses Mathlib's Harris–Kleitman theorem.

Write $f(j)$ for the total binary ones in $0,\ldots,j-1$, and $f_i(j)$ for the ones in bit $i$ only, starting with bit one for the least significant bit. Let $c_i$ be the rates sorted in increasing order. The first section with later floor at $r$ uses $r-3$ copies of $c$, then $\min(c',c+1/2)$, then $c'$ throughout. In the other new profiles every rate equals $c=c'$. Define

$$
 \delta_i=c'-c_i,\qquad R_j=2f(j)/j,\quad
 C_j=c'R_j-\frac2j\sum_i\delta_i f_i(j),\quad
 E_j=\sum_i\delta_i(2f_i(j)/j-(1-l)).
$$

Choose $Y_j$ such that both $Y$ and $T-Y$ are decreasing and nonnegative, with $Y_j=0$ for $j\ge K$. For the part $Y$ of the rate deficit in each coordinate apply (10), summing levels with multipliers $Y_j-Y_{j+1}$. For $T-Y$ the [designated-direction estimate](../joint/README.md) bounds the number of omissions in the first $u$ directions of a class of size $j$ by $\sum_{i\le u} f_i(j)$. Sum this with weights $\delta_u-\delta_{u+1}\ge0$. Finally the number of all omissions in the class is at most $f(j)$, with nonnegative multiplier $1/j-c'T_j$. Applying these three bounds to (1), (2) and (8) gives

$$
 \begin{aligned}
 Q_j &=\frac{a+R_j}{j}-C_j T_j-E_j Y_j-g_j-\sum_{m=1}^2 (2A_{mj}+mB_{mj}),\\
 S(a)-\mathbf1_{s=1}M_2
 &\le \sum_j x_jQ_j-\sum_{m,r}d_{mr}(P_m(z_r)-2z_r). \tag{11}
 \end{aligned}
$$

Here the subtracted $2A$ cancels the $2z$ by summation. In particular the cumulative estimate never bounds individual class sizes by differencing two upper bounds.

## 5. Checking the exit estimates

Ordinary profiles use $P_1(z)=\psi(z)$ and $P_2(z)=\psi(z)-2(z-1/4)_+$ on $[0,1/3]$, justified by the [exit lemma](../boundary/README.md). Here $\psi$ is the piecewise linear minorant of $\phi$ from the [layer note](../layers/README.md). It also supplies the two rates. Selected intervals replace $P_2$ by the second-order function in [exit.json](exit.json). We prove that substitution directly.

On an $N$-interval grid, $N=64$ or $128$, let $p_0$ interpolate $\phi$ at $j/N$ and $p_1,p_2$ interpolate the corresponding two arrays divided by $1024N$. At zero these functions vanish, at one their values are $-m$ for order $m$. For $0\le b\le a\le1$ require

$$
 2p_m((a+b)/2)\le a-b+p_m(b)+
 \max\{p_m(a),p_{m-1}(a)-b\}. \tag{12}
$$

For $m=0$ use just $p_0(a)$ in place of the maximum. For a downset with nested faces of densities $a,b$, the boundary in units of a face is the sum of their boundaries plus $a-b$. The upper face has its own shortfall. The lower face has at most its own shortfall of order $m$, and also at most its shortfall of order $m-1$ plus $b$, since every lower point outside the upper face has a further exit. Induction on dimension now proves $\partial H-D_m(H)\ge p_m(\mu H)$ for all three orders. See [ExitRule.lean](../formal/Frankl/ExitRule.lean). Only $p_2$ is substituted. For instance $p_2(5/16)=9/16$, attained by the first five binary points of the four-cube.

In units of $1/N$ the only possible breaks for (12) are integral $a$ or $b$, even integral $a+b$, and the switching line of the maximum on each strip. The forward program checks their intersections in the triangular domain. The diagonal is automatic. The reverse program cuts each grid square along the line of constant sum and keeps the portion $a\ge b$. On each triangle it finds a common convex mixture of the two affine bounds valid at all three vertices, hence everywhere. In the diagonal half-square the sum passes no interior even breakpoint.

## 6. Numerical certificates and small dimensions

Each [profile table](tables/) records a header with parameter $a$, target and scale $9\cdot10^{11}$. Entries contain $l,h_0$, the minorant depth, $K$, a flag selecting the new exit estimate with $N=2^{\text{depth}+1}$, a tree and its profiles. Each profile lists the scaled integers for $A_1,A_2,B_1,B_2,g,T,Y$, from size one to $K$. Grid and tree conventions are those of the [previous note](../flexible/README.md). All decimals below are exact.

Check $P_m(z)-2z\ge0$ over $[0,h_0]$ if $A_{mK}>0$ so that terms from $r\ge K$ can be discarded. For $j\ge K$ equation (11) gives $Q_j=(a+R_j-2\theta-(1-\theta)C_j)/j$. Find a nonnegative upper bound $U$ by explicit evaluation through 2048 or 4096, then use the decreasing bound $(a+\log_2 j)/j$. The [binary edge bound](../audit/density-zh.md) proves $R_j\le\log_2 j$. Replace $Q_K$ by $U$. It suffices to maximize

$$
 U h_0+\sum_{j<K}\left((Q_j-Q_{j+1})z_j-
 \sum_m d_{mj}(P_m(z_j)-2z_j)\right)
$$

over $0\le z_1\le\cdots\le z_{K-1}\le h_0$. All breakpoints of the exit functions are on the grid. Splits compare one $z_j$ with a grid point, with equality included in both children. On each product of grid intervals this is affine. A maximal equal block of non-grid coordinates at a vertex could be perturbed in either direction. Thus grid maxima suffice. Integrate over weight levels, using each original section's interval for all its ideals.

Take $T^*=\alpha+\tfrac12 t_2+\sum_{i\ge3}t_i$. The first five local scores are $S(3/2)-M_2$, $S(1/2)$, $S(1/2)$, $S(3/2)$ and $S(5/2)$. The following table uses $P0,P4,P2,P1,P,P$ in order for section one. Each of the first four tables covers $\kappa_1\le0.30$. For $\kappa_1\ge0.30$ use the final intervals of $P$ instead. Their rate is unaffected by dropping the floor on $\kappa_5$. The last two rows use the entire table $P$. Section four uses $B$, and section five uses $Fb,Fc,Fd,F$ in order of increasing $\kappa_5$.

| $\kappa_5$ | $\kappa_6$ | First | Second | Third | Fourth | Fifth | Total with tail |
|---|---|---:|---:|---:|---:|---:|---:|
| $[0,.27]$ | $[0,.27]$ | .02359 | .00880 | .00880 | .02740 | .13070 | $54539/1200000$ |
| $[0,.27]$ | $[.27,.30]$ | .02289 | .00817 | .00710 | .02740 | .13070 | $8723/192000$ |
| $[0,.27]$ | $[.30,1/3]$ | .02170 | .00760 | .00600 | .02740 | .13070 | $1741/38400$ |
| $[.27,.30]$ | all | .02068 | .00710 | .00660 | .02740 | .15040 | $54473/1200000$ |
| $[.30,.32]$ | all | .01968 | .00600 | .00600 | .02740 | .17518 | $217529/4800000$ |
| $[.32,1/3]$ | all | .01968 | .00535 | .00483 | .02740 | .18751 | $435793/9600000$ |

The first section uses the lower endpoint on $\kappa_6$ in rows two and three and that on $\kappa_5$ in rows four to six. Sections two and three use the simpler [estimate for designated directions](../joint/README.md) with the same floors. In order, the pairs of tables are $(Q,Q)$, $(Q5,Q1)$, $(Q6,Q2)$, $(Q1,U1)$, $(Q2,Q2)$ and $(Q3,U3)$. Here $Q$ is the [unconditional estimate](../layers/sections/Q.json). Tables $Q1,Q2,Q3$ in [joint](../joint/sections/) allow two early directions. [Auxiliary](auxiliary/) tables $Q5,Q6$ allow three and $U1,U3$ allow one. Using two instead of just one early direction in row five only weakens the estimate.

For columns $s=1,\ldots,5$ multiply by $2^{-s}$. Section six contributes at most $3\kappa_6/128$. Add $7/384$ for sections $s\ge7$, from the sum of $(s-9/2)/(3\cdot2^s)$ using the [large-parameter estimate](../density/README.md). The maximum total is $\rho$. The last two sections are empty. The top row contributes at most $n-1/2$ in unnormalized units. Removing the unused infinite sum from $s=n-1$ on and rounding down the shadow counts from section seven yields, for $n\ge10$,

$$
 2^nT^*\le \rho2^n+(33-2n-R_n)/6,\qquad
 R_n=\sum_{s=7}^{n-2}(2s-9)(2^{n-s}\bmod 3).
$$

The correction is strictly negative by direct verification through $n=16$ and by $R_n\ge0$ thereafter.

**Nine points.** In each ideal the unnormalized scores are multiples of $1/2$. Round each of the first five caps down to that lattice after multiplying by $2^{9-s}$. The second and third scores are nonpositive by the seven- and six-dimensional list checks below. For the sixth use at most three times half the integral shadow bound $\lfloor 8\kappa_6^{\rm upper}\rfloor$, and for the seventh use $5/2$. Including the top gives at most $45/2<512\rho$. Rounding precedes the integral over weights. Empty ideals have score zero.

**Seven and eight points.** Use $\alpha+\sum_{i\ge2}t_i$. In the first section the parameter is now one. The [list enumeration](../layers/README.md) and the [singleton condition](../flexible/README.md) give unnormalized caps $-3$ and $-2$ on six and seven bits, respectively. To specify the filter, a first-section ideal either has just one row, at least three classes of size one, or exactly two such classes with all other sizes even. The empty set and every minimal nonempty row, necessarily a singleton by separation, have class size one. With a unique singleton, all other nonempty rows contain it, and toggling that coordinate pairs the generators of the other classes. On all lists without the filter the score at $1/2$ is nonpositive in both dimensions. There are 2,714 and 259,891 lists. The other small-section bounds from [section 6 of the layer note](../layers/README.md) still apply since the second parameter has decreased to zero and the later parameters are unchanged. Including the top gives $7+1-3=5$ and $8+4-2=10$, both of normalized density $5/128<\rho$.

This proves the complete-order exclusion. The [induction](../boundary/README.md) merges equal columns before handling a missing top. The remaining projections preserve or increase normalized density. The rigidity at a stop, dimensions below seven and adjoining the empty set in the unweighted statement then follow as in the [layer note](../layers/README.md). This proves both claims.

At $n=16$, keeping the half-unit rounding in sections one through five and the integer shadow caps in all later sections gives $2^{16}T^*\le5907/2$. In a strict counterexample with $N=|\mathcal F\cup\{\varnothing\}|$ every $2^{16}t_i$ is at least one for odd $N$ and at least two for even $N$. The order is complete even without merging columns. Subtracting these lower bounds with coefficient sum $29/2$ and rounding to the right parity gives **2,939** for odd $N$ and **2,924** for even $N$. The general conjecture remains open.

## 7. Reproduction

From the repository root run the following with Python 3.10+ and a C++20 compiler. The Python programs need only the standard library.

```sh
python3 -IBS paired/verify.py
python3 -IBS paired/exact.py
python3 -IBS paired/challenge.py
python3 -IBS paired/cubes.py
g++ -std=c++20 -O3 paired/exhaustive.cpp -o /tmp/paired-check
/tmp/paired-check
```

* The [forward checker](verify.py) uses scaled integers and rounds each reward upward before changing to cumulative variables. The [backward checker](exact.py) uses unrounded coefficients, allocates reservations in reverse and checks the minimum one-step amount needed for each high group. Both verify 2,458 profiles and 1,825 auxiliary leaves. See [forward output](verify.txt) and [reverse output](exact.txt).
* [Controls](challenge.py) exercise equality, signed residuals and 14 invalid inputs. See the [transcript](challenge.txt).
* The [direct score test](cubes.py) uses actual forcing probabilities on 9,180 small families and checks all marked choices, giving 97,031,195 cases before grouping identical inputs. It uses the common rate one as the reference for deficits. The [enumeration](exhaustive.cpp) checks (4), (5) and (10) on every nonempty intersection-closed family through dimension five. See the [score](cubes.txt) and [enumeration](exhaustive.txt) transcripts. Finite tests help find errors.
* The [formal project](../formal/README.md) covers selected steps, including the implication from the numerical hypotheses in (7) to (8). The numerical comparisons, parts of the sums and the final induction are outside that formalization.
