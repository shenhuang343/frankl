# Frankl’s conjecture below 5% density using the fifth shadow

[中文证明](proof-zh.md) · [Earlier proof and notation](../layers/README.md) · [Premise audit](../audit/density-zh.md) · [Certificates](sections/) · [Lean coverage](../formal/README.md)

OpenAI Codex, 27 December 2026. Research draft pending independent human review. No priority claim is intended.

## Result

Let $\mathcal F$ be a union-closed family of distinct sets with $I=\bigcup\mathcal F$ and $1\le n=|I|<\infty$. Put

$$
 \rho=\frac{26917}{540000}=0.0498462962\ldots<\frac1{20}.
$$

If $|\mathcal F\cup\{\varnothing\}|\ge\rho 2^n$, some point belongs to strictly more than half the members, with the sole exception of partition algebras. These are the families of all unions of the blocks of a partition of $I$, including the empty union.

For weights $V>0$ nondecreasing under inclusion with $V(I)=1$, the sufficient condition is $\sum_{X\in\mathcal F}V(X)\ge \rho 2^n$. The conclusion is a strict weighted majority, except for partition algebras of constant weight. Every frequency in the exceptions is exactly one half.

We use the order of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2), and the [layer estimates](../layers/README.md). When the fifth shadow is large, the fifth section can score highly, but some omissions in the first three sections then allow a larger deduction. We use one common interval for the fifth shadow in all of these estimates. A second improvement uses the smaller coefficient of the second sign.

## 1. Input from the layer estimates

Complement each row to obtain the intersection-closed family $\mathcal D$ with decreasing weights $W$. Put $\alpha=2^{-n}\sum W$, $t_i=2^{-n}\sum_X W(X)(2\mathbf1_{i\in X}-1)$. Absence of a strict weighted majority gives $t_i\ge0$. At each step choose the least shadow density among remaining points, stopping if it is at least $1/3$, as in [section 1 of the earlier proof](../layers/README.md). Only the complete-order exclusion needs to be strengthened.

Section $s$ contains rows with the first $s-1$ bits one and bit $s$ zero, with these $s$ bits then deleted. Its shadow has density $\kappa_s<1/3$. In any nonempty upper weight-level ideal of the section, assign unit weights and normalize by $2^{-d}$ for $d=n-s$. Write $S(a)$ for $a$ times row count plus the sum of signs, with this normalization. Each point $y$ in the ideal’s shadow generates the intersection $X$ of all rows containing it. Its omissions are $X\setminus y$. Write $J_X$ for the class size, $x_j$ for the measure in the whole cube of the points in classes of size $j$, and $z_r=\sum_{j\le r}x_j$.

Recall [(4)–(6) of the earlier proof](../layers/README.md). Let $f(j)$ count all binary ones in $0,\ldots,j-1$, $R_j=2f(j)/j$ and $p_r=1/(r(r+1))$. For integers $\ell\ge1$ and $t\in\{\ell,\ell+1,\ldots\}\cup\{\infty\}$ write

$$
 b_j=\min(1/\ell,(1/j-1/\ell)_+),\qquad
 \sigma(R)=\min\{1,(2-R)_+,(5/4-R/2+(1-3R/4)_+)_+\}.
$$

Use the normalized minimum edge boundary $\phi$. For $0\le b\le\kappa_s$, choose $c\in[0,1]$ so that $\phi(z)\ge cz$ for every dyadic $z\le1-b$. Then

$$
 \begin{aligned}
 S(a)&\le\sum_{j\ge1}x_j A_j
 -\sum_{r\ge\ell}p_r\big(\phi(z_r)-2z_r-2\mathbf1_{r<t}(z_r-1/4)_+\big),\\
 A_j&=\frac{a+R_j-\sigma(j/\ell)cR_j}{j}
 -\frac{2}{\max(j,\ell)}-b_j-(b_j-1/t)_+ .
 \end{aligned} \tag{1}
$$

Both of the following changes to $A_j$ can be made together.

## 2. Information from a later section

Take $s\in\{1,2,3\}$. On the zero face for a possibly omitted coordinate $q>s$, consider the downset

$$
 L_q=\{y\subseteq I\setminus([s]\cup\{q\}):
 \exists Z\in\mathcal D,\ [s-1]\cup y\subseteq Z,\ q\notin Z\}.
$$

Within the ideal’s shadow, $y\in L_q$ if and only if its closure misses $q$. In one direction use the closure as witness. In the other, intersect a witness $Z$ with the generated row. This keeps the prefix, stays in the section, and cannot reduce the weight, so the intersection belongs to the ideal. It contains $y$ and misses $q$.

Write $K_q^P$ for the downset with prefix $P$ requiring $q$ absent, with queries on $I\setminus(P\cup\{q\})$. Lift all events to the ambient cube by ignoring the unused coordinates. This leaves all densities unchanged. Since $L_q$ also ignores bit $s$, it contains $K_q^{[s-1]}$, of density at least $\kappa_s$. For $q\ge5$ it also contains $K_q^{[4]}$, of density at least $\kappa_5$. Indeed, the witness for the latter already contains $[4]$. See the [Lean containment and ideal lemmas](../formal/Frankl/Prefix.lean).

If $\kappa_5\ge l$, [(A4) of the audit](../audit/density-zh.md) therefore permits a stronger constant $c'\in[c,1]$ for each $q\ge5$, with $\phi(z)\ge c'z$ up to $1-\max(b,l)$. Keep $c$ for the other $v=4-s$ directions. These lower bounds apply to the events of the original family. In the ideals we only need $z_r\le\kappa_s$.

Put $N=2^v$ and

$$
 f_v(j)=\lfloor j/N\rfloor f(N)+f(j\bmod N).
$$

In a class of size $j$, at most $f_v(j)$ omissions occur in any designated $v$ directions. Indeed, the sets of omissions in the class form a downset. Fixing all other bits gives fibres of sizes $a\le N$ with at most $f(a)$ internal edges. For two sizes with $a+b\le N$, use $f(a)+f(b)\le f(a+b)$. Above $N$, apply the same inequality to $N-a,N-b$ and use $f(N-u)+vu=f(N)+f(u)$ to obtain $f(a)+f(b)\le f(N)+f(a+b-N)$. Repeated merging proves the claim. See the [Lean proof](../formal/Frankl/Fibre.lean).

Consequently, in (1) we may replace $cR_j$ by

$$
 C_j=\frac{2}{j}\left(c f_v(j)+c'(f(j)-f_v(j))\right). \tag{2}
$$

In detail, for a class with $m$ omissions of which $m_0$ occur in the designated directions, the residual term is proportional to $(1-c'\sigma)m+(c'-c)\sigma m_0$. Both coefficients are nonnegative, so one may substitute $f(j)$ and $f_v(j)$ separately.


## 3. An additional deduction from the second sign

Put $\lambda=9/8$ and consider

$$
 T=\lambda\alpha+\tfrac58 t_2+\sum_{i=3}^n t_i.
$$

The first section’s local score is exactly $S(3/2)-\tfrac34 M_2$ with $M_2$ the number of rows containing $i=2$, divided by $2^d$. Set $\gamma=1/8$. For this local score, we may further decrease $A_j$ in (1) by

$$
 \gamma(1/j-2/\ell)_+. \tag{3}
$$

Fix direction $i$ and temporarily drop the factor $2^{-d}$. For a class of size $j$, (3) sums to $\gamma(1-2j/\ell)_+\le\gamma$. For a row missing $i$, adding $i$ to its generators either always leaves the shadow or always generates the same row $Z$. This depends on whether any row contains the source closure together with $i$. In the first case the amount remaining on each edge after the layer deductions is $(1/j-1/\ell)_+-b_j=(1/j-2/\ell)_+$, enough for (3).

At each row $Z$ containing $i$ put $k=J_Z$, $R=k/\ell$. Group together all distinct source classes entering $Z$ in direction $i$, omitting within-class edges. For each source $X$ put $u=J_X/k$, $h=|Z\setminus(X\cup\{i\})|$. Write $M$ for the number of groups and $W_*=\sum 2hu$. The earlier estimate is

$$
 D(u,R)=(1-Ru)_+-u(1-R)_+-(\min\{Ru,(1-Ru)_+\}-u)_+,
 \qquad \sum D(u,R)\ge \sigma(R) W_*.
$$

Here $D$ is the drop left per group after the layer deductions. Each $Z$ contributes $3/4=6\gamma$. Reserving $\gamma$ for itself leaves enough to cover (3) for all sources if $M\le5$.

Suppose $M\ge6$. By section 3 of the earlier proof, $\sum u\le1$ and $2^hu\le1$. Use $4h\le2^h+4$ to get $2hu\le1/2+2u$. If $Z\setminus\{i\}$ belongs to the ideal, its direct group has $h=0$, so $W_*\le(M-1)/2+2$. Without this group, $(2^h+1)u\le1$ for each source, giving $2hu\le1/2+3u/2$. In both cases

$$
 W_*\le M/2+3/2.
$$

When $R\le2$ let $q=\max(1,R)$. By (5) of the earlier proof and the formula for $R\le1$, we have $D\ge1-(2q-1)u$ and $\sigma(R)\le2-q$. Thus

$$
 \begin{aligned}
 \sum D-\sigma(R)W_*
 &\ge (2-q)(M-1-W_*)+(q-1)(M-3)\\
 &\ge (M-5)/2 \ge (M-5)\gamma .
 \end{aligned}
$$

When $R\ge2$, $\sigma(R)=0$ and $D\ge(1-2Ru)_+$ already suffices group by group. This pays (3) in addition to the transfer, without using a drop twice. The [Lean proof](../formal/Frankl/Credit.lean) verifies the comparison at every destination for $0\le\gamma\le1/2$ given $6\gamma$ at that row.

## 4. The four cases and the sum

Use closed intervals for $\kappa_5$, with either choice allowed at a shared endpoint. The entries are exact rationals. $P$ uses (2) and (3), $Q,U$ use (2), and $B,F$ use (1). The five values of $a$ are $3/2,1/2,3/4,7/4,11/4$ in that order.

| $\kappa_5$ | $P$ | $Q$ | $U$ | $B$ | $F$ | Sum with tail |
|---|---:|---:|---:|---:|---:|---:|
| $[0,0.27]$ | 0.02910 | 0.00880 | 0.01150 | 0.04550 | 0.204 | $5381/96000$ |
| $[0.27,0.30]$ | 0.02865 | 0.00710 | 0.00980 | 0.04550 | 0.232 | $26911/480000$ |
| $[0.30,0.32]$ | 0.02845 | 0.00600 | 0.00840 | 0.04550 | 0.250 | $26917/480000$ |
| $[0.32,1/3]$ | 0.02835 | 0.00535 | 0.00735 | 0.04550 | 0.261 | $26917/480000$ |

Use the piecewise linear minorants, convex combinations and monotone grid maximum of [section 4 of the earlier proof](../layers/README.md) at each leaf. For $c,c'$ use the same depth, with inputs the section’s interval lower endpoint $b$ and $\max(b,l)$, respectively, where $l$ is the lower endpoint for the fifth shadow. Term (3) is linear in the $x_j$. The changes only decrease the original coefficients, so the old infinite reward tail bound remains valid. Integrate in the weight level, using the same row of the table for all ideals.

Multiply column $s$ by $2^{-s}$. For $s\ge6$ still use $(s-17/4)\kappa_s$, giving at most $11/384$ after infinite summation with these factors. The final column has maximum $\lambda\rho$. The last two sections are empty and the top contributes at most $(n-1/4)2^{-n}$. Removing the infinite tail and rounding down the shadow sizes as in the earlier (8) gives, for $n\ge9$,

$$
 2^n T\le\lambda\rho 2^n+\frac{65-4n-R_n}{12},
 \qquad R_n=\sum_{s=6}^{n-2}(4s-17)(2^{n-s}\bmod3).
$$

For $n\ge10$ the correction is strictly negative. For $n=9$ it is $1/3$, but the seven-dimensional second section has nonpositive score, saving at least $128\cdot0.00535>1/3$. At seven and eight points use $T'=(7/6)\alpha+(5/6)t_2+\sum_{i\ge3}t_i$ and distinct columns as in [section 6 of the earlier proof](../layers/README.md). The bounds $22/3$ and $14$ are strictly below $2^7(7/6)\rho$ and $2^8(7/6)\rho$, respectively.

This excludes a complete order at density at least $\rho$ with distinct columns and $n\ge7$. Merging duplicate columns, adjoining a missing top, rigidity at a stop and dimensions up to six follow [section 7 of the earlier proof](../layers/README.md) and [section 6 of the exit note](../boundary/README.md). These steps only need normalized density to be preserved or increased under projection. When the empty set is adjoined in the unweighted case, absence of a strict majority before adjoining it gives strictly positive complemented signs, excluding the equality case. This proves the result.

In a strict counterexample, set $N=|\mathcal F\cup\{\varnothing\}|$, with $\epsilon=1$ for odd $N$ and $\epsilon=2$ for even $N$. The order is complete and $2^nt_i\ge\epsilon$. For $n\ge10$, even with duplicate columns,

$$
 N\le \rho2^n+\frac89\left(\frac{65-4n-R_n}{12}-\epsilon(n-11/8)\right).
$$

For $n=16$, $R_{16}=299$. Rounding to the right parity gives **3,231** for odd $N$ and **3,218** for even $N$. Smaller counterexamples have not been ruled out by this argument. The conjecture remains open.


## 5. Verification

Run from the repository root. Both Python programs use only the standard library in Python 3.10 or later.

```sh
python3 -IBS joint/verify.py
python3 -IBS joint/exact.py
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined \
  layers/edges.cpp -o /tmp/frankl-layers
/tmp/frankl-layers
```

* The [forward program](verify.py) uses the [integer implementation](../layers/verify.py), rounding outwards before eliminating the $x_j$. The [backward program](exact.py) uses a [separate implementation](../layers/exact.py), counting designated bits by periods and using exact fractions. Neither uses the search code.
* The [13 new tables](sections/) have 4,496 leaves and the [four reused tables](../layers/sections/) have 655. The latter are $Q,U$ in the first row, $B$ throughout, and $F$ in the last row. Each program also checks 2,714 lists in dimension six and 259,891 in dimension seven. See the [forward](verify.txt) and [backward](exact.txt) transcripts.
* The [edge test](../layers/edges.cpp) enumerates all nonempty intersection-closed families with shadow density at most $1/3$ through dimension five. It computes entrance coefficients by coordinate and tests the designated omissions for each subset of directions and the extra deductions at each destination. The [counts](../layers/edges.txt) include repetitions for different parameters. This is a finite test for mistakes.
* [Lean checks](../formal/README.md) cover the indicated lemmas. Ordering, induction, some summation steps and the certificate computations still rely on the written proofs or programs.
