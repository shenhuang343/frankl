# Which families approach the optimal internal mean gap?

**AI research draft without independent human peer review.** [中文证明](concentration-zh.md) · [Finite theorem](../formal/Frankl/MeanConcentration.lean) · [Classification](../formal/Frankl/MeanModels.lean) · [Verification](verification.md#refinement)

[Preprint and citation](https://shenhuang343.github.io/frankl/frankl-internal-mean.html) · [Hexagon 2612.11167v1](https://hexagonmath.org/2612.11167v1) · [PDF](../docs/frankl-internal-mean-v1.pdf)

Let $P\subseteq 2^S$ be union-closed and satisfy the [internal condition (1)](refinement.md). Use $s=|S|$, $m=|P|$, $w=\sum_{X\in P}|X|$ and binary logarithms. Define
$$
 G=\frac wm-\frac12\log m,\quad g_*=\frac{14}{15}+\frac12\log(16/5),\quad
 C_*=2g_*,\quad D=2m(G-g_*).
$$
Write $m_V=|P\cap2^V|$. For $m\ge10$ the preceding theorem gives $D>0$.

**Theorem 1.** If $m\ge10$, some $V\subseteq S$ satisfies
$$
 m-m_V+\left|m_V-\frac5{16}2^{|V|}\right|<6000D. \tag{1}
$$
Thus one can delete fewer than $12000m(G-g_*)$ rows to make all remaining rows lie on $V$. The same budget pays for the difference between their count and $5/16$ of that cube. The coefficient here is a sufficient one.

**Theorem 2.** Along sequences with $m\to\infty$ and $G\to g_*$, the set of possible limits of $m/2^s$ is exactly
$$
 \{0\}\cup\{5/(16\cdot 2^k):k=0,1,\ldots\}. \tag{2}
$$
All these limits are possible even if $S$ itself must belong to $P$ and the empty row is forbidden. The [earlier density classification](spectrum.md) concerns sequences approaching equality in the fourth supporting line. Here it is the minimum of $G$ that is approached.

The necessity arguments use the same 90 local bounds as the [mean gap proof](refinement.md). The [constructions](../formal/Frankl/MeanModels.lean) use none of these extra hypotheses. Both theorems concern the internal condition. They leave open the general Frankl conjecture.

## 1. The error at each scale

Put $M=2^s$, $R=M/m$ and $E=2w-m\log m$. We have
$$
 C_*+1/5800\le709/200
$$
by $(16/5)^{87}\le2^{146}$. Whenever $E\ge(709/200)m$, we may take $V=\varnothing$. Indeed $m-m_V+|m_V-5/16|\le m+5/16<6000m/5800$. This also works whenever $D\ge m/5800$.

Ten rows require $s\ge6$. Use [the initial counts](endpoint.md) at dimension six or whenever $10\le m\le12$. In order for $m=10,\ldots,19$ the lower bounds for $w$ are
$$
 35,39,43,48,52,57,61,66,70,75.
$$
Only the first three are needed in higher dimensions. They all give $E\ge(709/200)m$ by [integer comparisons](../formal/Frankl/ShortDefect.lean).

For $s\ge7$, recall $S_P(L)=((s+L)m-2w)/M$. A bound $S_P(L)<Q$ gives a positive remainder $B=QM-((s+L)m-2w)$ and
$$
 D=B+m(\log R+L-QR-C_*).
$$
The following bounds follow by concavity on each interval. A dash in the last column indicates that the estimate $E\ge(709/200)m$ already suffices.

| $R$ | $L$ | $Q$ | Bound on $D-B$ |
|---|---:|---:|---:|
| $[3,3.2]$ | 4 | $2/3$ | $(3.2m-M)/3000$ |
| $[3.2,3.7]$ | 3.2 | $5/12$ | $(M-3.2m)/3000$ |
| $[3.7,5]$ | [three intervals](endpoint.md) | | — |
| $[5,5.7]$ | 2.6 | $103/375$ | — |
| $[5.7,6.4]$ | 2.4 | $23/96$ | $(6.4m-M)/5000$ |
| $[6.4,6.5]$ | 2.17 | $391/1920$ | $.018(M-6.4m)$ |
| $[6.5,7.8]$ | 2.17 | $391/1920$ | — |

Use the log bounds in [the proof up to five](endpoint.md) and [the three lines](refinement.md#4-interpolation-and-induction), adding $\log(13/2)\ge640/237$. At $3.2$ and $6.4$ use the exact values in terms of $\log(16/5)$. See [the formal comparisons](../formal/Frankl/DefectLines.lean). Up to $3.7$ take $V=S$ since the left side of (1) is $(5/16)|M-3.2m|$.

## 2. The second contact and the sparse case

For $5.7\le R\le6.5$ take the minimum split into $A,B'$ on $s-1$ columns. Write $b=|B'|$, $x=M-6.4m$ and
$$
 H=\tfrac{23}{96}M-((s+2.4)m-2w)>0.
$$
The remainder for the line at $2.17$ is $H-23x/640>0$. If $x\le0$ then $D\ge H-x/5000$. If $x\ge0$ then $D\ge H-23x/640+.018x$. In particular $-x\le5000D$, $H\le3D$ and $H\le D$ for $x\le0$.

Use [the sharper alternative at $2.4$](refinement.md#3-three-lines-from-two-successive-deletions). If $S_P(2.4)<479/2000$, then $H>M/12000$. For $x\le0$, $D\ge H>5.7m/12000$. Otherwise $D\ge H/3>6.4m/36000$. Both give $D\ge m/5800$.

In the other case $S_{B'}(1.4)\le0$. The bound $S_A(3.2)<5/12$ and $2S_P(2.4)=S_A(3.4)+S_{B'}(1.4)$ imply
$$
 H>\tfrac{23}{96}M-\tfrac5{24}M-.2(m-b)=b/5+x/32 .
$$
Use the ground of $A$ as $V$. The left side of (1) is $b+|b+5x/32|$. It is the maximum of $-5x/32$ and $2b+5x/32<10H-5x/32$, both less than $6000D$. See [the proof for this interval](../formal/Frankl/MiddleDefect.lean).

For $R\ge7.8$ induct on the dimension. If the lower face has at most nine rows, use [the short lower-face estimate](refinement.md#4-interpolation-and-induction), which gives $E\ge(709/200)m$ when $m\ge13$. Otherwise $D(P)\ge D(A)+b/5800$ by (9) in that proof. The inductive choice of $V$ for $A$ still works for $P$. Its restricted count is unchanged and the cost increases by $b$. This proves (1).

## 3. Limiting densities and constructions

For $k=s-|V|$, (1) and the triangle inequality give
$$
 \left|\frac m{2^s}-\frac5{16\cdot2^k}\right|
 <12000\,\frac m{2^s}(G-g_*).
$$
The right side tends to zero. The only accumulation point of the positive values in (2) is zero. This proves necessity. See [DefectSpectrum](../formal/Frankl/DefectSpectrum.lean).

Start with [families of density $5/16$](profile.md) with $G\to g_*$ and no empty row. They use every coordinate. Otherwise the internal count on a ground of one fewer point would exceed one third of that cube. Hence their top row is $S$. Add one new coordinate and the single new row consisting of the enlarged ground. This preserves union closure. In the upper face there is just the old top, with shadow of size one and density less than $1/3$. The [adjunction lemma](../formal/Frankl/ShadowLift.lean) therefore preserves the internal condition.

This changes $(s,m,w)$ to $(s+1,m+1,w+s+1)$. The density tends to half the old limit. The gap increases by at most $(s+1)/m$, which tends to zero, since initially $m=(5/16)2^s$ and the same estimate on the ratio holds after any fixed number of steps. The [unconditional construction](../formal/Frankl/MeanModels.lean) proves the upper approximation to $g_*$ at every level, keeping $(s+2)/m$ arbitrarily small. The lower bound follows either from (2) in the preceding note, or directly for the constructions since the decrease in $G$ per step is at most $w/(m(m+1))+\tfrac12\log(1+1/m)\le s/(m+1)+1/(m\ln 4)$. Letting the number of steps grow and choosing an increasingly accurate example for each step count gives zero as well.

In Lean, `Clusters` uses arbitrarily large row counts, density within any positive tolerance, and a one-sided upper approximation to $g_*$. `Realized` also requires the full row, absence of the empty row and the dimension estimate. In the presence of the lower bound these formulations give exactly the sequential assertions by taking tolerances tending to zero.
