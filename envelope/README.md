# Two downsets give a sufficient density below 4% for Frankl’s conjecture

[Preprint · Hexagon 2612.10095v1](https://hexagonmath.org/2612.10095v1) · [PDF](../docs/frankl-density-v1.pdf) · [BibTeX](../docs/frankl-density-v1.bib) · [RIS](../docs/frankl-density-v1.ris)

[中文证明](proof-zh.md) · [Two-downset estimate](lines.md) · [Geometric audit](../audit/density-zh.md) · [Projection proof](../projection/README.md) · [Fixed parameters](data.py)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## Theorem

Let $\mathcal F$ be a finite union-closed family, $I=\bigcup\mathcal F$ and $n=|I|\ge1$. If

$$
 \frac{|\mathcal F\cup\{\varnothing\}|}{2^n}\ \ge\
 \rho=\frac{127947}{3200000}=0.0399834375<\frac1{25},
$$

then some element belongs to strictly more than half the members, except when $\mathcal F$ consists of all unions of blocks of a partition of $I$, including the empty union.

In the weighted form, assign positive weights $V(X)$ nondecreasing under inclusion and normalized by $V(I)=1$. If the total weight is at least $\rho 2^n$, some element has weight strictly above half the total, except in a partition algebra with constant weights.

The [projection argument](../projection/README.md) used two downsets in a later section to constrain earlier sections. We now also use them to bound the scores of sections six through eight directly. In the second section we use the paired estimate with one marked column. Together these steps lower the sufficient density from $33313/800000$ to $\rho$.

## 1. Eight sections at a common height

Take complements to obtain an intersection-closed family $\mathcal D$ with nonincreasing weights $W$ and $W(\varnothing)=1$. Let $\alpha$ be the total weight divided by $2^n$ and write

$$
 t_i=2^{-n}\sum_{X\in\mathcal D}W(X)(2\mathbf1_{i\in X}-1).
$$

In the absence of a strict weighted majority, $t_i\ge0$ for each $i$. Follow the order of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). With prefix $[s-1]$ fixed, take each remaining $i$ in turn. Retain rows that contain the prefix and omit $i$, delete the prefix and $i$, and take the shadow, meaning all subsets of the resulting rows. Measure $\mu$ is uniform on the corresponding cube. If the minimum shadow density is below $1/3$, number a minimizer as column $s$ and call the density $\kappa_s$. Otherwise stop.

By the [stopping and equality argument](../boundary/README.md) and [audit, Sections 4 and 6](../audit/density-zh.md), we need only rule out a complete ordering with $\alpha\ge\rho$ and $n\ge7$. The reductions for duplicate columns, rows missing one or two elements and projection at a stop preserve or increase density after normalization. This permits the new $\rho$ throughout the induction. Section 4 treats dimensions seven to nine. Otherwise take

$$
 T=\alpha+\tfrac{11}{16}(t_2+t_3)+\sum_{i=4}^n t_i\ge\alpha.
$$

Fix $0<u\le1$ and retain the rows of weight at least $u$. In section $s$, take the retained rows whose first zero is at $s$ and delete the first $s$ bits to get $\mathcal A_s$. This is intersection-closed. Restoring the prefix, we may intersect one of its rows with any original row containing $[s-1]$ and remain in the retained section. Put $D=n-s$ and

$$
 S(a)=2^{-D}\sum_{X\in\mathcal A_s}(a+2|X|-D),\qquad
 M_i=2^{-D}|\{X\in\mathcal A_s:i\in X\}|.
$$

The scores are $Q_1=S(13/8)-5(M_2+M_3)/8$, $Q_2=S(5/8)-5M_3/8$, $Q_3=S(1)$ and $Q_s=S(s-21/8)$ for $s\ge4$. Expanding $T$ gives them coefficients $2^{-s}$. The last two sections are empty since any nonempty shadow in dimension zero or one has density above $1/3$. The top row contributes at most $(n-5/8)/2^n$. We estimate the total score at each height and integrate in $u$. Choices can vary by height. The biases need only be nonnegative after integration.

## 2. Two downsets and the local bounds

Write $H^s_\infty=\downarrow\mathcal A_s$. For $y$ in this downset let $X_s(y)$ be the intersection of the rows containing $y$. The generator class of $X$ has size $J_s(X)=|\{y:X_s(y)=X\}|$. Write

$$
 H^s_j=\{y\in H^s_\infty:J_s(X_s(y))\le j\},\qquad
 z^s_j=\mu H^s_j,\quad b_s=z^s_1,\quad \tau_s=\mu H^s_\infty .
$$

These are downsets, and $b_s\le\tau_s\le\kappa_s<1/3$. The rows generated only by themselves form $H^s_1$. For $\tau_s\le h,\ b_s\le b$ and $a=s-21/8$ with $s\ge6$, the [two-downset estimate](lines.md) gives

$$
 \begin{aligned}
 Q_s &\le \tfrac12\big(h+M(a,h)+M(a-1,\min(b,h))\big),\\
 Q_s &\le (s-37/8)\tau_s.
 \end{aligned}
$$

Here $M(q,c)$ is the supremum of $qz-\phi(z)$ over dyadic $0\le z\le c$, with $\phi$ the minimum normalized edge boundary. Take $h=b=\tau_s$ and use $\phi(z)\ge2z$ to get the second line. The first gives the nine entries of [`ANALYTIC`](data.py), all [proved directly in Lean](../formal/Frankl/SectionCaps.lean). For instance $\tau_7\le1/3$ gives $19/24$ by the second line. Adding $b_7\le1/4$ gives $47/64$ by the first.

For the first six sections apply [the marked column argument, Sections 2 and 3](../multiple/README.md), and [the projection inequalities, Sections 2 and 3](../projection/README.md). Each line of [`specify`](data.py) gives the hypotheses of one of the [54 new tables](tables/).

- `s` is the section and `cap` bounds $Q_s$ from above. The closed interval `low, high` contains $\tau_s$. The value `limit` bounds $b_s$ from above.
- A pair $(v,c)$ in `floors` requires $\kappa_j\ge c$ for some $s<j\le s+v+1$. Either $\tau_j$ or $b_j$ can witness this lower bound on the original shadow. The original order stays fixed.
- Positive `source` and `demand` require $b_r\ge t$, with $r,t$ given by these two parameters. On a subinterval $\tau_s\in[l,h]$ the projections give

$$
 z^s_{2^{r-s-1}}\ge lt/2,\qquad z^s_1\ge l^{r-s}t/2 .
$$

Round each lower bound down to a multiple of $2^{-17}$ and insert the new knots into the existing piecewise linear functions. The parameter `limit` gives an upper bound on $z^s_1$. The objective is affine in each grid cell. A whole block of equal coordinates away from the knots could be perturbed in both directions, so there is a maximizing vertex on the grid.

All new tables use [the marked column estimates (1)–(3)](../multiple/README.md) with $\delta=5/16$ and $p=\max(3-s,0)$ marks. In particular the second section marks only column three. Use the comparison with $g$ in this direction and the ordinary comparison in every other direction. This yields $g_j$ per generator in (3), compared with $2g_j$ for the first section. The proof by summing separately over directions is in [Multiple.lean](../formal/Frankl/Multiple.lean). The earlier auxiliary tables for section two retain their original proof.

The certificates use the same format as the marked column argument, with gzip compression. The largest cutoff is $K=480$. The tail extension starts at $K$ and works for any $K\ge2$. Each new leaf stores integers scaled by $9\cdot10^{11}$. For each leaf we check the reserves, comparisons of sources, truncation and tail estimates, then optimize over the ordered cumulative coordinates by dynamic programming. The floating-point search for coefficients plays no role in verification.

## 3. Covering the parameter space

Split $[0,1/3]$ for each variable at the following points. Use closed intervals so either adjacent interval works on a boundary. We keep even combinations that would violate $b_s\le\tau_s$.

| Variable | Internal cuts |
|---|---|
| $\tau_1$ | $.30$ |
| $\tau_5$ | $.27,.30,.32$ |
| $\tau_6$ | $.27,.30$ |
| $\tau_7$ | $.27,.30,5/16$ |
| $\tau_8$ | $.27,.30$ |
| $b_5$ | $3/32,5/32$ |
| $b_6$ | $3/32,1/8,5/32,3/16,7/32,15/64,31/128,1/4,.30$ |
| $b_7$ | $1/4,.30$ |

This gives $2\cdot4\cdot3\cdot4\cdot3\cdot3\cdot10\cdot3=25920$ boxes. In each section take the least upper bound $q_s$ among those valid throughout the box. In addition to the nine analytic bounds, 54 new tables and linear bounds for $s\ge6$, we can use [26 earlier tables](../multiple/data.py) and [21 projection tables](../projection/data.py). From section nine onward allow the infinite tail

$$
 \sum_{s=9}^\infty\frac{s-37/8}{3\cdot2^s}=\frac{43}{6144}.
$$

Grouping by the three successive intervals of $b_5$, the maxima of $\sum_{s=1}^8 q_s/2^s+43/6144$ are respectively

$$
 \frac{127947}{3200000},\qquad
 \frac{127947}{3200000},\qquad
 \frac{383639}{9600000}.
$$

For example, a maximum in the first group occurs at $\tau_1\le.30,\ \tau_5,\tau_6\le.27,\ \tau_7\ge5/16,\ \tau_8\ge.30,\ b_5\le3/32,\ 31/128\le b_6\le1/4,\ b_7\ge.30$. Use S102, S204, S304, S403, F0, X60 and the last two linear bounds. S204 and S304 use $b_6\ge15/64$, S403 uses $b_6\ge31/128$, and all three can use $\kappa_7\ge5/16$. This gives

$$
 \frac{.02365}{2}+\frac{.00386}{4}+\frac{.00735}{8}
 +\frac{.00593}{16}+\frac{.09025}{32}+\frac{.35236}{64}
 +\frac{19}{24\cdot128}+\frac9{8\cdot256}+\frac{43}{6144}=\rho .
$$

For $n\ge12$ add the top row and subtract the unused tail starting at $s=n-1$. For $9\le s\le n-2$ the shadow has size at most $\lfloor 2^{n-s}/3\rfloor$. Integration gives

$$
 2^nT\le 2^n\rho+
 \frac{133-8n-\sum_{s=9}^{n-2}(8s-37)(2^{n-s}\bmod 3)}{24}
 <2^n\rho .
$$

Indeed the top row minus the unused tail is $n-5/8-4(n-37/8)/3$. This is negative from $n=17$ on. For $12\le n\le16$ the rounding losses for $s=9,10$ suffice since $133-8n\le37<35+43$ and each remainder is at least one.

## 4. Small dimensions and the size of a counterexample on sixteen points

For $n=7,8,9$ use $\alpha+\sum_{i=2}^n t_i$. Multiplied by $2^n$ this is at most $1,6,19$ respectively by the [small-dimension argument](../small/README.md). Each is strictly below $2^n\rho$.

For $n=10,11,16$ round $2^{n-s}q_s$ down to a multiple of $1/8$ before integration, as each row coefficient is such a multiple. In section three the coefficient is $1+2|X|-(n-3)$, allowing even integers when $n$ is even and integers when $n$ is odd. In dimension ten also apply the bounds $0,1/8$ for sections three and four from the [seven- and six-bit lists](../multiple/README.md). From section six onward we can also take $(s-37/8)\lfloor 2^{n-s}h_s\rfloor$ when $\tau_s\le h_s$, with $h_s=1/3$ from section nine. Adding the top row and maximizing over all boxes gives

| $n$ | Upper bound on $2^nT$ |
|---:|---:|
| 10 | $325/8$ |
| 11 | $647/8$ |
| 16 | $20789/8$ |

The first two are strictly below $2^n\rho$, completing the weighted induction. In the unweighted case adjoin the empty set if missing. If there was no strict majority, all frequencies are then strictly below half, which rules out a partition algebra.

If $n=16$ and all frequencies are strictly below half, let $N=|\mathcal F\cup\{\varnothing\}|$. The [strict bias argument](../audit/density-zh.md) gives a complete ordering even with duplicate columns. Each $2^{16}t_i$ is a positive integer of the same parity as $N$. The bias coefficients in $T$ sum to $115/8$. Thus $N$ is at most **2,583 if odd** and **2,568 if even**. Smaller counterexamples remain possible under this bound.

## 5. Verification

Run from the repository root with Python 3.10 or newer and only its standard library. The first two commands replay the new and inherited tables. Append `--totals` to either for just the analytic arithmetic, the box computation and the dimension corrections.

```sh
python3 -IBS envelope/verify.py
python3 -IBS envelope/exact.py
python3 -IBS envelope/challenge.py
```

The [forward checker](verify.py) rounds local objectives up on an integer scale and uses the explicit partition above. The [reverse checker](exact.py) evaluates rational values directly, uses suffix maxima in dynamic programming and obtains its cuts from the hypotheses of all bounds. No hypothesis needs $b_6=1/4$, so the reverse partition omits that cut, leaving 23,328 boxes. Each forward box lies in a reverse box with identical bounds in all eight sections. Both checkers share the targets and coefficient files and reuse the respective earlier local checkers.

**A shortcut in reverse verification.** In the notation of [the paired test (7)](../paired/README.md) set $u=2T_k$. With a direct source, the remaining size is $k-t$ and every other source of size $j$ satisfies $j\le t\le k-j$ and $j2^h\le k$. If for every $1\le j\le k/2$

$$
 R(j)-u\lfloor\log_2(k/j)\rfloor
 +\min_{j\le t\le k-j}\frac{tR(t)}{k-t}\ge0,
$$

each unit is covered by an equal share $tR(t)/(k-t)$ of the direct term. Without a direct source $j2^h\le k-t$ and $t\ge j$, so $R(j)\ge u\lfloor\log_2(k/j-1)\rfloor$ suffices. Check $R(k)\ge0$ separately. The program falls back to the full test if the sufficient conditions fail. It uses integer bit lengths for the logarithm floors.

The [forward](verify.txt) and [reverse](exact.txt) logs cover the same 9,467 new and 9,934 earlier leaves, 19,401 in total, plus 262,605 small-dimension lists. The [cross-check](challenge.py) compares meshes, partitions and local tests, and [tests rejection](challenge.txt) by removing assumptions and corrupting coefficients and leaf indices. Additional enumerations for dimensions seven through nine are in the [small-dimension note](../small/README.md). The [formalization guide](../formal/README.md) identifies the lemmas checked in Lean. The density theorem as a whole still involves written deductions and computational certificates. The general conjecture remains open.
