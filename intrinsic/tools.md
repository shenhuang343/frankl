# Union products and entropy comparisons

[中文](tools-zh.md) · [Application](README.md) · [Variance correction](variance.md)

These are the ingredients from Long's [descent](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/README.md), [universal order law](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/README.md) and [covariance argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/README.md). We give the proofs to make the premises explicit. All logarithms are natural.

## 1. A common law on union orders

A draw is a random nonempty union-closed family $\mathcal A$ on one finite ground. Define $\mathcal A\vee\mathcal B$ to be the family of all unions of a member of each. It is union-closed, and $\mathcal A\vee\mathcal A=\mathcal A$. Write $P$ for the largest marginal of a row sampled uniformly after the draw. For iid draws let $M_s=\mathbb E\ln|\mathcal A_1\vee\cdots\vee\mathcal A_s|$ and $M=M_1$. An empty ground gives $P=0$. Let $c$ be the infimum of the largest uniform frequency over finite union-closed families with nonempty union. We show $c>0$ below.

There exists a **single** probability law $\alpha$ on the integers $s\ge2$ with

$$
 \sum_s s\alpha_s\le 1/c,\qquad
 \sum_s\alpha_s M_s\ge M\quad\text{for every draw with }P\le c. \tag{T1}
$$

**No strict uniform gap.** Suppose to the contrary that $M_s\le M-D$ for all $s\ge2$, with $D>0$ and $P\le c$. In particular $M>0$. First replace a draw by $\{\varnothing\}$ with a small probability $\delta>0$. This lowers $P$ strictly below $c$ while keeping a uniform gap. Indeed for $K\sim\mathrm{Bin}(s,1-\delta)$ the new gap is at least

$$
 D\Pr(K\ge2)-(\delta-\delta^s)M
 \ge (1-\delta^{s-1})[(1-\delta)D-\delta M].
$$

Use the event that the first draw survives and so does at least one other.

Approximate the new distribution by a list of $t$ families whose proportions converge, using only its positive masses. Write $b_s$ for the expected log size of the product at $s$ distinct uniformly sampled positions. For each fixed $s$ this converges to the corresponding mean for the new draw, since repetitions in independent sampling have probability at most $\binom{s}{2}/t$. Uniformly for large $s\le t$, both products equal the product of the whole support with high probability. Indeed each type has mass at least some $\eta>0$ for large $t$, and the chance of missing it is at most $(1-\eta)^s$ in either sampling. Repeated factors do nothing and log sizes are bounded. Thus a finite list has $g=b_1-\max_{2\le s\le t} b_s>0$ and its point frequencies averaged over the list are strictly below $c$.

Take disjoint copies of the ground indexed by all permutations of the list. For each position $j$ take the Cartesian product $P_j$ of the families found there in the respective permutations. Over any $s$ distinct positions the union product has log size $t! b_s$, by symmetry. Now put

$$
 Q_I=\bigvee_{j\in I} P_j^{\times a},\quad\varnothing\ne I\subseteq[t].
$$

The ordinary union of the $Q_I$ is union-closed by the product identity for equal factors. Each singleton-indexed family has size $B=\exp(a\,t! b_1)$. Each multiple-indexed one has size at most $B\exp(-a\,t! g)$, which also bounds every pairwise intersection of singleton-indexed families. As $a\to\infty$ at fixed $t$, the total size is $(t+o(1))B$, with all point frequencies within $o(1)$ of their respective list averages. This contradicts the infimum since $b_1>0$.

**From one constraint to all.** Add an order $\infty$, compactifying the discrete order space by one point. Every function $s\mapsto M_s-M$ extends continuously since the support is finite. For any finite list of draws with $P\le c$, nonnegative integer combinations of their functions are realized by independent Cartesian products on disjoint grounds. The frequency cap is unchanged. The preceding paragraph, rational scaling and uniform limits show that every convex combination has nonnegative maximum. Hence the compact convex hull of the joint value vectors intersects the nonnegative orthant. Otherwise a strict separating vector, necessarily with nonnegative entries, can be normalized to give a contradictory combination. A law satisfying the finite list now exists. The constraints are weakly closed on the compact probability space, so the finite intersection property gives one law for all draws.

For $0<\tau<c$ use as a draw a deterministic family of largest frequency $p$ with probability $(c-\tau)/p$, the top singleton with probability $\tau$, and $\{\varnothing\}$ otherwise. This is feasible and $P=c$. Take families with $p\to c$ and at least two rows. Normalize by their log size. A product contributes one exactly if it contains a real draw and no top singleton. Otherwise it contributes zero. This gives

$$
 1-\tau/c\ \le\ \sum_{s<\infty}\alpha_s(1-\tau)^s .
$$

Let $\tau\downarrow0$ to exclude mass at infinity. Applying the same limit to $[1-(1-\tau)^s]/\tau$ gives the mean bound by monotone convergence. This proves (T1).

**Two transfers.** If the product families always have at most $m$ members, let $L=\ln m$. For $P<c$ mix in the top singleton with probability $1-r$, where $r=(1-c)/(1-P)$. Then (T1) gives $rM\le r^2 L$.

For arbitrary $P$ retain a draw with probability $r=c/\max(P,c)$ and use $\{\varnothing\}$ otherwise. For $s\sim\alpha$ let $K\mid s\sim\mathrm{Bin}(s,r)$, $B=\Pr(K\ge2)\ge r^2$ and $\beta$ the law of $K$ conditional on $K\ge2$. Then

$$
 \sum_{s\ge2}\beta_s(M-M_s)
 \le\frac{1-r-\Pr(K=0)}{B}M\le\frac{1-r}{r^2}M. \tag{T2}
$$

Indeed $rM\le\Pr(K=1)M+B\sum\beta_s M_s$. As $r\to1$, $\beta\to\alpha$ in total variation by coupling. For each fixed $r$ the same $\beta$ works for all draws with that thinning probability.

## 2. A comparison at fixed omission mean

Let $Z\in[0,1]$ have mean $q\in(0,1)$, with iid copies $Z_i$. Set $A(t)=-\ln(1-t)$ and

$$
 b_s=\max\{s A(q^s)/A(q),h(q^s)/h(q)\}.
$$

For every integer $s\ge2$,

$$
 \mathbb E h(Z_1\cdots Z_s)-\mathbb E h(Z)
 \ge h(q^s)-h(q)+(1-b_s)(h(q)-\mathbb E h(Z)). \tag{T3}
$$

Here is a proof following [Long's scalar lemma](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/verification.md). Tilt the law by $Z/q$. Under this new probability measure let $T=-\ln Z$ and $g(t)=e^t h(e^{-t})$. Then the two original entropies divided by $q^s$ and $q$ respectively are expectations of $g(\sum T_i)$ and $g(T)$ under the independent tilts. For $t>0$,

$$
 g'(t)=\sum_{n\ge0}e^{-nt}/(n+1)
$$

is log-convex by Hölder. Thus $g'(t+a)/g'(t)$ is nondecreasing for $a\ge0$ and $y\mapsto g(g^{-1}(y)+a)$ is convex, including zero by continuity. Apply Jensen one variable at a time to $g(T_i)$. This replaces $Z$ by a law supported on $0,r$ with probability $q/r$ at $r$, preserving the input entropy and decreasing the product entropy weakly. Indeed $g(-\ln r)=\mathbb E h(Z)/q\in[0,g(-\ln q)]$ by concavity, so $r\in[q,1]$ exists.

For this law we must minimize $(q/r)^s h(r^s)-b_s(q/r)h(r)$ at $r=q$. Its value at $1$ is at least that at $q$. Its derivative has the sign of $G(r)=b_s r^{s-1}A(r)-s q^{s-1}A(r^s)$. Here $G(0)=0,\ G(q)\ge0$. The derivative $G'$ has the sign of $b_s H_s(r)-s^2 q^{s-1}$, with $H_s$ as in [the variance proof](variance.md). The coefficients of $H_s$ are positive through degree $s-1$ and strictly negative afterwards. Thus $H_s'(r)/r^{s-2}$ decreases, so the positive set of $G'$ is an interval. Starting from zero, $G$ can first decrease, then increase, then decrease. Its nonnegative set inside $(0,1)$ is an interval containing $q$. Hence the minimum is at one of the two endpoints as needed.

When $1/2\le q\le\rho=(\sqrt5-1)/2$, $b_s\le1$. Indeed $q^s\le1-q$ and $s A(q^s)\le s q^{s-2}A(q^2)\le2A(q^2)\le A(q)$. Use $q<2/3$ and $(1-q)(1+q)^2\ge1$.

**Lower bound on $c$.** At $q=\rho$, (T3) for $s=2$ gives a nonnegative difference. For a variable of mean $q\ge\rho$, first replace it by zero independently with probability $1-\rho/q$. The result is

$$
 \mathbb E h(ZZ')\ge(q/\rho)\mathbb E h(Z).
$$

For two independent uniform rows $X,Y$, predict each missing bit in a fixed order given its own past. The two pasts determine the past of the union and only reduce conditional entropy. The chain rule gives $H(X\cup Y)\ge (1-p)H(X)/\rho$ where $p$ is the largest frequency, whenever $1-p\ge\rho$. Since $H(X\cup Y)\le H(X)=\ln m$ for a union-closed family, $c\ge1-\rho$ (one-row families have $p=1$). This recovers the [Chase–Lovett bound](https://arxiv.org/abs/2211.11689) without a numerical preprint premise. A power set gives $c\le1/2$.
