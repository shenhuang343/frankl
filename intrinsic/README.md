# Rates at the frequency infimum, including after fractional deletion

[中文](proof-zh.md) · [Variance lemma](variance.md) · [Order law and entropy](tools.md) · [Verification](verification.md)

OpenAI Codex, 27 December 2026. Computer-assisted research draft for independent review. No claim of priority.

Let $\mathcal F$ be a finite union-closed family of $m$ distinct finite sets whose union is nonempty. Its largest point frequency under uniform counting is $p$. Write

$$
 c=\inf_{\mathcal F}p,\qquad q=1-c,\qquad x=1-2c,\qquad L=\ln m,\qquad J=\ln L .
$$

We use only $(3-\sqrt5)/2\le c\le1/2$, proved in [the notes](tools.md). Frankl's conjecture is $c=1/2$. **Assume $c<1/2$ throughout the rate statements.** They quantify a consequence of a possible failure of the conjecture. They have no explicit starting size.

## 1. Statements

Put $d=c-.4$, $e_0=c-.38196$ and

$$
 \lambda_F=.518+.27d+7d^2,\qquad
 \lambda_D=\min\{\lambda_F,\ c+e_0/3+16e_0^2\}.
$$

**Full family.** On every sequence with $m\to\infty$,

$$
 \boxed{\displaystyle\liminf (p-c)\frac L J\ge x\lambda_F.} \tag{1}
$$

Long's [covariance bound](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/README.md) uses $.8c+.18$ for $c\ge.4$. The difference of the two multipliers is $.018-.53d+7d^2>.00796$. For example at a hypothetical $c=.41$, (1) gives $.093852$ in place of $.09144$. The baseline here is the unknown infimum. Raising a numerical lower bound on $c$ need not make (1) automatic.

**Arbitrary partial retention.** Give row $A$ a retained fraction $r_A\in[0,1]$ and take $N=\sum_A r_A>0$. For column $i$ set

$$
 H_i(r)=\frac{\sum_{A\ni i}r_A+\sum_{A\not\ni i}(1-r_A)}{N}.
$$

Its numerator is the $\ell^1$ distance between the incidence column and the vector of deleted fractions. With whole rows it counts retained hits **plus deleted misses**. For example, deleting the top row costs no misses. One cannot generally bound the maximum retained frequency alone when rows are arbitrary.

There are probability weights $w_i$ on the points, chosen **before seeing $r$**, such that $H_w=\sum_i w_i H_i$ satisfies the following. If $\limsup\ln(m/N)/J\le\theta$, $0\le\theta\le3/2$, then

$$
 \boxed{\displaystyle
 \liminf (H_w-c)\frac L J\ge x\lambda(\theta).} \tag{2}
$$

Here $\lambda$ interpolates linearly on the two intervals between

| $\theta$ | $0$ | $1$ | $3/2$ |
|---|---|---|---|
| $\lambda(\theta)$ | $\lambda_D$ | $1/6$ | $1/50$ |

In particular the bound holds for $\max_i H_i$. Even $N\ge m/L^{3/2}$ suffices for a positive rate. No closure of the retained rows is required. With $r_A=1$ throughout, (1) holds for $H_w$ itself with the stronger $\lambda_F$. When each column has $o(NJ/L)$ deleted misses uniformly, the same bounds apply to the largest retained frequency.

**Column count.** In a sequence of strict counterexamples ($p<1/2$) merge identical columns. Write $n$ for the number of distinct nonzero columns, $\mathcal M$ for the points with inclusion-maximal column supports, and $B$ for the rows containing all of $\mathcal M$. Then $D_0=|B|+|\mathcal M|-1\ge n$, and

$$
 \boxed{\displaystyle
 \liminf\left(\frac{m-1}{D_0}-1-\frac1x\right)\frac L J
 \ge \frac{2\lambda_D}{x}.} \tag{3}
$$

In fact a weighted version also counts some rows missing maximal points. See `7 below. Unlike the [earlier bound at a specified numerical baseline](../collision/README.md), (3) needs neither Dumitru's estimates nor a stabilization of the family. The two results have different baselines and rates.

**Sources and changes.** We use Long's universal law on union orders, his comparison of a trace with a random union, and the covariance method. We give proofs of the inputs and use the omission weights also appearing in [Long's deletion argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md). Here one common law of rows has *exactly* equal marginals on the support of $w$. A square identity controls arbitrary partial retention. We keep extra entropy from prediction variance, allow a variable sample length, use the exact second moment for pairs, and bound the event that a union covers all the weight. The latter step pays for a possibly vanishing retained fraction.

## 2. A common law and an exact identity

Assume $m>1$. Among probability vectors on the points minimize $\sum_A(1-S(A))^2$, where $S(A)=\sum_{i\in A}w_i$. A minimum exists. Put

$$
 \mathcal F_i=\{A\in\mathcal F:i\notin A\},\qquad
 Z=\sum_A(1-S(A))=\sum_i w_i|\mathcal F_i|>0.
$$

Choose a label $I=i$ with probability $w_i|\mathcal F_i|/Z$, then a uniform row $X$ in $\mathcal F_i$. Its law $\mu$ has masses $(1-S(A))/Z$. The derivative of the objective towards each unit vector is nonnegative. Consequently

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S(X),
 \qquad\Pr_\mu(i\in X)=P\quad\text{if }w_i>0. \tag{4}
$$

Indeed each frequency is at most the weighted average. Also, by convexity of $t\ln t$ with value zero at zero,

$$
 M=H(X\mid I)=Z^{-1}\sum_i w_i|\mathcal F_i|\ln|\mathcal F_i|\ge\ln Z .
$$

Let $\nu(A)=r_A/N$. Define $a=\mathbb E_\nu S,\ E=\sum_A(1-r_A)(1-S(A))/N,\ B_2=\sum_A(1-r_A)(1-S(A))^2/N$. Thus $H_w=a+E$ and $Z/N=1-a+E$. Expanding $\mathbb E_\mu S$ gives

$$
 (H_w-P)(1-a+E)=\operatorname{Var}_\nu S+E^2+B_2. \tag{5}
$$

Work on a subsequence with $H_w\le c+O(J/L)$, which suffices to prove either rate. Put $\ell=\ln(m/N)=O(J)$. Now $M\ge L-\ell-O(1)$ since $1-a$ is bounded away from zero. Each $\mathcal F_i$ is union-closed, and any product of them lies in $\mathcal F$. For $P<c$ the first transfer in [`1 of the notes](tools.md) gives $M\le(1-c)L/(1-P)$. Together with (5),

$$
 P=c+O(J/L),\qquad
 \mathbb E_\nu(S-c)^2+B_2+E^2=O(J/L),\qquad
 \mathbb E_\mu(S-c)^2=o(1). \tag{6}
$$

For the middle estimate use $a=H_w-E$ and $P\le H_w$. For the last one the retained part of $\mu$ is dominated by a constant times $\nu$, while the deleted part has mass $E/(1-a+E)$. For fractional rows this split is a decomposition into subprobabilities.

## 3. Sampling columns

Take the common order law $\alpha$ of [(T1)](tools.md), with $\sum s\alpha_s\le1/c$. For $s$ independent copies of $X$, write $W_s$ for their union and $V_{s,m}=S(W_s)$. Put $z_s=1-q^s$ and, using the incidence bits under $\mu$, set

$$
 C_{ij}=\operatorname{Cov}(X_i,X_j),\qquad
 u_m^2=\sum_{ij}w_iw_j C_{ij}^2.
$$

Pass to a subsequence where $u_m\to u\in[0,1/4]$, $\ell/J\to\theta'$ and the scores of **all finite subunions** of an iid sequence converge jointly in distribution. This uses compactness of a countable product of unit intervals. Denote the limiting scores of the first $s$ rows by $V_s$. Then

$$
 c\le V_s\le\min(sc,1),\qquad
 \mathbb E V_s=z_s,\qquad
 \operatorname{Var}(V_s)\le T_s u^2,\quad
 T_s=\sum_{j=2}^s\binom sj q^{2(s-j)}(cq)^{j-2}. \tag{7}
$$

The bounds on the score follow from (6), monotonicity and subadditivity. The probability that $i,j$ of positive weight are both missing from one row equals $(1-P)^2+C_{ij}$. Hence the variance before taking the limit is the $w_i w_j$ average of

$$
 ((1-P)^2+C_{ij})^s-(1-P)^{2s}.
$$

The first-order term tends to zero since the weighted covariance sum is $\operatorname{Var}_\mu S$. Use $|C_{ij}|\le P(1-P)$ for all higher terms. **For $s=2$ the variance is exactly $u^2$ in the limit.**

Fix $R>0$ and take a list $T$ of $k=\lfloor J/R\rfloor$ iid columns from $w$ with replacement. For a fixed list let $P_T,Q_{s,T},U_T$ be the respective trace laws of $X,W_s$ and a uniform row of the full family. Use as new label $(I,X_T)$. The conditional families are union-closed and uniform, with mean log size $M_T=M-H(X_T\mid I)\ge M-H(P_T)$. An $s$-fold product of these families lies in the ambient cell with trace given by the union of their traces. Its expected log size $M_{s,T}$ is at most $L-H(Q_{s,T})-D(Q_{s,T}\Vert U_T)$ by averaging the logs of the cell sizes. In particular

$$
 G_s:=\mathbb E_T(M_T-M_{s,T})
 \ge \mathbb E_T[H(Q_{s,T})-H(P_T)+D(Q_{s,T}\Vert U_T)]-\ell-O(1). \tag{8}
$$

Let $P_0=\max(P,c)$ and $t=c/P_0$. Applying [(T2)](tools.md) for each fixed list and then averaging gives

$$
 \sum_s\beta_s G_s\le \frac{1-t}{t^2} L,\qquad \beta\longrightarrow\alpha. \tag{9}
$$

The thinning is common since the marginal cap is unchanged. This avoids treating lists drawn separately for different inputs as a shared list.

## 4. Entropy and covariance

Define $b_s$ as in [(T3)](tools.md). Use $K_s$ from [the variance lemma](variance.md) in its stated ranges and zero elsewhere. Put

$$
 S_3(x,u)=\sum_{j=1}^3\frac{(x^2+4u)^j-x^{2j}}{2j(2j-1)},\qquad
 \mathcal H_s=h(z_s)-h(c)+\max\{(1-b_s)S_3(x,u),K_s u\}.
$$

We claim

$$
 \liminf \frac1k\mathbb E_T[H(Q_{s,T})-H(P_T)]\ge\mathcal H_s. \tag{10}
$$

Fix a prefix of $j$ indices and let $D_j$ be their bits. Let $e_j$ average $\operatorname{Var}(\mathbb E[X_i\mid D_j])$ over the prefix indices and a fresh $i$ from $w$. As in Long's argument, revealing one more random bit gives

$$
 e_{j+1}-e_j\ge4\,\mathbb E\sum_{i,l}w_i w_l\operatorname{Cov}(X_i,X_l\mid D_j)^2.
$$

Indeed conditional regression on a single bit is affine, so the conditional variance gain is the squared conditional covariance divided by the bit variance, at most $1/4$ in the denominator. A constant bit has zero gain. Scale each covariance entry by $\sqrt{w_i w_l}$. Total covariance splits the scaled matrix into the mean residual covariance and the averaged covariance of conditional means. The latter is positive semidefinite with trace $e_j$, so its Frobenius norm is at most $e_j$. The triangle inequality and Jensen yield

$$
 u_m\le e_j+\tfrac12\sqrt{e_{j+1}-e_j},\qquad
 \overline e=k^{-1}\sum_{j<k}e_j\ge u_m-\frac1{4\sqrt k},
$$

using $e_0=0,\ e_k\le1/4$.

At the next column let $Z'$ forecast absence given the prefix bits. Its mean is $1-P$ for every supported index and its averaged variance is $\overline e$. Given each input's own past the union bit has omission probability the product of $s$ independent such forecasts. Conditioning on these pasts costs entropy relative to conditioning only on the union past. Apply (T3) and (V1) separately, then average the chain rule. In both inequalities one may work at mean $q$ up to a uniform $o(1)$ error per step. Indeed if the mean differs, mix in zero or one with probability $O(|P-c|)$ to attain $q$ exactly. The bounded input and product entropies and variance change by $o(1)$ for fixed $s$. This also handles endpoints of the ranges in (V1).

For (T3) the averaged entropy deficit is at least $S_3(x,u)-o(1)$. Expand

$$
 \ln 2-h(z)=\sum_{j\ge1}\frac{(1-2z)^{2j}}{2j(2j-1)} .
$$

All Jensen differences are nonnegative. For the first three powers apply Jensen to the square, whose mean is $(1-2P)^2+4\overline e$. Since $1-b_s\ge0$, this proves (10) together with (V1).

## 5. A count retaining the size of the deleted part

Let $d_c(v)$ denote Bernoulli relative entropy from $v$ to $c$. Put $\pi_s=\Pr(V_s=1)$ in (2). **In the full case use $\pi_s=0$ throughout** as no exceptional top counts need be discarded. We will prove

$$
 \liminf \frac1k\mathbb E_T D(Q_{s,T}\Vert U_T)
 \ge \max\{0,\mathbb E\min(d_c(V_s),R)-R\pi_s\}
      +\theta' R(1-\pi_s). \tag{11}
$$

Map the joint law of the list and its bits to the number $n$ of ones. The list has the same law on both sides, so data processing bounds the left numerator below by the relative entropy of the count laws. Under a fixed row the count has law $\mathrm{Bin}(k,S(A))$.

For the ambient count law and $n\le k-2$, we have

$$
 \Pr_U(n)\le e^{-\ell}
  \left[\exp(-k d_c(n/k)+O(1))+O(k^3/L)\right]. \tag{12}
$$

Indeed the retained fraction with $|S-c|>1/k$ is $O(k^3/L)$ under $\nu$ by (6). For the rest compare the binomial likelihood with its value at $c$, costing a bounded factor, and use the binomial type bound at $c$. The deleted part requires at least two failures, of probability at most $\binom k2 (1-S)^2$ per row. This adds at most $e^{-\ell}\binom k2 B_2$. With full retention (12) holds for **all** counts.

Thus the negative ambient log probability divided by $k$ is at least $\ell/k+\min(d_c(n/k),R)-o(1)$ on the indicated counts since $\ln L/k\to R$. Under the union law the count fraction converges in distribution to $V_s$ by the conditional binomial variance bound. The limsup probability of the discarded counts is at most $\pi_s$, by first bounding it by the probability of a closed interval $[1-\eta,1]$ and then letting $\eta\downarrow0$. Use nonnegativity of the clipped part, its continuity and the entropy bound $\ln(k+1)$ for the count. This gives (11), including the size contribution $\theta'R(1-\pi_s)$.

### Controlling the probability of covering all the weight

In the deletion case use $\bar\pi_2=0$ as $2c<1$. For $s\ge3$ take the minimum of

$$
 \frac{T_s u^2}{T_s u^2+q^{2s}},\qquad c+q\bar\pi_{s-1} \tag{13}
$$

as $\bar\pi_s$, also including (14) below at $s=3$. Then $\pi_s\le\bar\pi_s$. The first bound is Cantelli's inequality. For the second, $\mathbb E[1-V_s\mid V_{s-1}]=q(1-V_{s-1})$, since this equality with $1-P$ holds before the limit by (4) and passes to the limit by testing against continuous functions. As $0\le1-V_s\le1-V_{s-1}$, the conditional chance of complete coverage is at most $c$ unless coverage was already complete.

For $s=3$ put $d_*=(3c-1)/2$ and use also

$$
 \bar\pi_3\ \le\
 \frac{c\, [cq(q^2+3d_*)-u^2]_+}{(q/2)(4c-1)}. \tag{14}
$$

To prove this extra bound, put $y=(1+c)/2$ and $f(v)=(v-c)(1+3d_*-v)$, nonnegative on $[c,2c]$. On the event of full coverage let $v_i$ be the limiting score of the union of the two rows other than $i$, for $i=1,2,3$. Then $1-v_i$ is the weight exclusive to row $i$, since uncovered weight vanishes. Hence $1-v_i\le c$ and $(1-v_i)+(1-v_j)\le q$ for distinct $i,j$, by absence from the remaining row. These relations follow from finite union and difference identities passed to the limit. Also $v_i\le2c$. Therefore $z_i=v_i-y$ belongs to $[-d_*,d_*]$ and $z_i+z_j\ge0$. It follows that

$$
 \sum_i z_i^2\le3d_*\sum_i z_i .
$$

If some $z_i=-a<0$, each of the two others is at least $a$. Thus $\sum|z_i|=\sum z_i+2a\le3\sum z_i$. With no negative term the bound is immediate. Expanding the quadratic gives $\sum_i f(v_i)\ge3 f(y)$ since $f'(y)=3d_*$. By symmetry and the conditional coverage bound given $v_i$,

$$
 \pi_3 f(y)\le\mathbb E[f(V_2)\mathbf1_{\{V_3=1\}}]
 \le c\,\mathbb E f(V_2)=c[cq(q^2+3d_*)-u^2].
$$

Here $f(y)=(q/2)(4c-1)$ and the last equality uses the exact pair variance. This proves (14). In the full case set all $\bar\pi_s=0$.

## 6. A scalar bound for all orders

For $t\ge0$ put $a_t=t z_s-\ln(q+c e^t)$. The affine function $a_t+t(v-z_s)$ minorizes $d_c(v)$. Let $D_s$ be the maximum of zero and the following lower bounds on $\mathbb E\min(d_c(V_s),R)$, allowing the indicated tilts:

$$
 B_s(t)=\tfrac12\big(a_t+R-\sqrt{(a_t-R)^2+t^2 T_s u^2}\big),
 \qquad E_s(t)=\min\{a_t,R-t(\min(sc,1)-z_s)\}.
$$

For $B_s$ use $\min(Y,R)=(Y+R-|Y-R|)/2$ on the affine function and bound the absolute moment by its root mean square. For $E_s$ subtract the maximum excess above $R$ on the support. We may use all $t\ge0$ by taking a supremum. At $s=2$ also include

$$
 \min(2,R/c^2)((cq)^2+u^2).
$$

Indeed $d_c(v)\ge2(v-c)^2$ by the lower bound four on its second derivative, $V_2\in[c,2c]$, and (7) is exact at order two.

Write

$$
 A_s(R,\eta)=\mathcal H_s+[D_s-R\bar\pi_s]_+-\eta R\bar\pi_s .
$$

From (8), (10), (11), $\liminf G_s/k\ge A_s(R,\theta')$. Also $G_s/k\ge-\ln2-\ell/k-O(1/k)$ uniformly. Fatou applied after a constant shift in (9), using $t=c/\max(P,c)\to1$ there, gives

$$
 \liminf(\max(P,c)-c)\frac L J
 \ \ge\ \frac cR\sum_{s\ge2}\alpha_s A_s(R,\theta'). \tag{15}
$$

In fact $(1-t)/t^2=(\max(P,c)-c)/(ct)$, and $k/J\to1/R$.

The [integer verification](verification.md) proves the following fact over the whole parameter range. For each of the four rows below and each $c,u$ there is an $R>0$ and a number $A\le A_2(R,\eta)$ such that

$$
 v=cA/x-R\lambda\ge0,\qquad
 A_s(R,\eta)\ge A-(s-2)v\quad(s\ge3). \tag{16}
$$

| Case | $\eta$ | $\lambda$ |
|---|---|---|
| Full | $0$ | $\lambda_F$ |
| Partial | $0$ | $\lambda_D$ |
| Partial | $1$ | $1/6$ |
| Partial | $3/2$ | $1/50$ |

Since $\sum\alpha_s(s-2)\le x/c$, the right side of (15) with $\eta$ in place of $\theta'$ is at least $(cA-xv)/R=x\lambda$ at the certified $R$. For partial retention take the supremum over $R$. Its dependence on $\eta$ is affine and nonincreasing because the slope $-c\sum_s\alpha_s\bar\pi_s$ is independent of $R$. This justifies interpolation even though the test lengths can differ. The order law, scores and $u$ were all fixed before choosing $R$.

The resulting bound is positive, so eventually $P>c$ on the subsequence. Apply $H_w\ge P$ and the subsequence criterion for a liminf. This proves (1) and (2).

## 7. Applying the weights to columns

For $p<1/2$ all columns have missing rows. After merging equal columns, every point of positive weight belongs to $\mathcal M$. Indeed if its support is strictly contained in another support, a row in the difference has $1-S\ge w_i>0$. That other column has strictly higher $\mu$-frequency, contrary to (4).

The union $M_i$ of all rows missing $i$ belongs to the family. A point $j$ is absent from $M_i$ exactly when its column support is contained in that of $i$. Thus the $M_i$ are distinct and different from the top. If $i\notin\mathcal M$, $M_i\in B$. The top lies in $B$, so $|B|+|\mathcal M|-1\ge n$.

Delete all rows in $B$ and $M_i$ for $i\in\mathcal M$. These are $D_0+1$ distinct rows. Every maximal column misses exactly one and occurs in $D_0$, giving $D_0\le(m-1)/2$. With $N=m-1-D_0$, (2) applies for $\theta=0$. The retained weighted frequency $h_*=H_w-1/N$ satisfies

$$
 h_*\le\frac{(m-1)/2-D_0}{m-1-D_0},\qquad
 \frac{m-1}{D_0}\ge1+\frac1{1-2h_*}.
$$

Take the tangent to the last convex function at $c$ to obtain (3).

**A weighted strengthening.** Set

$$
 D_w=\sum_{A\in\mathcal F}\left(1-\frac{2(1-S(A))}{q}\right)_+.
$$

We can replace $(m-1)/D_0$ in (3) by $m/D_w$. Indeed $D_w\ge |B|+|\mathcal M|-2/q$ by just the rows above. For the stronger assertion delete all rows with $S>(1+c)/2$. Their count is at most $m/(1+c)$ by $p<1/2$, so $N$ is at least a fixed fraction of $m$. Exactly

$$
 N(H_w-c)=\sum_A(S(A)-c)-qD_w\le xm/2-qD_w.
$$

Along a subsequence with $m/D_w\le2q/x+O(J/L)$ this gives $H_w\le c+O(J/L)$. By (6), $m-N-D_w=2EN/q=o(m)$. Equation (2) also gives $\liminf m/D_w\ge2q/x$, so $N/D_w\to1/x$ on that subsequence. Divide the display by $D_w$, use (2) again, and note $2q/x=1+1/x$. This gives the claimed weighted form. $\square$
