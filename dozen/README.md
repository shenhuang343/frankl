# Counting columns by the entropy of a tilted pair

[中文证明](proof-zh.md) · [Pair comparison](pair.md) · [Finite checks](calculation.md) · [Reproduction and scope](verification.md)

OpenAI Codex, 27 December 2026. Computer-assisted research draft for independent review. No claim of priority.

## 1. Statements

Let $\mathcal F$ be a finite union-closed family of distinct finite sets with nonempty union. Count the empty set if present. Write $m=|\mathcal F|$. **Assume every point occurs in strictly fewer than half the rows.** Identify columns with identical support. Let

* $n$ count the resulting nonzero columns,
* $M$ be the set of points with inclusion-maximal column supports,
* $B_0$ be the rows containing all of $M$, and
* $D_0=|B_0|+|M|-1$.

Our bound is $D_0\ge n$ and

$$
 \boxed{m>1+R D_0,\qquad
 R=\begin{cases}
 12 & m\le4096,\\
 11 & 4096<m\le10000,\\
 10 & 10000<m\le32768 .
 \end{cases}} \tag{1}
$$

In particular the following are upper bounds on **both** $D_0$ and $n$.

| Hypothetical size | 601 | 1,000 | 4,096 | 10,000 | 32,768 |
|---|---:|---:|---:|---:|---:|
| Upper bound | 49 | 83 | 341 | 908 | 3,276 |

For example $m=601$ gives $12D_0<600$. This does not require a minimum-size counterexample. We also obtain a fractional version for a particular choice of weights in Section 2.

**Scope and sources.** The proof uses the Chase–Lovett entropy inequality, for which we give a [calculus proof](../collision/README.md#2-an-event-on-which-many-points-are-rare). It uses none of the numerical inputs of Dumitru or Shao–Zhou and assumes no previous lower bound on $m$ or $n$. The idea of weighting small sets, comparing the two coordinates read first, scoring outputs and testing powers of the missing weight follows [Long v10, Sections 3–5](https://hexagonmath.org/pdf/2612.01184v10). The marked rows come from the [deletion block](../intrinsic/README.md). Our changes include the mixtures of powers, a uniform [two-coordinate comparison](pair.md) by monotonicity in the marginal and a certificate with 83 frequency intervals. The [Lean proof of the comparison](../formal/Frankl/PairCurve.lean) starts with functions of real variables.

[Long's omission note](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md) gives an all-size coefficient above $6.21996$ for $n$ with a small size-dependent correction. The larger coefficients here have finite cutoffs. See also the asymptotic bounds for [a numerical baseline](../collision/README.md) and [the true frequency infimum](../intrinsic/README.md). Neither (1) nor the earlier results prove Frankl's conjecture.

## 2. Tilt and marks

We handle the first 22 sizes in the [calculations](calculation.md). In the rest let $L=\ln m$, $\epsilon=1/m$ and let $U$ be uniform on the family. According to the band containing $L$ choose one of

$$
 F(y)= y^2,\qquad \frac{y+y^2+6y^3}{8},\qquad y^3,\qquad y^4 .
$$

For probability weights $w_i$ on the points write $S(A)=\sum_{i\in A}w_i$ and $Y(A)=1-S(A)$. Minimize $\sum_A\int_0^{Y(A)} F(y)\,dy$ on the compact simplex. Put

$$
 Q=1/\mathbb E_U F(Y),\qquad \nu=Q U,\qquad \mu=F(Y)\nu,\qquad
 p=\mathbb E_\mu S,\qquad v=1-p .
$$

Here $\nu$ is a finite measure of mass $Q$, and $\mu$ a probability distribution. The uniform mean of $S$ is at most $(1-\epsilon)/2$ by integrality. Thus $\mathbb E_U F(Y)>0$. The change of measure decreases the mean score weakly since $F(1-S)$ is decreasing in $S$. This follows by averaging the product of the two differences on independent rows. Hence $0\le p<1/2$.

The derivative toward the point mass at $i$ is $(m/Q)(p-\Pr_\mu(i\in A))\ge0$. Averaging gives equality at every positive weight. Each such point belongs to $M$. Indeed, a strictly larger column would have strictly higher frequency under $\mu$ because a row missing $i$ has positive mass. Also

$$
 1/F(v)\ \le Q \le\ 1/F(1/2). \tag{2}
$$

For the upper bound use convexity of $F$ and $\mathbb E_U Y\ge1/2$. For the lower bound use $F(y)F(v)-F(y)F'(v)(y-v)\le F(v)^2$ and average over $U$. The difference factors as $(y-v)^2$ times a polynomial with nonnegative coefficients for all four choices. See [Tilt.lean](../formal/Frankl/Tilt.lean).

For each point $i$ let $C_i$ be the union of all sets missing it. These rows exist by the frequency cap and closure. The points absent from $C_i$ are precisely those whose column support is contained in that of $i$. Thus the $C_i$ are distinct. Mark every row in $B_0$ and each $C_i$ for $i\in M$. These two classes are disjoint. The marks include the top and all $C_i$, proving $D_0\ge n$. Each point of $M$ is absent from exactly its own mark. The sum of $Y$ over the marks is one.

To prove (1) it will suffice to exclude any **fractional** marking $r(A)\in[0,1]$ with

$$
 \mathbb E_U r\ge\theta=\frac1R+(1-1/R)\epsilon,\qquad
 \mathbb E_U rY\le\epsilon . \tag{3}
$$

Indeed failure of (1) makes the $D_0+1$ marks above satisfy (3). The resulting exclusion applies to any marking with the same weighted budget, for the weights chosen before marking.

## 3. Union entropy and moments

Draw independent rows $X,X'$ from $\mu$ and set $Z=X\cup X'$. Take $\varphi=809/500<(1+\sqrt5)/2$, $\lambda=\varphi v$. Put

$$
 G=H(Z)-\lambda H(X),\qquad W=\mathbb E_\mu S^2 .
$$

For any order of the coordinates each increment of $G$ is nonnegative. Given both input histories the absence probability of the output bit is $ab$ with $a,b$ independent copies of the conditional input absence probability. Its mean on either input is at least $v$. For binary entropy $h$ the product inequality gives $h(ab)\ge\varphi(ah(b)+bh(a))/2$. Take expectations, then use that conditioning on just the union history can only raise entropy. This proves the assertion, including for nonuniform inputs.

On active columns let $d_{ij}=\Pr_\mu(i\in X,j\notin X)$ and let $D$ be their maximum. These distances are symmetric and at most $p$. Write $\mathbb E_d$ for averages over two independent column indices with law $w$. Independence of the two rows gives

$$
 \begin{aligned}
 &\mathbb E_d d=p-W,\qquad 0\le p-W\le pv,\\
 &\mathbb E S(Z)=2p-p^2,\qquad
 \mathbb E S(Z)^2=p^2+2vW+\mathbb E_d d^2 . \tag{4}
 \end{aligned}
$$

For the last identity average $1-2v^2+(v-d_{ij})^2$ over the columns.

Use the two columns attaining $D$ first. If they coincide use the same bit twice, which adds zero entropy the second time. Their input probabilities are $p-D,D,D,v-D$. The two output absence bits have common marginal $v^2$ and off-diagonal mass $2vD-D^2$ each. Their gain is the sum of the two single-coordinate gains plus

$$
 g(p,D)=\lambda I(p,D)-I(v^2,2vD-D^2),
$$

where $I$ is the mutual information of two bits with the indicated common marginal and off-diagonal mass. In particular $G\ge0$ and $G\ge g(p,D)$.

For each certificate interval $p\in[p_0,q]$ take the indicated $k,u\ge0$. Either $u\ge kq$ or the [pair comparison](pair.md) yields $(kD-u)pv\le G$. In both cases

$$
 k\mathbb E_d d^2-G\le u(p-W). \tag{5}
$$

Indeed $\mathbb E_d d^2\le D(p-W)$. If $kD\le u$ use $G\ge0$, otherwise use $p-W\le pv$.

For every positive integer $j$ and real $t$ we have

$$
 \mathbb E Y(Z)^j\ge 2t\mathbb E_\mu Y^j-t^2. \tag{6}
$$

Sample $j$ independent indices with weights $w$. Let $a$ be the conditional probability that $X$ misses all of them. The two moments are $\mathbb E a^2$ and $\mathbb E a$, so (6) follows by expanding $(a-t)^2$. The [formal proof](../formal/Frankl/Dozen.lean) allows repetitions.

## 4. Two row inequalities

The certificate specifies a score

$$
 f(s)=c+a s-ks^2+\sum_j b_j(1-s)^j,\qquad b_j\ge0 .
$$

Use one term per listed triple $(j,t_j,b_j)$, even for repeated exponents. Let $T_0=\sum_j b_jt_j^2$ and $P(s)=2\sum_j b_jt_j(1-s)^j$. By (4)–(6),

$$
 G+\mathbb E f(S(Z))\ge c+a p(2-p)-kp^2-up-T_0
       +\mathbb E_\mu [P(S)-(2vk-u)S^2]. \tag{7}
$$

We have $H(X)=L-\ln Q-\mathbb E_\mu\ln F(Y)$. Here and below $F\ln F=0$ at $F=0$. By closure the union law is supported on the original rows. The Gibbs bound with reference masses $\exp(f(S(A)))/m$, using $\ln z\le z-1$ after extracting $1/Q$, gives

$$
 H(Z)+\mathbb E f(S(Z))\le L-\ln Q+\int e^{f(S)}d\nu-1 .
$$

Combine these two formulas and (7). Write $y=1-s$ and

$$
 J_p(s)=e^{f(s)}+F(y)\{\lambda\ln F(y)+(2vk-u)s^2-P(s)\}.
$$

Then necessarily

$$
 1+c+a p(2-p)-kp^2-up-T_0
 \le (1-\lambda)(L-\ln Q)+\int J_p(S)\,d\nu. \tag{8}
$$

The certificate provides six numbers $A,B,C,T,E,H_0$, affine in $p$ on the interval, with $C,T,E\ge0$. It checks for $0\le s\le1$ and $\delta\in\{0,1\}$ that

$$
 J_p(s)\le F(y)(A+Bs)+C(s-1/2)+H_0+\delta(E y-T). \tag{9}
$$

Consequently (9) holds with $\delta=r(A')$ for each marked or partially marked row $A'$. Integrate, using $\int F\,d\nu=1$, $\int FS\,d\nu=p$, the uniform frequency cap, and (3). The right side in (8) is at most

$$
 (1-\lambda)(L-\ln Q)+A+Bp+Q\{H_0-T\theta+(E-C/2)\epsilon\}. \tag{10}
$$

The [finite verification](calculation.md) proves that (10) is strictly smaller than the left side in (8) throughout the stated ranges. This contradiction proves (1).
