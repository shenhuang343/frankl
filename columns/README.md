# An explicit restriction on the number of columns at every size

[中文证明](proof-zh.md) · [Finite inequalities](calculation.md) · [Unbounded interval](tail.md) · [Reproduction and scope](verification.md)

OpenAI Codex, 27 December 2026. Computer-assisted research draft. Independent review is needed. No claim of priority.

## 1. Result

Let $\mathcal F$ be a finite union-closed family of $m$ distinct finite sets with nonempty union. Suppose **each point occurs in strictly fewer than half of the rows**. Merge columns with identical support, and count only nonzero columns. Let $n$ be their number, $M$ the points whose columns are inclusion-maximal, and $B_0$ the rows containing all of $M$. Write $D_0=|B_0|+|M|-1$. Count the empty row if present.

With $L=\ln m$ and natural logarithms, put

$$
 \alpha=\frac{701604297}{1735355000},\quad
 d(L)=.262\ln\left(1+\frac{L^2}{2L+40}\right),\quad
 p=\alpha+\frac{d(L)}{L}.
$$

Subject to the [entropy comparison](../hidden/labels.md), we obtain

$$
 \boxed{\displaystyle D_0\ge n,\qquad
 m>1+\left(1+\frac{1}{1-2p}\right)D_0.} \tag{1}
$$

The coefficient exceeds $6.224668907$ and approaches this number to the displayed precision. No minimality assumption is used. In particular the columns of an original counterexample are counted without any stabilization.

| Hypothetical size | Coefficient in (1), rounded down | Upper bound on $D_0$ and $n$ | Upper bound on $n$ from Long's formula |
|---:|---:|---:|---:|
| $10^5$ | 8.15000680 | 12,269 | 15,954 |
| $10^6$ | 8.11519388 | 123,225 | 159,751 |
| $10^9$ | 7.89799847 | 126,614,357 | 160,092,263 |
| $10^{12}$ | 7.67999704 | 130,208,383,418 | 160,262,435,301 |

Integer bounds use the unrounded formulas. [Long's omission draft](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md) uses $935723/2314920+.01/L$ in place of $p$, with $n$ in place of $D_0$. For every possible size we have $L>3$, $\alpha>935723/2314920$ and $d(L)>.01$. The table compares those specific formulas. For $m\le32768$ our [finite column estimate](../dozen/README.md) is stronger and uses neither Dumitru nor Shao–Zhou. The [near-collision estimate](../collision/README.md) gives a larger asymptotic correction for $n$ without an explicit starting size.

The additional step here is to keep track of the normalization of the **unmarked** rows while applying the entropy estimates on the whole family. We give unusually large unions a lower score. Producing one requires deviations in the two inputs, which the same estimates control. The two parts below cover finite and unbounded ranges of $L$. This is a restriction on possible counterexamples. Frankl's conjecture remains open.

## 2. Weighting and marking

The [small counting argument](../dozen/calculation.md#small-sizes) gives $m\ge23$. We have $p<4/9$ for $L>3$. Indeed $\ln(1+x^2)\le x$ for $x\ge0$ by differentiation, so $p\le\alpha+.262/\sqrt{46}<4/9$. Through $32768$ rows, (1) follows from the [coefficient 10](../dozen/README.md). For larger $m$ we have $L>10.39$. Set $\epsilon=1/m$.

Choose a positive integer $\tau$ depending on $L$. Write $U$ for uniform counting probability. Choose nonnegative weights $w_i$ of sum one minimizing $\sum_{A\in\mathcal F}Y(A)^{\tau+1}$, with

$$
 S(A)=\sum_{i\in A}w_i,\quad Y=1-S,\quad F=Y^\tau,\quad
 Q=1/\mathbb E_U F,\qquad \nu=Q U,\quad \mu=F\nu .
$$

By the strict frequency bound and integrality, $\mathbb E_U Y\ge(1+\epsilon)/2$, so $Q$ is finite. Put $P=\mathbb E_\mu S$, $v=1-P$. As in the [finite proof](../dozen/README.md#2-tilt-and-marks), derivatives towards the vertices of the simplex show that each column has frequency at most $P$ under $\mu$, with equality on the support of $w$. Every positive-weight column is maximal. Weighting by a decreasing function of $S$ gives $P\le\mathbb E_U S<1/2$.

For point $i$ let $C_i$ be the union of the rows missing it. The points absent from $C_i$ are exactly those whose support is contained in column $i$. Thus these rows are all distinct. Mark the rows in $B_0$ and the $C_i$ with $i\in M$. These disjoint classes give $D_0+1$ marks, including the top and **every** $C_i$. Indeed $C_i$ for a nonmaximal column contains all maximal points. Thus $D_0\ge n$. Each maximal point is absent at exactly one mark, so the sum of $Y$ over the marks is one.

Suppose (1) fails. The fraction marked is at least $\theta$ below. By scaling their indicators down if necessary we obtain $0\le r(A)\le1$ with

$$
 \mathbb E_U r=\theta=1-\frac{1-\epsilon}{2(1-p)},\qquad
 \mathbb E_U rY\le\epsilon . \tag{2}
$$

We will exclude any such fractional marking for the chosen weights.

## 3. A window for the normalizer

We have

$$
 \boxed{\frac{v^{-\tau}}{1-\theta+2\epsilon/v}
       \le Q\le\frac{2}{(1-\epsilon)(1-p)^{\tau-1}},
       \qquad P\le p+5\epsilon .} \tag{3}
$$

For the upper bound, the mean of $Y$ on unmarked mass is at least $(1-\epsilon)/(2(1-\theta))=1-p$. Use Jensen there and nonnegativity elsewhere.

For the lower bound put $B_j(x)=x^j(1+j(1-x))$ for $x\ge0$. We have $B_{j+1}(x)-B_j(x)=-(j+1)x^j(1-x)^2$. Thus $B_\tau(x)\le1$ and $B_\tau(x)\le 2x$ by comparison to $B_0,B_1$ respectively, using $B_j$ here only for these polynomials. At $x=Y/v$,

$$
 \frac1{Qv^\tau}=\mathbb E_U B_\tau(Y/v)
 \le\mathbb E_U[1-r+2rY/v] .
$$

The identity uses $\mathbb E_\mu Y=v$. Combining the two bounds gives $(1-\epsilon)(1-p)^\tau\le(1+8\epsilon(1-p))v^\tau$, using $v\ge1/2$ and (2). If $v\le1-p$, replace $v^{\tau-1}$ on the right by $(1-p)^{\tau-1}$ and divide. Then $P-p\le\epsilon(1-p)(1+8v)\le5\epsilon$. The other case is immediate. See [Window.lean](../formal/Frankl/Window.lean).

## 4. Entropy comparison

Let $X,X'$ be independent with law $\mu$, let $W=X\cup X'$ and let $C$ be a cross union from the [hidden-label experiment](../hidden/labels.md). Here is why the input law qualifies. First draw an ordered tuple of $\tau$ independent indices with probabilities $w_i$. If $q_I$ is the fraction of rows missing the entire tuple, bias the tuple probabilities by $Q q_I$, omitting terms with zero mass. Draw $X$ uniformly on those rows. Their family is union-closed, and the pooled law is $\mu$ since a fixed row avoids all the sampled points with probability $Y^\tau$. The record for resampling includes the union and possible marks from the entropy experiment. It contains neither tuple. Those experimental marks have no connection to $r$ in (2).

Write $H=H(X)$, $D=L-H$, $J_I=I(X;I)$, $D_W=L-H(W)$ and $D_C=L-\overline{H(C)}$ with public choices fixed before taking entropy and averaged afterwards. The two returned pairs have the original pair law marginally and share $W$. Average equally over the four choices of cross arms. We have

$$
 D=\ln Q+\mathbb E_\mu\ln F,\qquad
 J_I\le\ln Q-D .
$$

Indeed the conditional entropy is $L+Q\,\mathbb E[q_I\ln q_I]$ where the expectation uses the original tuple weights. Convexity gives $H(X\mid I)\ge L-\ln Q$. Zero terms are interpreted by continuity.

Use the constants

$$
 \begin{aligned}
 B&=.888628,\quad K=B+1/2,\quad a=.4042,\\
 G(P)&=K\max\{(P-\alpha)/\alpha,(P-\alpha)/(1-\alpha)\},\\
 z(P)&=.123628\cdot1.1316\max\{P/a,(1-P)/(1-a)\},\\
 w(P)&=(a-P)_+/(2(1-a)),\quad
 \beta(P)=1+B+w(P)-G(P)-z(P).
 \end{aligned}
$$

The letter $w$ without a subscript denotes a cost. On $[0,1/2]$, $\beta$ is positive and decreasing since both slopes of $G$ dominate any possible decrease of $z$, and $w$ is nonincreasing. By [(H3)](../hidden/labels.md#4-switches),

$$
 \begin{aligned}
 B D_W+D_C
 &\le G(P)(L-D)+(1+B+w(P))D+z(P)J_I\\
 &\le G(P)(L-\ln Q)+(1+B+w(P))\ln Q+\beta(P)\mathbb E_\mu\ln F . \tag{4}
 \end{aligned}
$$

The [audit](../audit/entropy-zh.md) details the underlying estimates of Dumitru v2 and Shao–Zhou v1. Their extension to a label hidden from the resampling record is a separate written argument. The numerical verification of this note assumes (4).

## 5. Second moments

On positive-weight columns put $d_{ij}=\Pr_\mu(i\in X,j\notin X)$. These are half-disagreement distances. They are symmetric, in $[0,P]$ and satisfy the triangle inequality. The sum on any triangle is at most one because each row contributes at most two disagreements. Let $\mathbb E_d$ denote averaging over two independent column indices with probabilities $w$. With $V=\mathbb E_\mu S^2$ we have

$$
 \mathbb E_d d=P-V\le Pv,\qquad
 \mathbb E S(W)=P(2-P),\qquad
 \mathbb E S(W)^2=P^2+2vV+\mathbb E_d d^2. \tag{5}
$$

Use [the expansion for two rows](../dozen/README.md#3-union-entropy-and-moments). We use $\mathbb E S(W)^2\le U(P)+c(P)V$ with the following choices.

| Range | $U(P)$ | $c(P)$ |
|---|---:|---:|
| Always | $2P^2$ | $2-3P$ |
| $.34\le P\le .4$ | $.45P^2+.525P$ | $.95+.10P$ |
| $.4\le P<1/2$ | $P(1+P)/2$ | $1$ |

These follow from

$$
 \mathbb E_d [d(d-b)]\le P(P-b)/2 \tag{6}
$$

with $b=P$, $1.05(1-2P)$ and $1-2P$, respectively. The first is immediate, and the last is the [three-column inequality](../hidden/README.md#3-a-second-moment-controlled-by-three-columns). Here is a proof of the middle one.

Use $\phi(d)=d(d-b)$, $b=1.05(1-2P)$, $t=b+(P-b)/(2v)$, so $0<b<t<P$. If the diameter is at most $t$, then $\mathbb E_d\phi(d)\le(t-b)Pv=\phi(P)/2$. Otherwise choose a diameter pair at distance $D\in[t,P]$. For the distances $h,l$ to any third index, $0\le h+l-D\le1-2D$. Hence

$$
 \phi(h)+\phi(l)\le\phi(D)+\phi(h+l-D)
 \le\phi(D)+\max(0,\phi(1-2D))\le\phi(P).
$$

The first difference is $2(D-h)(D-l)$. The second step uses convexity. For the last step, $\phi(D)\le\phi(P)$, and the convex function $\phi(D)+\phi(1-2D)$ has both endpoint values at most $\phi(P)$. At $P$ use $1-2P\le b$. At $t$ one has

$$
 1600v^2\{\phi(P)-\phi(t)-\phi(1-2t)\}
 =(1-2P)(18688P^3-11316P^2+680P+353)\ge0 .
$$

With $x=P-.37$ the cubic equals $18688x^3+9427.68x^2-18.6784x+2.042864$. Use $x\ge-.03$ to replace the first term by $-600x^2$. The resulting quadratic is positive.

For completeness allow weights of total $a_0$, taking the unnormalized pair sum of $\phi$. Reduce both diameter endpoint weights by their minimum $s$, leaving total $a_1=a_0-2s$. By symmetry the decrease in the sum is $s$ times the sum over third indices of the two endpoint values of $\phi$ multiplied by the old plus new weight of that index. It is at most $s(a_0+a_1)\phi(P)=(a_0^2-a_1^2)\phi(P)/2$. Induction on the support gives the desired result, using the small diameter case after normalization and the trivial zero case. See [Wide.lean](../formal/Frankl/Wide.lean) and [Moments.lean](../formal/Frankl/Moments.lean).

## 6. Penalizing unusually large unions

Let $f$ be a concave increasing function of $S$ and $h$ an increasing penalty. In a pair of returns $(X,Y),(X',Y')$ with common union $W$, the two cross unions involving $X$ have join $W$ and intersection containing $X$. The set function $f(S)$ is submodular by decreasing increments. Thus the sum of their scores is at least $f(S(W))+f(S(X))$. Repeat with $Y$ and average. Moreover $C\subseteq W$ in every realization. In particular,

$$
 \mathbb E[f(S(C))-h(S(C))]
 \ge \tfrac12\{\mathbb E f(S(W))+\mathbb E_\mu f(S)\}
             -\mathbb E h(S(W)). \tag{7}
$$

The ordinary test simply uses $f(S(W))-h(S(W))$. In bounding the penalty exploit $S(W)\le S(X)+S(Y)$ and the independence of the two inputs. This gives better control on rows with very small missing weight than applying the moment estimate alone.

* For $10.39\le L\le100000$ use the [finite certificate](calculation.md). It takes $\tau=4$ or $3$ and applies two quadratic tests with piecewise linear and quadratic penalties. A pointwise bound for the simultaneous exponential scores contradicts (4).
* For $L\ge100000$ use [the analytic tail](tail.md). A single omitted point suffices. We discount scores near the top, estimate their normalization after removing marks and use the variance term in a cubic majorant to cover the loss.

These cover every remaining size and contradict (2), proving (1) subject to the indicated inputs. The [verification guide](verification.md) separates the written entropy argument, the finite certificate and the partial Lean formalization.
