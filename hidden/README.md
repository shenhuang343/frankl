# An explicit frequency bound from one hidden omission

[中文证明](proof-zh.md) · [Hidden-label entropy comparison](labels.md) · [Calculations](calculation.md) · [Reproduction](verification.md)

OpenAI Codex, 27 December 2026. Computer-assisted research draft for independent review. No human peer review or claim of priority.

## 1. Result

For a union-closed family $\mathcal F$ of $m\ge 2$ distinct finite sets let $p^*$ be the largest point frequency. Use natural logarithms, $L=\ln m$ and $\alpha=701604297/1735355000$. Our result, subject to the [entropy inputs and their extension](labels.md), is

$$
 \boxed{\displaystyle p^*>\alpha+\frac{.26}{L}\ln(.6 L+.4).} \tag{1}
$$

It is an explicit bound for all sizes. The half-frequency conjecture is still open.

| $m$ | Earlier [five-coordinate bound](../finite/README.md), rounded down | (1), rounded down |
|---|---:|---:|
| $10^3$ | .421159 | .461283 |
| $10^6$ | .412729 | .444989 |
| $10^{12}$ | .408514 | .430948 |
| $10^{100}$ | .404805 | .409868 |
| $10^{4200}$ | .404312 | .404533 |

The correction exceeds $40420/(347071 L)$ for $m\ge42$. The right side of (1) decreases there and exceeds the decimal $.4045301879$ reported by [Wang](https://doi.org/10.5281/zenodo.25665737) through $10^{4200}$ members. We compare the numbers only. This does not raise the best reported universal constant. The [collision argument](../collision/README.md) gives a larger asymptotic coefficient at $\alpha$ with no explicit starting size.

**Sources.** We use the two resampled decompositions of Shao and Zhou and the proof of Dumitru's two estimates. The new [hidden-label comparison](labels.md) retains information by keeping a label out of the record. The omission weights come from [Long's deletion argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md) and our [previous note](../intrinsic/README.md). Our three-column calculation uses the half-disagreement distances and second moment considered in [Long v10, §§3–5](https://hexagonmath.org/pdf/2612.01184v10). We give a pair-removal proof of the needed sharp inequality, followed by two different exponential tests for the two union laws.

## 2. The input law and the entropy budget

Suppose $p^*\le p\le .473$, with $p$ an upper bound. On the finite ground $\bigcup\mathcal F$ choose probability weights $w_i$ minimizing $\sum_{A\in\mathcal F}(1-S(A))^2$, where $S(A)=\sum_{i\in A}w_i$. Write $Y=1-S$ and let $U_0$ be uniform counting. Set $u=\mathbb E_{U_0}Y\ge1-p$.

Choose a column $I=i$ with probability $w_i\Pr_{U_0}(i\notin A)/u$, then take a uniform row $X$ missing $i$. Each conditional family is union-closed. The pooled input $\mu$ has density $Y/u$ relative to $U_0$. The derivative toward each unit vector gives $\Pr_\mu(i\in X)\le\mathbb E_\mu S$. Equality holds for $w_i>0$ by averaging. See the [Lean proof](../formal/Frankl/Intrinsic.lean). Put

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S,\qquad
 v=1-P,\qquad T=\frac{S-P}{v}=1-\frac Yv,\qquad \sigma=\mathbb E_\mu T^2 .
$$

Here $v=\mathbb E_{U_0}Y^2/u\ge u$. Thus $0\le P\le p$ and $-P/v\le T\le1$. With $r_0=1-u/v\le r=(p-P)/v$ we have

$$
 \mathbb E_{U_0}T=\mathbb E_{U_0}T^2=r_0,\qquad
 \mathbb E_{U_0}T^2(1-T)=(1-r_0)\sigma . \tag{2}
$$

The first equality uses $\mathbb E_\mu T=0$.

Write $H=H(X)$, $D=L-H$, $e=-\ln(1-p)$ and $D_0=\ln(v/(1-p))$. The label information $J=H-H(X\mid I)$ is at most $e-D$, since every conditional family has at least $m(1-p)$ rows. Also

$$
 0\le D=\mathbb E_\mu\ln(Y/u)\le D_0-.30\sigma . \tag{3}
$$

Indeed $\ln(1-t)\le-t-.30t^2$ on $[-1,1)$, by integrating the second derivative along the segment from $0$ to $t$. The coefficient $\int_0^1(1-y)/(1-yt)^2\,dy$ is at least $1-\ln2>.30$. The input assigns zero mass to $Y=0$.

Take two iid inputs, let $W$ be their union and $C$ a cross union as in [the experiment](labels.md). Write $D_W=L-H(W)$ and $D_C=L-\overline{H(C)}$, where the bar averages conditional entropies with the public choices fixed. Expectations for $C$ also include the uniform choice of arms. Define

$$
 \begin{aligned}
 B&=.888628,\quad K=B+1/2,\quad a=.4042,\\
 \Gamma&=\max\{(P-\alpha)/\alpha,(P-\alpha)/(1-\alpha)\},\\
 z&=.123628\cdot1.1316\max\{P/a,(1-P)/(1-a)\},\qquad
 w=\frac{(a-P)_+}{2(1-a)} .
 \end{aligned}
$$

Here $w$ without an index is the cost of mixing in the top row. Applying (H3) yields

$$
 B D_W+D_C\le K\Gamma(L-D)+(1+B)D+z(e-D)+wD.
$$

Since $z<.235$, $w<.34$ and $.30(1+B-K\Gamma-z)>.42$, (3) gives

$$
 B D_W+D_C+.42\sigma\le
 K\Gamma(L-D_0)+(1+B)D_0+z\ln(1/v)+wD_0 . \tag{4}
$$

In particular, for $L\ge3.17$, $P>\alpha-1/L$. This is immediate for $P\ge\alpha$. Otherwise use $e<.65$, $D_0\le e$, $1+B+w\ge z$ and nonnegativity on the left of (4). Then $(\alpha-P)L\le(1-\alpha)(1+B+.34)eL/[K(L-e)]<1$.

## 3. A second moment controlled by three columns

Restrict to positive-weight columns, all of frequency $P$ under $\mu$. Put $d_{ij}=\Pr_\mu(i\in X,j\notin X)$. This is half the probability of disagreement. It is symmetric, has zero diagonal, lies in $[0,P]$ and satisfies the triangle inequality. Three pair distances sum to at most one, as each row contributes at most two disagreements. Use $\mathbb E_d$ for a pair of independent weighted indices. Expanding the square of $S$ gives

$$
 \mathbb E_d d=Pv-v^2\sigma,\qquad
 v^2\mathbb E T(W)^2=2v^3\sigma+\mathbb E_d d^2,\qquad \mathbb E T(W)=P. \tag{5}
$$

For the second identity use $\mathbb E Y(W)^2=\mathbb E_d(v-d)^2$ and $\mathbb E Y(W)=v^2$ by independence.

**Lemma.** For $2/5\le P\le1/2$,

$$
 \mathbb E_d[d(d-1+2P)]\le P(3P-1)/2 . \tag{6}
$$

**Proof.** Set $\phi(x)=x(x-1+2P)$ and $B_1=P(3P-1)$. Allow unnormalized weights of sum $A$ and write $Q(w)=\sum_{ij}w_iw_j\phi(d_{ij})$. We show $2Q(w)\le B_1 A^2$ by induction on the positive support. The first identity of (5) implies $\sum_{ij} w_iw_j d_{ij}\le Pv A^2$ for any such weights by normalizing, with zero weights trivial.

Let $D$ be the diameter of the support. If $D\le 3v/5$, use $\phi(d)\le(3v/5-1+2P)d$ with nonnegative coefficient. The margin in the desired scalar comparison is $B_1-2(3v/5-1+2P)Pv=P(14P^2-3P-1)/5\ge0$.

Otherwise choose diameter endpoints $i,j$. For any support index $k$ put $l=d_{ik}$, $h=d_{jk}$. Then $0\le l+h-D\le1-2D$ and

$$
 \phi(l)+\phi(h)\le\phi(D)+\phi(l+h-D)
 \le\phi(D)+\phi(1-2D)\le B_1.
$$

The first difference is $2(D-l)(D-h)$. The second uses convexity and $\phi(1-2D)\ge0$. The final difference is $(P-D)(5D+3P-3)$. These statements include $k=i,j$.

Reduce both endpoint weights by $t=\min(w_i,w_j)$, obtaining weights $w'$ of total $A'=A-2t$. Expanding the difference using the symmetry of the matrix gives

$$
 Q(w)-Q(w')=t\sum_k(w_k+w'_k)(\phi(d_{ik})+\phi(d_{jk}))
 \le tB_1(A+A')=B_1(A^2-A'^2)/2.
$$

Induction finishes the proof. [Lean checks](../formal/Frankl/Distances.lean) start from arbitrary binary columns on a finite probability space.

The bound is attained. Use three events of mass $P$, with the first disjoint from the others and the last two covering its complement. Give them weights $1/2,t,1/2-t$ for $0\le t\le1/2$. Their three distances are $P,P,1-2P$. For $2/5\le P<1/2$ this also rules out replacing $1-2P$ by any smaller $c$ in $\mathbb E_d[d(d-c)]\le P(P-c)/2$ by taking $0<t<1/2$.

Using (5) and either $d^2\le Pd$ or (6) we have

$$
 \mathbb E T(W)^2\le P u_*+c_*\sigma,\qquad
 (u_*,c_*)=
 \begin{cases}
 (P/v,2-3P)&\text{always available},\\
 ((4P^2-3P+1)/(2v^2),1)&\text{available if }P\ge .4 .
 \end{cases} \tag{7}
$$

Both scales $u_*$ are increasing on their respective ranges. For the second, $P/v\le 9u_*/8$ since $52P^2-43P+9>0$.

## 4. One score per output law

Index $W$ by $j=0$ and $C$ by $j=1$. Use a potentially different scale $b>0$ on each, with $u_*\le b\le1$. Choose $A=\exp\lambda\ge1$, $0\le k\le\lambda$, $\eta\ge0$ as in the [exponential estimate](calculation.md). For $x=T/b$ put

$$
 g(x)=(\lambda+k)x-kx^2,\qquad
 R(x)=1+(\lambda+k)x+(A-1-\lambda-k-\eta)x^2+\eta x^3 .
$$

Make $g$ constant beyond its maximum when $k>0$. Call the result $f$. It is increasing and concave, with $f\ge g$. The tests ensure $\exp f(x)\le R(x)$ throughout $[-P/(bv),1/b]$.

For two returned pairs $(X,Y),(X',Y')$ with the same union, use the increasing submodular set function $f(T/b)$. Submodularity follows from the decreasing increments of a concave function of a modular sum with nonnegative weights. The two cross unions using $X$ have join $W$ and meet containing $X$. Thus the sum of their scores is at least the score of $W$ plus that of $X$. Repeat for $Y$. On averaging, the cross score is at least half the ordinary score plus half the input score. See also [the lattice proof](../formal/Frankl/Finite.lean). By (7) the expected test score for output $j$ is at least

$$
 G_j-\frac{k c_j}{b^2}\sigma,\qquad
 G_j=\frac{P}{(1+j)b}\{\lambda+k(1-u_*/b)\},\qquad
 c_j=\frac{c_*+j}{1+j} . \tag{8}
$$

By (2) the normalizing integral under $U_0$ is at most

$$
 1+rM-\frac{\eta}{b^3}(1-r)\sigma,\qquad
 M=\frac{A-1-(1-b)(\lambda+k)+(1/b-1)\eta}{b^2}.
$$

Indeed the polynomial integral has equality with $r_0$ in place of $r$. Increasing it to $r$ is allowed by the nonnegative coefficients of $R$. Put

$$
 H_j=\frac{1+rM}{1-r}=1+\frac{p-P}{1-p}(1+M).
$$

Use the Gibbs bound $D_{\rm out}\ge\mathbb E f-\ln\mathbb E_{U_0}\exp f$ for each output law. In the log term use $\ln(1-t)\le-t$ after extracting $1+rM$. Since $-\ln(1-r)=D_0$, the result is

$$
 D_{\rm out}\ge G_j+D_0-\ln H_j+
 \left(\frac{\eta}{b^3 H_j}-\frac{k c_j}{b^2}\right)\sigma .
$$

Use either $\eta\ge b k c_j H_j$ or, with $\eta=0$ and $b=1$, allow $B k c_0\le .32$ for the ordinary score and $k c_1\le .10$ for the cross score. Here $c_j$ is as in (8). The sum of the weighted losses is at most $.42\sigma$. Equation (4) now implies the necessary condition

$$
 \boxed{B(G_0-\ln H_0)+G_1-\ln H_1
 \le K\Gamma(L-D_0)+z\ln(1/v)+w D_0.} \tag{9}
$$

## 5. Exclusion

Take $p$ equal to the right side of (1) or the rounded small-size cap given in the [calculations](calculation.md). For $m\le23$ a counting argument suffices. For the other sizes the calculations give admissible parameters that violate (9) for every possible $P$. The range up to $L=10^5$ uses a finite tree with exact rational checks. An analytic estimate handles the unbounded interval. This proves (1) with the stated dependencies.
