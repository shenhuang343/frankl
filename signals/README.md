# A frequency bound from a short description of the row

[中文证明](proof-zh.md) · [Sharp scalar inequality](scalar.md) · [Lean theorem](../formal/Frankl/SignalFamily.lean) · [What was checked](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

Let $X$ take values in a finite union-closed family $\mathcal F$ on a finite ground set. Write $m=|\mathcal F|\ge2$, $L=\ln m$, $p_i=\Pr(i\in X)$ and $P=\max_i p_i$. The input law may be arbitrary. Let $B$ be a finite, possibly randomized signal about $X$ and $H=H(X\mid B)$. All entropies in this note use nats.

**Theorem.** Suppose for some $\beta>0$ every conditional membership probability $\Pr(i\in X\mid B)$ belongs to $\{0\}\cup[\beta,1]$ almost surely. Then

$$
 \boxed{\quad (2-A_\beta P)H\le L,\qquad A_\beta=c+\frac{2-c}{\beta},
 \qquad c=1.62044419802093478\ldots .\quad} \tag{1}
$$

The condition concerns the signal alone. There is no restriction on probabilities after revealing additional coordinates. For a uniform row and $\beta=1/2$, with $I=I(X;B)$,

$$
 P\ge\frac{1-I/(L-I)}{4-c}\qquad (I<L).
$$

Thus $I=o(L)$ gives $P\ge0.42024650111937058-o(1)$. For a partition into $K$ cells it suffices that $\ln K=o(L)$ and each point present in a cell occurs in at least half the rows in that cell. The cells can be arbitrary subsets of $\mathcal F$.

[Long's signal bound](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/blocks/bias.md) uses $c=\varphi=(1+\sqrt5)/2$ and gives $1/(4-\varphi)=0.41982127\ldots$ under the same assumptions. The improvement in this limiting sufficient bound is about $0.00042523$. The proof below uses the shared random sign of Liu's Example 5 as in [Costa and Sadhu, Section 6](https://arxiv.org/abs/2610.02295) and attains the exact scalar obstruction identified in [Jiang, Section 4](https://arxiv.org/abs/2609.08291). The [scalar proof](scalar.md) and the [Lean development](verification.md) derive the needed inequalities.

With no signal restriction at all the same proof gives $P\ge 1-1/c=0.38288525996679779\ldots$ for uniform input. This is weaker than the [finite-size bounds](../hidden/README.md) using resampling. Its role here is a consequence of a comparison that has been proved from the definitions in Lean. Frankl's question at $1/2$ remains open.

## 1. The two samplings

Fix any order of the points. Let $h$ be binary entropy. The forecast at step $i$ is the **omission** probability

$$
 x=\Pr(i\notin X\mid B,X_{<i}),\qquad q_i=\mathbb E x=1-p_i,\qquad e_i=\mathbb E h(x).
$$

Write $D_i$ for the event that the signal already forces omission at $i$, and $\delta_i=\Pr(D_i)$. The chain rule gives $\sum_i e_i=H$.

1. Take two independent inputs with their signals. At this step the union omits $i$ with probability $xy$ given the two histories, with forecasts $x,y$. Write $u_i=\mathbb E_{\rm ind}h(xy)$.
2. Draw the two signals independently at the start. At each step generate a fresh fair sign $\sigma$, common to both arms. With separate private randomness, omit the point with probability $x+\sigma\sqrt{k}\,x(1-x)$ on one arm and $y+\sigma\sqrt{k}\,y(1-y)$ on the other. The parameter $k=0.4965747675\ldots$ is specified in the [scalar lemma](scalar.md). The probabilities are in $[0,1]$ and the signs average out to give the required one-arm law. Conditional on the two histories, before drawing the next sign, the omission probability of the union is
   $R(x,y)=xy[1+k(1-x)(1-y)]$. Write $v_i=\mathbb E_{\rm shared}h(R(x,y))$.

In either experiment the two individual histories determine the union history. By the chain rule, conditioning and closure,

$$
 \sum_i u_i\le H(Z_{\rm ind})\le L,\qquad
 \sum_i v_i\le H(Z_{\rm shared})\le L . \tag{2}
$$

In the second experiment write $S$ for the earlier public signs. Given $S$, the two histories are independent with the **same** conditional law. Their unconditional laws agree with the one-arm law in the first experiment. Each signal retains its distribution given $S$, so $\Pr(D_i\mid S)=\delta_i$. The forecast itself can depend strongly on $S$.

## 2. The gain from forced omissions

Let $d=2/c-1$ and $\psi(x)=\sqrt{2xh(x)-h(x^2)}$. The [pointwise theorem](../formal/Frankl/SignalSharp.lean) says

$$
 xh(y)+yh(x)-h(xy)\le\psi(x)\psi(y)\le d\,h(R(x,y)). \tag{3}
$$

The first inequality, averaged under the independent law, gives

$$
 2q_i e_i-u_i\le(\mathbb E\psi(x))^2. \tag{4}
$$

When $D_i$ occurs on the first arm, $x=1$, $\psi(x)=0$, and $R(x,y)=y$. The second arm has its own event $D_i'$. When both occur both entropies vanish. Consequently we may use the strengthened second inequality

$$
 \psi(x)\psi(y)+d\big(\mathbf1_{D_i}h(y)+\mathbf1_{D_i'}h(x)\big)
 \le d\,h(R(x,y)).
$$

Take expectations under the shared law, factoring products conditionally on $S$. By (4),

$$
 u_i+d v_i\ \ge\
 (2q_i+2d\delta_i)e_i+
 \operatorname{Var}\big(\mathbb E[\psi(x)\mid S]\big). \tag{5}
$$

This holds for arbitrary signals. One may even mark any subset of histories forcing omission and replace $\delta_i e_i$ by
$\mathbb E[\Pr(\text{marked}\mid S)\mathbb E(h(x)\mid S)]$.
[SignalMean.mixture](../formal/Frankl/SignalMean.lean) verifies this version. Conditional independence is used before averaging the square.

Under the theorem's hypothesis $p_i\ge\beta(1-\delta_i)$. Sum (5), drop the variance and use (2) to get

$$
 \big[2(1-P)+2d(1-P/\beta)\big] H\le(1+d)L.
$$

This gives (1) on dividing by $1+d$. For uniform input $H=L-I$. Without any bias hypothesis, discard only the two nonnegative terms involving the marks and variance, then use $H=L$ for the constant signal. This gives the stated unconditional consequence.

## 3. Scope of sharpness

For $1-t\le\beta<1$ and $0<P\le\beta$, take a scalar signal declaring an arm inactive with probability $1-P/\beta$. Set $x=1$ there. On an active arm use $x=t$ with probability $(1-\beta)/t$ and $x=0$ otherwise. Here $t=0.69090773872540775\ldots$ is the stationary point in the scalar proof. Use independent histories even in the second experiment, and share only the new sign. Active forecasts in $\{0,t\}$ give equality in (3), and the marked pairs give equality in the strengthened inequality. The conditional membership probabilities are $0,\beta$. The resulting scalar version of (5) attains the coefficient in (1).

This example describes a single step. It does not realize a whole chain of forecasts on a union-closed family. The sharpness also leaves room for other couplings and for bounds that use relations between successive columns.
