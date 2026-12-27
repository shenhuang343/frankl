# A label hidden from the resampling record

[Main proof](README.md) · [中文](labels-zh.md) · [Entropy audit](../audit/entropy-zh.md) · [Algebra in Lean](../formal/Frankl/Hidden.lean)

We use the proof of Propositions 2.2 and 2.3 in [Dumitru v2](https://hexagonmath.org/pdf/2612.04815v2), including its inputs from [Shao–Zhou v1](https://aixiv.online/pdf/2612.04396v1). We give the changes here. The numbered references (E1)–(E16) refer to our [audit](../audit/entropy-zh.md). The previous [finite-label comparison](../collision/labels.md) makes the label public. Here we need a different experiment. Applying a bound to a nonuniform input without checking uniformity in the pairing argument would be insufficient.

## 1. Statement and experiment

Let $E$ be a visible signal and $I$ a further finite label. Given both, the input $X$ is uniform on a nonempty finite union-closed family. All coordinates belong to one finite ground set. The family can vary arbitrarily with $(E,I)$. Use an independent copy $(E',I',Y)$. Set

$$
 a=.4042,\quad B=.888628,\quad \gamma=.123628,\quad
 c_0=.1316,\quad \rho=.000344,\quad Z_0=\gamma(1+c_0).
$$

Suppose $\max_i\Pr(X_i=1)\le a$. Let $H=H(X\mid E)$, $J=I(X;I\mid E)$, and $H_Z=H(X\cup Y\mid E,E')$.

Record $E,E'$, the union and possibly marks. Given the record, independently sample two pairs of rows from the conditional law of the input pair. Take one arm from each return and form the cross union. Write $\mathcal C$ for its entropy conditional on the two visible signals, averaged over the four arm choices and the public choices. Compute each entropy with public choices fixed and with the union and marks integrated out. We use the same mixture of unmarked and marked experiments as (E4). **The record contains neither hidden label.** In particular the two returns need not agree on a hidden label. We claim that for suitable marks and public choices

$$
 \rho H\le \mathcal C-H+B(H_Z-H)+ Z_0 J. \tag{H1}
$$

The hypotheses on $X$ are conditional on both signals. The entropy $H$ and the record use only $E$.

## 2. The two uses of the shift

Choose the partition $R,M,I_{\rm tail}$ and the reading order with the visible signals only, as in §2 of the audit. Write $V=R\cup M$. Use $Z,L_t$ for the projections of the original union on the core and tail, and $T=H(X_{I_{\rm tail}}\mid E,X_V)$. For the shift, take the actual input together with its hidden label and shift separately within each $(E,I)$ class. Let $U,W$ be the vectors of missing tail bits after shifting. They are random given the visible signals and the rows. Define

$$
 D=H(U\mid E),\qquad M_0=H(U\mid E,I),\qquad
 \Delta=H(U,W\mid E,E',Z)-H(L_t\mid E,E',Z).
$$

The tail uses $U,W$ as they stand. The core uses the enlarged side information $(I,U),(I',W)$. Thus

$$
 \begin{aligned}
 H'&=H(X_V\mid E,I,U)= H-J-M_0,\\
 H_Z&=H(Z\mid E,E',U,W)+2D-\Delta .
 \end{aligned} \tag{H2}
$$

For the first line the shift is a bijection within each fixed class. The second line follows by the chain rule and independence of the two inputs, including their labels. In particular it does not require a deterministic shift given $E,X$ alone.

### 2.1 Core

With the enlarged side information the projected families are uniform union-closed sections, including after prescribing the bits where $Y$ is absent. The first and second pairings in §2.2 of the audit therefore hold with $H'$ as in (H2). In the notation there use the enlarged side information in $x,y,\mathcal H,\mathcal D$ and retain $\mathcal L=(E',Y_{<i})$. Given $\mathcal L$, the pair $(I',W)$ is independent of all first-input data and the union prefix. Hence the independence, means, tower identities, concavity and change-of-order inequalities for the mask still hold. The ordinary forecast $Q=\mathbb E[y\mid\mathcal L]$ conditions only on visible data and the original prefix.

The clock calculation of §2.3 uses the same enlarged section when a set of preceding core bits is fixed. The first estimate on a suffix is conditional on the enlarged label. In its convexity step average out both $I$ and $U$ to recover the ordinary forecast. The partition, clocks and $e_i$ use the original visible forecasts. The ordinary entropy bands stay unchanged. The comparisons with a band for the extra prediction error are valid for every such error in the stated ranges.

Consequently (E9), **before its last equality**, gives the following upper bound on the averaged sum of $c_0 e_i-\mathcal K_i$,

$$
 Q_V=c_0(H-T)-(1+c_0)H'+H(Z\mid E,E',I,U,I',W).
$$

The continuous-variable checks of §3 use the enlarged information only in the mask and pairing bounds. The ten-atom comparison uses the ordinary forecasts from the two visible histories. The additional error band is chosen from the law in advance. Actual marks are generated from the ordinary row pair, histories and visible signals. Each return still has the original visible law and both have the same union. The two linear terms and the square of the conditional expectation in §3.3 therefore have exactly the same justifications. This proves $S_V\ge\rho(H-T)-\gamma Q_V$.

### 2.2 Tail

Use $D,\Delta$ from (H2). The switches, reports, and ordinary predictors depend on no hidden label. The telescoping argument of §4.1 is a chain rule for the joint variables, and it holds with these random shift bits.

Here are the required local facts. Given $E$, the original prefix and future shift bits, further split by $I$. In each resulting cell, the possibilities just before shifting the current bit are an unpaired row or the two rows differing in that bit, with equal masses in the latter case. This follows by the bijections at the future shifts. The currently shifted bit is missing precisely for the lower member of a pair. Consequently the mass left missing is at most both original bit masses, including after averaging over the further split. This proves $t_i\le\min(q_i,1-q_i)$ conditional on $E,U_{>i}$, and $\mathbb E t_i\le\mathbb E u(Q_i)$ by conditioning on the ordinary prefix.

In a cell of the report argument further split by both labels and both ordinary prefixes. The core union, earlier tail union bits and earlier reports are fixed by those prefixes and the report switches. The two independent inputs supply the same one-, two- or four-point rectangles with equal masses as in the original proof. A toggle inside such a rectangle stays in the cell, including the hidden-label split. The inequalities $c_{11}\le\min(v_1,v_2)$, $l\le\min(1-M,M-V)$ of (E13) and the two report comparisons in §4.3 follow by exactly the indicated flips. Their mass inequalities add over the split. In particular a forecast used to decide a report stays fixed when the current bit changes. It is computed from the ordinary prefix.

When averaging the cell masses back to $E,E',U_{>i},W_{>i}$, the two inputs are still independent. This gives the six products following (E13). In §4.3 the expectation involving one row's surviving shift bit and the other's ordinary predictor still factors for the same reason. The rest of §§4–6 uses these cell facts, the distribution of the ordinary forecasts, single-return marginals, and the ordinary unmarked posterior for the second report sample. No return is conditioned on the hidden labels. Thus

$$
 S_{I_{\rm tail}}\ge \rho T+\gamma\{\Delta-(1-c_0)D-c_0T\}.
$$

## 3. Cost of the missing information

Since $M_0\le D$ and conditioning reduces entropy, (H2) gives

$$
 Q_V\le H_Z-H+\Delta-(1-c_0)D-c_0T+(1+c_0)J .
$$

Adding the two lower bounds cancels the shift correction. The upper comparison (E1)–(E3) only uses independence, the posterior record and the chain rule. It gives $S_V+S_{I_{\rm tail}}\le\mathcal C-H+(B-\gamma)(H_Z-H)$. This proves (H1). The exact cancellation is [formalized](../formal/Frankl/Hidden.lean) under the displayed inequalities.

## 4. Switches

Now let $X$ alone be a mixture as above with hidden label $I$, supported in one union-closed family of log-size $L$. Write $H=H(X)$, $J=I(X;I)$, $P=\max_i\Pr(X_i=1)$. Let $U,V$ denote the ordinary and mean cross union entropies when both inputs are real. The choices can be those supplied by (H1) for the switched law. Set $K=B+1/2$, $\alpha=aK/(K-\rho)$ and

$$
 \Gamma(P)=\max\{(P-\alpha)/\alpha,(P-\alpha)/(1-\alpha)\},
 \qquad z(P)=Z_0\max\{P/a,(1-P)/(1-a)\},\qquad
 w(P)=\frac{(a-P)_+}{2(1-a)}.
$$

We obtain

$$
 B(H-U)+H-V\ \le\ K\Gamma(P)H+z(P)J+w(P)(L-H). \tag{H3}
$$

* For $P\ge a$, use an independent visible switch with active probability $t=a/P$, supplying the empty row when off. Conditional input entropy and hidden information become $tH,tJ$. The ordinary and cross entropies are $2t(1-t)H+t^2U$ and $\tfrac32t(1-t)H+t^2V$, by reconstruction with one real input. Divide (H1) by $t^2$ and rearrange. The coefficient of $H$ is $K(P-\alpha)/\alpha$ before using the maximum.
* For $P<a$, use a real input with probability $r=(1-a)/(1-P)$ and the top row otherwise, revealing the switch. The switched maximum is $a$. Entropies and information are now $rH,rJ$, with ordinary entropy $r^2U$ and cross entropy at most $r^2 V+\tfrac12r(1-r)L$. In the one-real case three arm choices give the top. The remaining union of the real arms can have entropy larger than $H$, so we use $L$. Dividing by $r^2$ yields the coefficient $K-(K+\rho)/r$ on $H$ and the extra cost $(1-r)(L-H)/(2r)$. The coefficient is at most $K(P-\alpha)/(1-\alpha)$ since $1-(1-a)K/(K+\rho)>\alpha$. The extra cost is exactly $w(P)(L-H)$.

In both cases the auxiliary label is constant when the input is off. Only the two-real outputs are used subsequently.
