# Two entropy comparisons with finite labels

[Main proof](README.md) · [中文](labels-zh.md) · [Earlier audit in Chinese](../audit/entropy-zh.md) · [Numerical inputs](../audit/entropy/README.md)

Here we derive (3) and (4) of the [main proof](README.md). Section 2.1 of [Dumitru v2](https://hexagonmath.org/pdf/2612.04815v2) states the input with a binary switch between a uniform row and the empty row. Our signal contains another finite label. This requires checking the **proofs** of Propositions 2.2 and 2.3. See also [Long's projection argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/frequency/core-margin/projections.md) for a related labelled comparison. We check the constants used here directly.

## 1. Change of input

Use two iid inputs. For each, draw a finite label $I$ and an independent switch $A$ which is on with probability $t$. If on, draw uniformly from a nonempty finite union-closed family $\mathcal G_I$. Otherwise take the empty row. The signal is $E=(A,I)$, with independent copy $E'$. The families may overlap. We require $tP\le a=.4042$ for the maximum frequency $P$ in the pooled active input. No cap within individual labels is required.

The entropy of one row given its signal is $H_0=tM$, with $M=\mathbb E\ln|\mathcal G_I|$. Write $H_Z$ for entropy of the union given both signals. As in [§1 of the audit](../audit/entropy-zh.md), record the signals and entire union, and optionally the coordinate marks. Given the record, draw two independent returns from the posterior law of the input pair. Take one row from each return and form their union. Let $\mathcal C$ be the average conditional entropy over the four choices. Condition on the two signals with the reading order and public choices fixed. The union and marks in the record are integrated out before taking these entropies.

Put $B=.765,\ \gamma=.123628,\ \rho=.000344,\ b_0=B+\gamma,\ K=b_0+1/2$. As in [Dumitru (2.4)](https://hexagonmath.org/pdf/2612.04815v2), the unmarked experiment has weight $\omega=1-\gamma/.13507492448$, with the experiment choice independent of inputs and signals. We need

$$
 \rho H_0\le \mathcal C-H_0+b_0(H_Z-H_0). \tag{L1}
$$

## 2. Checking each use of the signal

Section and equation numbers below refer to the [earlier audit](../audit/entropy-zh.md).

1. **Posterior law and upper bound (§1).** The posterior mass formula and log-sum inequality work within a fixed cell of $(E,E',Z_{\rm all})$. Each return has the original conditional input law as its marginal. Average over signals and union. The original inputs have $H(X,Y\mid E,E')=2H_0$. This gives (E2) and (E3), namely $\mathcal S\le\mathcal C-H_0+B(H_Z-H_0)$. At this point keep the actual output entropies.
2. **Partition and shifting (§§2–2.1).** Delete columns using the actual mixed conditional entropy $H(X_i\mid E,\text{other remaining bits})$, giving a common order. The mean absence forecast is $1-\Pr(i\in X)\ge.5958$, so the three entropy ranges still apply. At each signal the row is uniform on a union-closed family, including the singleton when off. Shifting separately within each signal remains bijective. Fixing the shifted tail gives a uniform union-closed core family to which pairing applies. The rows with their respective shift labels are independent, giving the entropy identities before (E7).
3. **Two pairings and clocks (§§2.2–2.3).** Given the signal and prefix of the second row, its shift label remains independent of all first-row information. The first row, after the bit constraints imposed by the union prefix, is still uniform on a union-closed family obtained by fixing bits. Likewise when the second row is fully specified. These are the conditional laws in the tower, concavity and order-change arguments. Clocks are generated independently after the deletions. The set $R$ does not depend on realized signals. Means and clock identities use the whole mixture.
4. **Continuous variables and marks (§3).** The core planes use the mean forecast bound, entropy and moment ranges, conditional independence given the individual prefixes, and support. A forecast at a fixed signal can have arbitrary bias. The bound $.5958$ is used after averaging. Each single return together with the signals has the original law, so the forecasts from the two rows of that return remain independent copies. The two returns have a common union, leaving the ten-atom support unchanged. The marks may depend on signals and prefixes, using the same reference law and templates.
5. **Tail and cancellation (§§4–6).** Reports use only the current forecasts and bits. In the unmarked experiment the two returns are independent given both signals and the whole union. The marked case uses single-return marginals and the common union. Reports are excluded from posterior sampling. After averaging the conditional inequalities over signals, moment constraints refer to the same overall absence probability, entropy band and moment. The tail and core shift corrections are from the same experiment and cancel in (E7). This yields $\mathcal S\ge\rho H_0-\gamma(H_Z-H_0)$.

Combining items 1 and 5 gives (L1). This written extension depends on the analytic steps and numerical tests listed in the audit, including inputs from [Shao–Zhou v1](https://aixiv.online/pdf/2612.04396v1). The earlier certificates verify interval inequalities. They do not establish the extension on their own.

## 3. Switching

Write $U,V$ for the ordinary and cross union entropies when both switches are on. Public choices are still made for the entire experiment. When one switch is on, the record specifies the entire input pair, and three cross unions give the active row while the fourth gives the empty row. Thus

$$
 H_Z=2t(1-t)M+t^2 U,\qquad
 \mathcal C=\tfrac32 t(1-t)M+t^2 V.
$$

Substitute in (L1) and divide by $t>0$ to obtain

$$
 \rho M\le K(1-t)M-t\{b_0(M-U)+(M-V)\}. \tag{L2}
$$

Suppose active outputs lie among at most $m$ rows and let $L=\ln m$. Then $U,V\le L$. For $P\le a$, taking $t=1$ gives $\rho M\le(1+b_0)(L-M)$, impossible along $L-M=o(L)$ with $L\to\infty$. For $P>a$, take $t=a/P$ and use $\alpha=aK/(K-\rho)$ to get (3). This also works with fewer than $m$ rows after projection.

## 4. Revealing a projection

On any column set $T$, replace the active label by $(I,X_T)$, retaining all row coordinates. At each new label the input is uniform on a union-closed family obtained by fixing bits. The pooled row law and $P$ are unchanged. The new entropy is $M'=M-H(X_T\mid I)$. Assume all $\mathcal G_i$ are subfamilies of $\mathcal F$.

Given two fine labels, the ordinary union must have projection $z=X_T\cup Y_T$. Let $m_z$ count the original rows with trace $z$. The ordinary conditional entropy is bounded by

$$
 \mathbb E\ln m_{W_T}=L-H(W_T)-D_{\rm KL}(\mathcal L(W_T)\Vert(m_z/m)_z)
 \le L-H(W_T).
$$

Cross unions using the same side of the two returns stay in that side's fine cell, so each of those two entropies averages at most $M'$. The two opposite-side unions still have projection $z$. Hence $U'\le L-H(W_T)$ and $V'\le(M'+L-H(W_T))/2$. Use these estimates in (3) with the finer labels to get

$$
 (P-\alpha)M'\ge\alpha(M'-L+H(W_T)).
$$

Use $0\le M'\le M$ and $H(X_T\mid I)\le H(X_T)$ for (4). The new experiment can choose a fresh reading order and marks. Only the ordinary input and union laws must agree.
