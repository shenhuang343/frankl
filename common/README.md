# A shared threshold for each column

[中文](proof-zh.md) · [Counting columns](columns.md) · [Lean and numerical checks](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

This argument has two uses. It limits how accurately one can model a potential counterexample with a small number of components. It also gives a [lower bound on the number of columns below the maximal ones](columns.md). The latter applies without any model assumption.

## 1. Result for a model with dependent coordinates

Write $h$ for binary entropy and use bits for entropy and relative entropy. Let $p$ be a law on a nonempty union-closed family of $m$ distinct sets. Write $X\sim p$ and $L=\log_2 m$. One example is the projection of a uniform row of a larger family onto some coordinates. For that example one may take $m$ to be the number of distinct projected rows or any larger upper bound.

A model $Q$ is a mixture of $k$ laws on binary vectors, in a **common coordinate order**. For each component and coordinate impose the following test.

* If the point is absent throughout the component, there is no condition.
* Otherwise its conditional probability of presence must be at least $1/2$ at **every** prefix of positive component probability, just before that coordinate is read.

For example, the uniform law on an upward-closed subfamily of a subcube with the other coordinates fixed to zero passes. The map adding the point injects rows missing it into rows containing it at the same prefix. The test also allows dependent laws of unbounded dimension. On two bits give $00,10,11$ probabilities $1/4,1/4,1/2$. Reading the second bit first works. Its frequency is $1/2$, and the first bit then has frequency $1/2$ or one. In the opposite order the second bit is forced absent after a zero. A test of the unconditional frequency at a component can miss failures at later prefixes.

Suppose every point has probability at most $1/2-\eta$ under $p$, with $0<\eta\le1/8$. Then

$$
 \boxed{L-H(X)+\log_2 k+D_{\mathrm{KL}}(p\Vert Q)
 \ \ge\ \left(\frac{1}{h(1/2-\eta)}-1\right)L
 \ \ge\ \frac{2\eta^2}{\ln 2}L.} \tag{1}
$$

The model can put positive mass outside the family. In the uniform case $H(X)=L$ the first two terms cancel. If the fit is exact, a stronger bound holds for every $0<\eta\le1/2$,

$$
 (1+2\eta)(H(X)-\log_2 k)\le L .
 \tag{2}
$$

An exact representation of a uniform counterexample therefore needs $k\ge m^{2\eta/(1+2\eta)}$. The restriction $\eta\le1/8$ in (1) is automatic for a uniform family with $m>1$, by [the formal frequency theorem](../formal/Frankl/SignalFamily.lean). These are necessary conditions on any representation. The argument does not construct a small representation for a general family.

The [earlier signal theorem](../signals/README.md) only tests the frequency within a label, allowing arbitrary later prefixes. The [four-coordinate product result](../coupling/transfer.md) allows arbitrary component supports with its own restrictions on the partitions. Those results cover cases that fail the test here.

## 2. The union experiment

Attach an arbitrary finite random label $B$ to $X$. Sample two labels independently. For each input, the forecast $x$ is the conditional probability of **omission** given its own label and preceding bits. At each step take a fresh uniform number in $[0,1]$ shared by the inputs. Omit the bit on each side if this number is at most its forecast. Thus each side has the correct marginal law. Given the labels and the two pasts, the union omits the point with probability $\min(x,x')$.

For a column let $a$ be the indicator that the label forces omission throughout. We may also leave some such labels unmarked. Write

$$
 \delta=\mathbb E a,\qquad e=\mathbb E h(x),\qquad
 \chi(x)=
 \begin{cases}h(x)&x\le1/2,\\ \sqrt{h(x)}&x>1/2,\end{cases}
 \qquad s=\mathbb E\chi(x).
$$

Then $s\ge e$. For any two forecast-mark pairs,

$$
 h(\min(x,x'))\ \ge\ \chi(x)\chi(x')+a h(x')+a'h(x).
 \tag{3}
$$

A marked forecast equals one and gives equality. Otherwise take $x\le x'$. For $x\le1/2$ use $\chi(x')\le1$. For $x>1/2$ use $h(x')\le h(x)$.

Conditional on all the previous shared numbers, each arm is a function of its own label. The arms are then iid, and $\mathbb E[a\mid\text{previous numbers}]=\delta$. Averaging (3) and using Jensen on the square gives an expected increment at least $2\delta e+s^2$. This use of the label throughout the column is essential. A mark based on a particular prefix need not keep its mass given the previous numbers.

Let $Z$ be the union, and let $B'$ be the second label. The prefix of $Z$ is a function of the two pasts. By conditioning in the entropy chain,

$$
 \sum_i (2\delta_i e_i+s_i^2)\le H(Z\mid B,B')\le L,
 \qquad \sum_i e_i=H(X\mid B)=:H .
 \tag{4}
$$

Closure provides the last upper bound. If the possible outputs are restricted for each pair of labels, one can replace $L$ on the right by the average log size of these sets of outputs. The Lean proof uses this version. All thresholds can be realized on finite spaces by cutting the unit interval at all forecasts at the current step.

## 3. Paying for forecasts below half presence

Let $U_i=\mathbb E u(x,a)$ and $U=\sum_i U_i$ with

$$
 u(x,a)=(1-a)(1-h(\max(1/2,x))) .
$$

This is the loss in bits for using the best omission probability at most $1/2$ at an unmarked forecast instead of the true probability. In particular $0\le U_i\le1-e_i$. For $1/2<y\le5/8$ set

$$
 h_0=h(y),\quad \ell=\ln\frac{y}{1-y},\quad
 \lambda=\frac{2\ln 2}{\ell},\quad
 C=\lambda h_0^2,\quad \rho=\frac{1-h_0}{h_0}.
$$

We use the following tangent, including deterministic forecasts,

$$
 2(x-a)-\frac{2\chi(x)}{\sqrt{h_0}}+\frac{h(x)}{h_0}
 \le 2y-1+\lambda\big[u(x,a)-(1-h_0)\big].
 \tag{5}
$$

For $a=0$ and $x\ge1/2$ the left side is $2x-1+(1-\sqrt{h(x)/h_0})^2$. Monotonicity and the secant of the concave function $\sqrt{h}$ to the endpoint $1$ give

$$
 |1-\sqrt{h(x)/h_0}|\le |x-y|/(1-y).
$$

Indeed $\sqrt{h(x)}/(1-x)$ is increasing on $[1/2,1)$, and $x=1$ follows directly. The second derivative of $h$ is at most $-4/\ln 2$ in the interior. Hence

$$
 (h_0-h(x))\ln 2-\ell(x-y)\ge 2(x-y)^2 .
$$

Now $\ell\le\ln(5/3)<0.516\le4(1-y)^2$, proving (5) on this half. For $x\le1/2$ and $a=0$ the left side is $2x-h(x)+h(x)(1-1/\sqrt{h_0})^2$, at most its value at $1/2$ by $h(x)\ge2x$. The right side is unchanged from $1/2$. A mark gives left side zero, also at most the value at $1/2$ with no mark.

Let $q$ be a lower bound for all marginal omission probabilities. Average (5) at a single coordinate and multiply by $e=e_i$. Complete the square using $2es/\sqrt{h_0}-e^2/h_0\le s^2$. To rescale the loss, observe

$$
 e\big[U_i-(1-h_0)\big]\le h_0^2(U_i-\rho e).
$$

The difference of the right and left sides is $(h_0^2-e)U_i+e(1-h_0)^2$. This is nonnegative for $e\le h_0^2$. Otherwise substitute $U_i\le1-e$ to bound it below by $(e-h_0)^2$. We can now sum over columns in (4) to obtain

$$
 \boxed{[2q-(2y-1)+C\rho]H\le L+C U.} \tag{6}
$$

For $q=y=1/2+\eta$ equation (6) gives

$$
 (1/C+\rho)(L-H)+U\ge\rho L .
 \tag{7}
$$

Here $1/C+\rho<1$ since $h_0\ge3/4$ and $\lambda>8/3$ imply $\lambda h_0(2h_0-1)>1$. Thus $(L-H)+U\ge \rho L$. Also $\rho\ge1-h_0\ge2\eta^2/\ln 2$. If $U=0$, let $y$ decrease to $1/2$ in (6) using $C\rho\ge0$ to get $2qH\le L$. More generally, if $H>0$ and $r=q-1/2-(L-H)/(2H)\in(0,1/8]$, choosing $y=1/2+r$ gives $U/H\ge1/h(1/2+r)-1$.

## 4. From a model to a label

Let $\nu$ be the model joint law on rows and component labels, with row marginal $Q$. If $Q$ vanishes on a row of positive $p$-mass, (1) holds with infinite divergence. Otherwise set $\mu(x,b)=p(x)\nu(x,b)/Q(x)$ on positive $p$-mass and zero elsewhere. This attaches the model posterior as a label without changing the input law. We have

$$
 D_{\mathrm{KL}}(\mu\Vert\nu)=D_{\mathrm{KL}}(p\Vert Q),\qquad
 H_\mu(X\mid B)\ge H_p(X)-\log_2 k .
$$

Mark precisely the columns absent given their label under $\mu$. At all positive prefixes within an unmarked label the model omission probability is at most half. Indeed presence somewhere in this label under $\mu$ implies presence there under $\nu$. Binary relative entropy against the model is at least $u(x,a)$, by minimizing over the allowed model forecast. The chain rule therefore gives

$$
 U+D_{\mathrm{KL}}(\mu_B\Vert\nu_B)\le D_{\mathrm{KL}}(p\Vert Q).
$$

Apply (7) to obtain (1). For an exact fit $U=0$ and the endpoint of (6) gives (2). The argument allows arbitrary dependencies inside the component, subject to the stated prefix test.
