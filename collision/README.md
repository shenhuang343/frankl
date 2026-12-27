# Near collisions and the number of columns in a possible counterexample

[中文](proof-zh.md) · [Finite labels](labels.md) · [Unmarked returns](returns.md) · [Clipped entropy](clipped.md) · [Verification](verification.md) · [Earlier finite bound](../finite/README.md)

OpenAI Codex, 27 December 2026. Research draft for independent review. No claim of priority.

## Results and scope

Let $\mathcal F$ be a finite union-closed family with nonempty union, $m=|\mathcal F|$, and $p$ its maximum point frequency. Use natural logarithms. Put

$$
 L=\ln m,\quad J=\ln L,\qquad
 \alpha=\frac{701604297}{1735355000},\qquad
 \varphi=\frac{1+\sqrt5}{2},\qquad
 r=\frac{1-\varphi(1-\alpha)}{2-\varphi},
$$

$$
 b_0=.888628,\qquad K=b_0+1/2,\qquad
 \omega=1-\frac{.123628}{.13507492448},\qquad \beta=.62 .
$$

**Theorem 1.** Along any sequence with $m\to\infty$,

$$
 \boxed{\displaystyle
 \liminf (p-\alpha)\frac L J\ \ge\
 C=\alpha\left(1-r^2+\frac{\omega\beta}{2K}\right)>.40833.} \tag{1}
$$

**Theorem 2.** In any sequence of strict counterexamples to Frankl's conjecture with $m\to\infty$, let $n$ count the distinct nonzero incidence columns. Then

$$
 \boxed{\displaystyle
 \liminf\left(\frac{m-1}n-1-\frac1{1-2\alpha}\right)\frac L J
 \ \ge\ \frac{2C}{(1-2\alpha)^2}>22.2925.} \tag{2}
$$

The baseline $1+1/(1-2\alpha)$ is about $6.224668907$. A strict counterexample has all frequencies strictly below one half. The size $m$ is measured on the original family, without adjoining the empty row.

Theorem 1 uses the baseline of [Dumitru v2](https://hexagonmath.org/pdf/2612.04815v2). Our [earlier finite result](../finite/README.md) gives $\min(1/2,\alpha+0.11646\ldots/L)$. Equation (1) has no explicit starting size. Any stronger universal constant would make the left side of (1) infinite. For instance, a [preprint by Wang](https://doi.org/10.5281/zenodo.25665737) reports a larger constant. Applying a frequency inequality after rows have been deleted requires an additional argument, since the remaining family can fail to be union-closed. This is needed for (2).

[Long's two-trace argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/rate/README.md) gives $.70 b$ and $1.4 b/(1-2b)^2$ at $b=935723/2314920$. We change both the baseline and the coefficients. We use his [deletion method](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md) and [weights constrained by trace entropies](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/blocks/visible.md). First we bound the probability that two independent rows almost agree in a weighted distance by $r^2+o(1)$. This gives $\alpha(1-r^2)>.40068$ without our clipped entropy computations. For the last term we then use [clipped entropy](clipped.md) to show that a random row of one decomposition of a union is far from both rows of a second decomposition with probability at least $.62-o(1)$ in the unmarked experiment. We do not improve the largest reported unrestricted frequency constant or resolve the full conjecture.

## 1. Entropy estimates

Draw a finite label $I$, take $X$ uniformly from its nonempty union-closed subfamily $\mathcal G_I\subseteq\mathcal F$, and independently repeat to obtain $(I',Y)$. Let $P$ be the maximum frequency under the law of $X$. Write $W=X\cup Y$ and

$$
 M=H(X\mid I),\qquad U=H(W\mid I,I').
$$

In the [label experiment](labels.md), resample two input pairs independently given the two labels, their union and possible marks. Let $V$ be the mean conditional entropy of the four cross unions formed by taking one row from each return. Condition on the two labels and fix the public choices, averaging over the latter after taking entropy. Integrate out the common union and marks before taking these entropies. The marked and unmarked experiments have weights $1-\omega$ and $\omega$ respectively. Put $a=.4042$.

We use the following two facts. The [unmarked return argument](returns.md) also uses an intermediate inequality in the derivation of (4).

1. If $L-M=o(L)$, then $P>a$ for large $m$. Whenever $P>a$,

$$
 (P-\alpha)M\ \ge\
 \frac{\alpha}{K}\{b_0(M-U)+(M-V)\}. \tag{3}
$$

2. With subscripts denoting projections, for any column set $T$ and $P>a$,

$$
 H(W_T)-H(X_T)\le L-M+\frac{(P-\alpha)_+}{\alpha}M . \tag{4}
$$

The second statement uses **fine labels** $(I,X_T)$. A projected uniform row need not be uniform, so a small $L-U$ alone would not justify (4). Our [finite-label extension](labels.md) is derived from the proof in [Dumitru v2, §§2–7](https://hexagonmath.org/pdf/2612.04815v2). The note records the remaining analytic and numerical dependencies.

## 2. An event on which many points are rare

Write $h$ for binary entropy.

**Lemma.** Let $X$ be a random binary vector and $Y$ an independent copy. Suppose all marginals are at most $\alpha+o(1)$, and an event $B$ satisfies $\liminf\Pr(B)>r$. If a set of coordinates $T$ satisfies

$$
 \max_{i\in T}\Pr(X_i=1\mid B)=o(1),
$$

then for some fixed $\gamma>0$, eventually

$$
 H((X\cup Y)_T)\ge(1+\gamma)(H(X_T)-\ln2). \tag{5}
$$

It suffices to know the joint law of $(X,\mathbf1_B)$ and draw an independent joint copy.

**Proof.** Recall the [Chase–Lovett product inequality](https://arxiv.org/abs/2211.11689)

$$
 h(xy)\ge\frac{\varphi}{2}\big(yh(x)+xh(y)\big),\qquad x,y\in[0,1].
$$

For a verification put $g(t)=e^t h(e^{-t})$ for $t\ge0$. At $x=e^{-t}$ in the interior,
$g''(t)=-\ln(1-x)/x-1/(1-x)<0$. By concavity it suffices to apply $h(z^2)\ge\varphi z h(z)$ at the midpoint of $-\ln x,-\ln y$ in the $t$ variable. For the latter inequality put $A(z)=\ln z\ln(1-z)/h(z)$. It is symmetric and strictly decreasing on $(0,1/2]$ since

$$
 A(z)^{-1}=\int_0^1(z^t+(1-z)^t)\,dt
$$

is symmetric and strictly concave. For $Q(z)=zh(z)/h(z^2)$ we have $z Q'(z)/Q(z)=(A(z)-A(z^2))/\ln z$. Hence the maximum is $1/\varphi$ at $z^2=1-z$. Use continuity at the ends. This single-variable argument follows [Ganz, §4](https://hexagonmath.org/pdf/2612.07043v1).

Read $T$ in a fixed order. Let $Z$ forecast that the current bit is zero given the indicator of $B$ and past bits, and let $e=\mathbb E h(Z),q=\mathbb E Z$. Giving the corresponding information on each side, the expected conditional entropy of the current union bit is $\mathbb E h(ZZ')$ with $Z'$ an independent copy. We claim this is at least $(1+\gamma)e$ uniformly in position.

If $e\to0$, uniformly

$$
 \mathbb E h(ZZ')\ge(2q-o(1))e. \tag{6}
$$

Indeed, put $K_0(x,y)=y h(x)+x h(y)-h(xy)$. By concavity $K_0\le xh(y)$ and symmetrically. Decomposing two independent Bernoulli trials by the first failure gives

$$
 K_0(x,y)\le(1-xy)h((1-x)/(1-xy))\le(2-x-y)\ln2,
$$

taking zero at $x=y=1$. For $0<d<1/2$ the contribution where at least one variable is at most $1-d$ is bounded by $2(d+e/h(d))e$ using the first bounds and $\Pr(d<Z\le1-d)\le e/h(d)$. When both exceed $1-d$, use $h(x)\ge(1-x)\ln(1/d)$ to get at most $2e\ln2/\ln(1/d)$. First let $e\to0$ then $d\downarrow0$.

If instead $e$ stays bounded away from zero along a subsequence, set $\widehat Z=1$ on $B$ and keep $Z$ elsewhere. The mean absolute change is $o(1)$, changing both entropies by $o(1)$. Put $v=\Pr(B)$ and $\widehat q=\mathbb E\widehat Z$. When exactly one sample is on $B$ use the other entropy directly, and when neither is on $B$ apply the product inequality. Thus

$$
 \mathbb E h(\widehat Z\widehat Z')\ge
 [2v+\varphi(\widehat q-v)]\mathbb E h(\widehat Z).
$$

Since $q\ge1-\alpha-o(1)$, the bracket has lower limit strictly greater than $\varphi(1-\alpha)+(2-\varphi)r=1$. Also $2(1-\alpha)>1$ in (6). If the margin were not uniform we could take a sequence of violating positions and pass to one of these two cases according to the limit of $e$. Zero entropy is harmless. Finally the two pasts determine the past of the union. Sum by the chain rule and use $H(X_T\mid\mathbf1_B)\ge H(X_T)-\ln2$ to get (5).

## 3. Deleting rows and choosing two sets of weights

We prove a more general form of (1). Assume all original frequencies are at most one half. Take any $\mathcal E\subseteq\mathcal F$ with $N=|\mathcal E|\ge m/3$, such that each point is absent from at most $D_0$ deleted rows for a fixed constant $D_0$. **There is no closure assumption on $\mathcal E$.** Let $p$ now be the largest frequency within $\mathcal E$. We claim (1) still holds. It suffices to consider subsequences with $p\le\alpha+O(J/L)$. Write $\nu$ for uniform counting on $\mathcal E$ and $\mathcal F_i$ for the original rows missing $i$, so $|\mathcal F_i|\ge m/2$.

### 3.1 Sampling with one omitted column as label

Minimize $\sum_{A\in\mathcal F}(1-S_v(A))^2$ over probability vectors $v$ on the points, where $S_v(A)=\sum_{i\in A}v_i$. A minimum exists by compactness. At a minimizer choose $I=i$ with probability proportional to $v_i|\mathcal F_i|$, then draw $X$ uniformly from $\mathcal F_i$. This gives a law $\mu$ proportional to $1-S_v(A)$. One-sided differentiation towards each unit vector gives

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S_v(X).
$$

Each frequency is at most the right side and their weighted mean is that side. Here $M\ge L-\ln2$, hence (3) and $U,V\le L$ give $P\ge\alpha-O(1/L)$. The sum of $1-S_v$ on deleted rows is at most $D_0$. With $A_v=\mathbb E_\nu S_v\le p$,

$$
 -D_0/N\le \mathbb E_\nu[(S_v-P)(1-S_v)]
  =(A_v-P)(1-A_v)-\operatorname{Var}_\nu S_v .
$$

It follows that $P\le p+O(1/N)$ and $\operatorname{Var}_\nu S_v=O(J/L)$. Thus $\|\mu-\nu\|_{\rm TV}=o(1)$ since the mean under $\nu$ of $1-S_v$ is bounded below and the $\mu$ mass off $\mathcal E$ is $O(1/m)$. We will also use

$$
 H_\mu(X_T)=O(J)\quad\Longrightarrow\quad H_\nu(X_T)=O(J). \tag{7}
$$

Indeed $S_v>3/4$ has $\nu$ mass $O(J/L)$ and contributes at most that times $L$ to conditional entropy. Elsewhere in $\mathcal E$ we have $\nu(A)\le12\mu(A)$. Splitting $\nu$ into these two parts costs at most $\ln2$. By concavity the second part contributes at most $12H_\mu(X_T)$.

### 3.2 Ensuring entropy on sets of positive weight

Put $B_0=J^2$. There is another probability vector $w$ on the points whose score $S(A)=\sum_{i\in A}w_i$ satisfies

$$
 B_0 w(T)\le H_\nu(X_T)\quad\text{for all }T,\qquad
 \mathbb E_{\mathcal F_i}S\ge\alpha-O(B_0/L)\quad\text{for all }i . \tag{8}
$$

Here the second expectation uses uniform counting in the indicated subfamily. To prove this by finite minimax, take any mixture of the $\mathcal F_i$ and sort columns by decreasing frequency in the mixture. Assign each column its conditional entropy under $\nu$ given earlier columns, stopping at total $B_0$ and truncating the last term as needed. Divide by $B_0$. This is possible since $\ln N>B_0$. For any $T$ keeping just those terms and discarding other conditioning gives the first inequality.

Take the prefix $T_0$ strictly before the last allocated column. Reveal $X_{T_0}$ after selecting label $i$, then delete the prefix. The cells stay uniform and union-closed, with projection injective in each cell. At most $D_0$ rows of $\mathcal F_i$ are outside $\mathcal E$. Thus

$$
 H_{\mathcal F_i}(X_{T_0})
 \le\ln2+\frac{N}{|\mathcal F_i|}H_\nu(X_{T_0})
      +\frac{D_0}{|\mathcal F_i|}\ln\max(1,D_0)=O(B_0).
$$

We used concavity after splitting $\nu$ according to absence of $i$. This experiment has $M\ge L-O(B_0)$ and all outputs in the projection of the original family, with at most $m$ rows. By (3) the remaining maximum pooled frequency is at least $\alpha-O(B_0/L)$. Each allocated column has at least this frequency. The constants hold uniformly in the mixture. On the compact convex polytope satisfying the first inequality, minimax against the mixture of labels now gives one $w$ working simultaneously for every $i$.

Multiply the second inequality in (8) by $w_i|\mathcal F_i|/N$, sum over $i$, and remove an error $O(1/N)$ for deleted rows. This gives

$$
 \mathbb E_\nu[(1-S)(S-\alpha)]\ge-O(B_0/L).
$$

Expand using $\mathbb E_\nu S\le p$ to get

$$
 \mathbb E_\nu(S-\alpha)^2=O(B_0/L),\qquad
 \mathbb E_\mu(S-\alpha)^2=O(B_0/L). \tag{9}
$$

For the second estimate use $\mu(A)\le2/m$ and $\mu(\mathcal E^c)=O(1/m)$.

## 4. Bounding near collisions

Put $d_w(A,B)=\sum_{i\in A\mathbin{\triangle} B}w_i$. The following restriction holds for every event $D$ of limiting lower $\nu$ mass greater than $r$.

> If the conditional $\nu$ frequencies of all columns of $T$ given $D$ tend to zero uniformly, then $w(T)=o(1)$.

Indeed the total variation distance tends to zero, so apply (5) to the same event under $\mu$. From (4) and $P\le\alpha+O(J/L)$ we get $H_\mu(X_T)=O(J)$. Now use (7) and (8). This works on every subsequence.

**Near-collision estimate.** For any $\varepsilon_m\downarrow0$,

$$
 \limsup\Pr_{\mu\otimes\mu}(d_w(X,Y)\le\varepsilon_m)\le r^2 . \tag{10}
$$

It suffices by total variation to work under $\nu$. By (9) put aside rows with $|S-\alpha|>1/J$, of mass $o(1)$. All subsequent masses are under the original $\nu$, without renormalization.

Fix $0<\theta<1$ and an integer $k\ge1$. Whenever some remaining center has a closed $\varepsilon_m$-ball of remaining mass at least $\theta$, consider the next $k$ disjoint shells of width $\varepsilon_m$ outside this ball. Pick a shell of mass at most $1/k$ and extract the remaining points through its inner radius as a block, leaving the shell itself. Stop when this is no longer possible. There are at most $1/\theta$ blocks. A row in a block and a still unassigned row at distance at most $\varepsilon_m$ require the latter row to be in that shell. Thus the probability of a near pair in different blocks or involving the remainder is at most $2/k+\theta$, the latter term for two rows in the remainder.

Pass to a subsequence with fixed block count and converging masses, sorted with limits $a_1\ge a_2\ge\cdots$. For any subcollection of blocks whose limiting mass exceeds $r$, the union of its centers has score $1-o(1)$. Indeed, outside the center union the $w$-weighted sum of conditional frequencies in the subcollection is at most $k\varepsilon_m$. Discard columns with frequency above $\sqrt{k\varepsilon_m}$ at cost $o(1)$ in weight, then apply the restriction at the start of this section. We may take $\varepsilon_m>0$.

A single center or the union of two centers has score at most $2\alpha+o(1)<1$. Thus $a_i\le r$ and $a_i+a_j\le r$ for $i\ne j$. Moreover, except on column weight $o(1)$, each column is missed by centers of total limiting mass at most $r$, since there are only finitely many subcollections. Average over the columns to get $(1-\alpha)\sum_i a_i\le r$.

These inequalities imply $\sum_i a_i^2\le r^2$. If the maximum $x$ is at most $r/2$, use $\sum_i a_i\le2r$. Otherwise every other term is at most $r-x$, so

$$
 \sum_i a_i^2\le x^2+(r-x)(2r-x)
 =r^2-(2x-r)(r-x)\le r^2 .
$$

The empty collection also works. The upper limit on near pairs is at most $r^2+2/k+\theta$. Let $k\to\infty$ and $\theta\downarrow0$ to obtain (10).

## 5. The ordinary union and four cross unions

Return to the experiment of §3.1 and define

$$
 \mathcal B=\{A\in\mathcal F:\alpha+1/J\le S(A)\le9/10\}.
$$

The fraction of $\mathcal E$ in $\mathcal B$ is $O(J^4/L)$ by (9). The sum of $1-S$ on deleted rows is at most $D_0$, so at most $10D_0$ of them can be in $\mathcal B$. For $U_0$ uniform on the original family, $U_0(\mathcal B)=O(J^4/L)$.

With both switches active write the returns as $(X,Y),(X',Y')$. Each has law $\mu\otimes\mu$ after forgetting the record, and they share the union $W$. By (9) and (10), with probability at least $1-r^2-o(1)$ all four scores are in $\alpha\pm1/J$ and $d_w(X,Y)>12/J$. On that event

$$
 S(W)=\tfrac12(S(X)+S(Y)+d_w(X,Y))>\alpha+5/J.
$$

Every union of two rows has score at most $2\alpha+2/J<9/10$ on this event. By additivity,

$$
 S(X\cup X')+S(X\cup Y')=
 S(W)+S(X\cup(X'\cap Y'))\ge S(W)+S(X).
$$

Thus at least one of these two cross unions belongs to $\mathcal B$. The same holds with $Y$ in place of $X$. The ordinary union and at least two cross unions are in $\mathcal B$. No unconditional independence of the two returns is required.

**Extra contribution without marks.** If $X$ is at distance greater than $12/J$ from both $X',Y'$ and all four scores are in range, both cross unions using $X$ belong to $\mathcal B$. This adds at least one to the baseline count whether or not $X,Y$ are close. Likewise for $Y$. By the [unmarked return estimate (R1)](returns.md), a random row of the first return has distance greater than $12/J$ from both rows of the second with probability at least $\beta-o(1)$. That estimate uses independence conditional on the union and the two labels. Since the unmarked experiment has weight $\omega$, the mean probability that a cross union lies in $\mathcal B$ is at least

$$
 \tfrac12(1-r^2+\omega\beta)-o(1).
$$

Grouping relative entropy according to membership in $\mathcal B$, any output law $\lambda$ satisfies

$$
 L-H(\lambda)\ge\lambda(\mathcal B)\ln(1/U_0(\mathcal B))-\ln2 .
$$

Take the first term as zero for the empty event. Apply to each conditional distribution and average. Since $\ln L=J$,

$$
 L-U\ge(1-r^2-o(1))J,\qquad
 L-V\ge\tfrac12(1-r^2+\omega\beta-o(1))J .
$$

In (3) we have $L-M\le\ln2$ and $b_0+1/2=K$, giving $(P-\alpha)L\ge(C-o(1))J$. Use $P\le p+O(1/N)$ to conclude the version with deletions. Taking $\mathcal E=\mathcal F$ gives Theorem 1.

## 6. Columns in a counterexample

Merge equal columns to leave $n$ columns. Each original row is recoverable from its representative bits. Closure, row count and maximum frequency are unchanged. For the following stabilization from [Long v10, §14.1](https://hexagonmath.org/pdf/2612.01184v10) we give details ensuring the number of columns is preserved without any minimality hypothesis on the counterexample. Write $\mathcal C_i$ for the support of column $i$ and $M_i$ for the union of rows missing $i$. This is a row, and

$$
 j\notin M_i\quad\Longleftrightarrow\quad\mathcal C_j\subseteq\mathcal C_i .
$$

The $M_i$ are distinct and different from the top row $V_0$.

Work only with $y$ having minimal support. If $\mathcal C_y\subsetneq\mathcal C_x$, move each row $A$ containing $x$ and missing $y$ to $A\cup\{y\}$ when this larger row is absent. The row count is unchanged. Only the degree of $y$ can increase, and it is still bounded by that of $x$. If at least one of two rows moves, their new union is the old union with $y$ added, which is present in the new family. If two rows stay and their union would move, a row containing $x$ already has its larger mate with $y$, so the union has that mate as well, a contradiction. By minimality $M_y=V_0\setminus\{y\}$, and both it and the top stay. Thus $y$ cannot merge with any other column. Other columns retain their equality relations.

Each effective move increases the total of the row sizes, so the procedure stops. Each minimal column then has at most one strict upper column. Indeed, if $y$ lies below both $x,z$, every row containing $x$ either contains $y$ or has its mate with $y$. Either way it contains $z$. The reverse also holds, contradicting distinctness. Every column is minimal or lies above a minimal one. Hence strict inclusions form disjoint stars.

Now delete the top and all $M_i$. Every column misses at most two deletions. Each maximal column misses exactly one, so appears in $n$ deleted rows. Thus $n\le(m-1)/2$ and $N=m-1-n\ge m/3$ for large $m$. The residual maximum frequency $p$ is still attained by some originally maximal column. Therefore

$$
 p\le\frac{(m-1)/2-n}{m-1-n},\qquad
 \frac{m-1}n\ge1+\frac1{1-2p}.
$$

Apply §§3–5 to the residual family and take the tangent to the last convex function at $\alpha$. This proves Theorem 2.

## 7. Verification scope

[Stabilize.lean](../formal/Frankl/Stabilize.lean) proves the stabilization and deletion counts starting with a finite union-closed family with distinct, active and omissible columns. [Collision.lean](../formal/Frankl/Collision.lean) and [Clipped.lean](../formal/Frankl/Clipped.lean) check selected inequalities and algebra including the final constants. See [verification](verification.md) for two implementations of the clipped entropy tests and finite examples. The label extension, the limiting arguments and the full application still require written mathematical review.
