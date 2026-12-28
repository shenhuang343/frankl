# Polynomials on union-closed families and traces on transversals

**AI research draft without independent human peer review.** [中文证明](polynomial-zh.md) · [Lean proof](../formal/Frankl/TracePolynomial.lean) · [Finite checks](polynomial.txt) · [Application to row counts](residues.md)

Let $\mathcal P\subseteq2^V$ be a finite union-closed family containing the empty set. A **transversal** meets every nonempty member. Let $t$ be the minimum cardinality of a transversal. Identify sets with their zero-one vectors.

**Trace theorem.** Suppose $f$ is a polynomial over any field, of degree at most $d$, with $f(\varnothing)\ne0$. For every transversal $T$,

$$
 \left|\left\{X\cap T:X\in\mathcal P,\ f(X)\ne0\right\}\right|
 \ \ge\ 2^{\max(t-d,0)} . \tag{1}
$$

In particular at least that many rows have nonzero values. The guarantee is sharp. On a full cube of dimension $t$, the product of $d\le t$ absence indicators has exactly $2^{t-d}$ nonzero values. No frequency or minimal-counterexample assumption enters the theorem.

On a *minimum* transversal $T$ one can construct a polynomial $G$ of degree at most $d$ with $G(\varnothing)=f(\varnothing)$, such that every pattern where $G$ is nonzero has a preimage where $f$ is nonzero. For the size function we can give all linear coefficients explicitly.

## 1. Alternating sums

Put $m_S(X)=\mathbf1_{\{X\cap S=\varnothing\}}$. On the Boolean cube every polynomial of degree at most $d$ is a linear combination of $m_S$ with $|S|\le d$. Expand each coordinate as $1-(1-x_i)$ and use idempotence.

Write $\mathcal P^*=\mathcal P\setminus\{\varnothing\}$ and define

$$
 \Lambda(f)=\sum_{\mathcal B\subseteq\mathcal P^*}
 (-1)^{|\mathcal B|} f\left(\bigcup\mathcal B\right).
$$

The empty union is empty. Union closure keeps all arguments in $\mathcal P$. We have

$$
 \Lambda(m_S)=\mathbf1_{\{S\text{ is a transversal}\}} . \tag{2}
$$

For a transversal only the empty subfamily contributes. Otherwise fix a nonempty row missing $S$. Toggle that row in each subfamily to pair equal values with opposite signs. It follows that $\Lambda$ vanishes on all functions of degree strictly below $t$. In particular the least degree representing the indicator of the empty row on $\mathcal P$ is exactly $t$.

## 2. Distinct traces

Group terms by the trace of the union on $T$ and set

$$
 a(Y)=\sum_{\substack{\mathcal B\subseteq\mathcal P^*\\
  (\bigcup\mathcal B)\cap T=Y}}
 (-1)^{|\mathcal B|} f\left(\bigcup\mathcal B\right).
$$

Since $T$ hits every nonempty row, $a(\varnothing)=f(\varnothing)$. Each nonzero value of $a$ requires at least one nonzero summand. For $S\subseteq T$ and $|S|<t-d$,

$$
 \sum_{Y\cap S=\varnothing}a(Y)=\Lambda(fm_S)=0 . \tag{3}
$$

A nonzero function $a$ on a Boolean cube with the left side zero for all $|S|<k$ has at least $2^k$ nonzero entries. Induct on $k$. The case $k=0$ is immediate. For $k>0$ the sum for $S=\varnothing$ vanishes, so there must be at least two nonzero entries. Split on a column distinguishing two of them. For $|S|<k-1$, adjoining this column to $S$ proves cancellation on the zero side. Subtracting gives cancellation on the one side. Each side has at least $2^{k-1}$ nonzero entries, as required. Apply this observation to (3).

[SignedSupport.lean](../formal/Frankl/SignedSupport.lean) proves the counting step. [TracePolynomial.lean](../formal/Frankl/TracePolynomial.lean) uses the absence monomial basis to define degree and proves the sum and product rules, the alternating sum argument and (1). The theorem `patterns` allows a nonminimum transversal.

## 3. A polynomial on a minimum transversal

Now let $|T|=t$ and put $G(Y)=(-1)^{|Y|}a(Y)$. In the usual positive coordinate basis on $T$ the coefficient of $\prod_{i\in U}x_i$ is

$$
 \begin{aligned}
 c_U
 &=\sum_{Y\subseteq U}(-1)^{|U|-|Y|}G(Y)\\
 &=(-1)^{|U|}\Lambda\left(fm_{T\setminus U}\right).
 \end{aligned} \tag{4}
$$

The first line is subset inversion. Summing these coefficients over $U\subseteq Y$ leaves $G(Y)$, since all the other terms cancel in pairs. For $|U|>d$ the degree on the right is at most $d+|T\setminus U|<t$, so $c_U=0$. See [inversion and truncation](../formal/Frankl/TraceTransform.lean) and the [degree proof](../formal/Frankl/RankPolynomial.lean).

For $i\in T$ put

$$
 C_i=\{x\in V:(T\setminus\{i\})\cup\{x\}\text{ is a transversal}\}.
$$

This is precisely the intersection of all rows meeting $T$ in $\{i\}$. Only those rows need to be hit by a new point after removing $i$.

For $m_{\{x\}}$, equations (2) and (4) give constant term one and linear coefficients $-\mathbf1_{\{x\in C_i\}}$. Subtract from one and sum over $x\in V$. For $f(X)=|X|$ the result is

$$
 G(Y)=\sum_{i\in Y}|C_i|. \tag{5}
$$

Hence **each** $Y\subseteq T$ has a preimage $X\in\mathcal P$ with

$$
 X\cap T=Y,\qquad |X|\equiv\sum_{i\in Y}|C_i|\pmod2 .
$$

Over the binary field let $b$ be the residue on the right and use the construction on $1+b-|X|$. Its transform has value one at $Y$. A nonzero input with this trace therefore realizes the desired parity. See the [exchange formula](../formal/Frankl/TraceAffine.lean) and [`parity_trace`](../formal/Frankl/RankPolynomial.lean).

For example, take the union closure of the empty row and $13,24,25$ where digits denote elements. A minimum transversal is $T=\{1,2\}$. Here $C_1=13$ and $C_2=2$. The trace $Y=2$ calls for an odd row. The two pair generators with this trace fail that test, but their union $245$ works.

## 4. Residues of row sizes

For any prime $p$ and $D\subset\mathbb F_p$ with $0\notin D$, take

$$
 f(X)=\prod_{a\in D}(|X|-a).
$$

This has degree at most $|D|$ and is nonzero at the empty set. At least $2^{\max(t-|D|,0)}$ rows have size avoiding $D$ modulo $p$. In particular, at least $2^{\max(t-1,0)}$ rows have even size, counting the empty row. In [Lean](../formal/Frankl/RankPolynomial.lean) the result `avoid_values` works over an integral domain, and `even_rows` uses the binary field. Applied to extension families these bounds give [internal row certificates](residues.md).

## 5. Finite checks

The [program](polynomial.cpp) adds nonempty rows in decreasing mask order, so all larger unions have been decided. It always includes the empty row. A separate recurrence takes $\mu(\varnothing)=1$ and $\mu(X)=-\sum_{Z\in\mathcal P,Z\subsetneq X}\mu(Z)$ on each nonempty row. This gives the combined sign of the terms in Section 1 with union exactly $X$, since the sum of signs for unions contained in a nonempty row $X$ is zero.

The [1,385,552 labelled families on five points](polynomial.txt) have a total of 3,112,197 choices of minimum transversal. For each choice the program compares all absence monomial coefficients, exchanges with intersections, (5), parity lifts and residue counts with $p=2,3,5$ and $0<|D|<t$. See the [reproduction steps](verification.md#trace-polynomials-and-residues). The general proof is independent of these examples.
