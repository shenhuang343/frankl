# Counting columns below the representatives

[中文](columns-zh.md) · [Threshold coupling](README.md) · [Verification](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## 1. A square term

Let $\mathcal F$ be a nonempty union-closed family with $m$ rows and $n$ columns. Choose a set $R$ of $b$ representative columns so that every column is contained in a representative, meaning that its presence in a row forces the presence of that representative. One can first remove zero columns and identify equal columns, which preserves $m$, closure and all nonzero frequencies. Taking one of each distinct inclusion-maximal incidence column then meets the condition.

For a uniform row $X$ write $S=X\cap R$, let $T$ be an independent copy of $S$, and put

$$
 L=\log_2 m,\qquad K=H(S),\qquad D=H(S\cup T).
$$

Suppose each representative has frequency at most $P$. Then all columns do. For $n>b$,

$$
 \boxed{(1-2P)(L-K)+\frac{(L-K)^2}{n-b}\le K-D .} \tag{8}
$$

For $P\le1/2$ define

$$
 \kappa=1-h(1/4),\quad \eta=1/2-P,\quad
 g(P)=\kappa-2\log_2(9/8)\eta-\log_2(256/243)\eta^2 .
$$

The following estimate removes $K,D$ when $L>b$,

$$
 \boxed{\quad 2\eta(L-b)+\frac{(L-b)^2}{n-b}\le b\,g(P).\quad} \tag{9}
$$

In particular $n-b\ge (L-b)^2/(\kappa b)$ at the half cap. For instance $L=400,b=100$ would require at least 4,769 more columns. The case $n=b$ necessarily has $L\le b$. When $L=K$ the square term vanishes. For instance, the full power set with all columns represented has $L=K=b$, and $K-D=\kappa b$. Its independent union attains our entropy loss cap. This does not assert equality in (9) for $L>b$.

To prove (8), use $S$ as the label in the [threshold experiment](README.md#2-the-union-experiment). Only the remaining $n-b$ columns need to be read. Mark a column when its chosen representative is absent. Thus $\delta_i\ge1-P$, and the union of the labels is recoverable from the output. The log size bound in (4) can be reduced by $D$. Indeed $H(Z\mid S,T)\le H(Z)-H(S\cup T)\le L-D$. It follows that

$$
 2(1-P)(L-K)+\sum_{i\notin R}e_i^2
 \le 2\sum_{i\notin R}\delta_i e_i+\sum_{i\notin R}s_i^2\le L-D.
$$

Use $\sum e_i=L-K$ and Cauchy–Schwarz. The same proof, reading a nonempty set $J$ of remaining columns first, gives the additional restriction

$$
 H(X\cap J\mid S)^2\le |J|\,[K-D-(1-2P)(L-K)] .
$$

This bounds conditional entropy even if the order giving the largest increments depends on $J$.

## 2. An explicit loss for the independent label union

Here are details giving $K-D\le b\,g(P)$ using only binary entropy. In this section use **nats** and denote binary entropy in nats by $h_e$. Set $A=\ln(256/243)$, $B=2\ln(9/8)$ and

$$
 d(x,y)=x h_e(y)+y h_e(x)-h_e(xy),\qquad f(x)=d(x,x).
$$

On $[0,1]$ we have $f(x)\le x(B+Ax)$. The right side agrees at $0$ and has the same value and derivative at $1/2$. In the open interval

$$
 f'''(x)=-\frac{2}{(1+x)^2}-\frac{2}{1+x}-\frac{2}{1-x}<0 .
$$

The interpolation error away from the nodes has the sign of $f'''(\xi)x(x-1/2)^2$ by repeated Rolle. Continuity handles the endpoints. By the [Gram expansion](../signals/scalar.md), $d(x,y)\le\sqrt{f(x)f(y)}$. Squaring the following bound leaves the nonnegative difference $B^2(x-y)^2/4$,

$$
 d(x,y)\le\sqrt{x(B+Ax)y(B+Ay)}
 \le B(x+y)/2+Axy .
$$

For iid forecasts $x,y$ of mean $q\ge1/2$, put $e=\mathbb E h_e(x)$, $u=\mathbb E h_e(xy)$. By concavity $h_e(xy)\ge x h_e(y)$. Thus

$$
 qe\le u,\qquad 2qe\le u+Bq+Aq^2 .
$$

Multiply the first inequality by $2q-1$ and the second by $1-q$, add, and divide by $q>0$. This yields

$$
 e-u\le(1-q)(B+Aq)
 =\kappa\ln 2-B(q-1/2)-A(q-1/2)^2 .
$$

Predict omission for each label bit from the previous label bits in any fixed order. The two histories are independent, and their individual prefixes determine the union prefix. The output increment is therefore at least $u$. All the means are at least $1-P\ge1/2$. The displayed bound decreases with $q$ on this interval. Sum, convert to bits, and use $K\le b$ in (8) to obtain (9).

The more involved fixed-mean comparison [(T3)](../intrinsic/tools.md#2-a-comparison-at-fixed-omission-mean) also gives a bound in terms of $h(q)-h(q^2)$ for $q\le(\sqrt 5-1)/2$. The simple polynomial here allows a direct Lean proof of the entire count.

## 3. Consequence for growing families

Take distinct nonzero columns and the maximal representatives. Suppose $P\le1/2$, $b\to\infty$ and $L/b^2\to\theta>0$. Then

$$
 0<\theta\le\frac{\kappa}{4},\qquad
 \liminf\frac{n-b}{b^3}\ge
 \frac{\theta}{2}\left(1-\sqrt{1-4\theta/\kappa}\right). \tag{10}
$$

At $\theta=\kappa/4$ the required lower limit is at least $\kappa/8$. Even the simpler (9) forces an order of at least $b^3$ in this regime.

For clarity the affine rank of these supports equals $b$. The $b$ omission indicators are distinct, nonzero, multiplicative functions on the semigroup of supports under union. They differ from the constant one. Such functions together with the constant are linearly independent. Indeed in a shortest relation choose functions $f_i,f_j$ differing at $s$. Evaluate the relation at $s\cup t$ and subtract $f_i(s)$ times the relation at $t$. The coefficient of $f_j$ survives and that of $f_i$ vanishes, a contradiction. A single nonzero function cannot form a relation.

Now take a subsequence approaching the lower limit in (10), passing again to a subsequence so that the fraction $v$ of uncertain predictors in the [rank argument](../blocks/forecast.md) has a limit. Equations (12) and the last estimate there give $K-D\le\kappa v b+o(b)$ and $\theta\le\kappa v(1-v)$. Hence $v>0$ and $v\le (1+\sqrt{1-4\theta/\kappa})/2$. By (8), the lower limit is at least $\theta^2/(\kappa v)$, giving (10). This last argument uses the written asymptotic proof, independently of the formal finite inequalities.
