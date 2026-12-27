# Closing the finite-size bound

[Main proof](README.md) · [中文](calculation-zh.md) · [Programs and scope](verification.md)

All symbols through (9) are from the main proof. All terminating decimals in the inequalities are exact.

## 1. Polynomial bound for the exponential

Use $a_1=\lambda+k$, $a_2=A-1-\lambda-k-\eta$ and $A=\exp\lambda$. We require $0\le k\le\lambda$, $\eta,a_2\ge0$ and

$$
 \begin{aligned}
 U&=2(A-1-\lambda-\eta)-a_1^2\ge0,\\
 T_1&=\eta+(A-1)k-(A+1)\lambda+2(A-1)\le0 .
 \end{aligned} \tag{10}
$$

For a scale $b<1$ require $T_1=0$. Take $d=1$ when $b=1$, and $d=9/8$ for our smaller scales. We need $P/(bv)\le d$. If $\eta>0$ require also $R(-d)\ge1/A$, using the polynomial in the main proof. We show these tests suffice for $\exp f(x)\le R(x)$ on $[-d,1/b]$.

Let $F=R\exp(-g)$ with the original quadratic $g$, so $F(0)=F(1)=1$. Away from $0,1$ its derivative is

$$
 F'(x)=x^2(1-x)e^{-g(x)}
 \left[\frac{U}{x}-(2ka_2-a_1\eta)-2\eta k(1+x)+\frac{T_1}{1-x}\right].
$$

On each of $(-d,0)$ and $(0,1)$ the bracket is nonincreasing, so the minimum of $F$ is at an endpoint. At $-d$ the test suffices since $g(-d)\le-\lambda$. If $\eta=0$, the bracket is nonpositive for negative $x$, so the negative endpoint test can be omitted. When $T_1=0$, the bracket is nonincreasing throughout $(0,\infty)$ after removing the zero term. By Rolle's theorem it vanishes somewhere in $(0,1)$, so $F'\ge0$ after one. Finally the vertex of $g$ for $k>0$ is at least one and $R$ is nondecreasing on the positive axis. The bound survives replacing $g$ by its maximum to the right of the vertex. [Lean theorem](../formal/Frankl/Majorant.lean).

## 2. Small sizes and the cap

Write $D(L)=.26\ln(.6L+.4)$ here, distinct from the entropy deficit in (3). The tangent to $D$ at $3.13$ has negative intercept and slope less than $.473-\alpha$. Thus $\alpha+D(L)/L<.473$ for all $L>0$. For $L\ge3.7$, $D(L)/L$ is decreasing since $D(3.7)>3.7D'(3.7)$ and $D$ is concave.

Suppose a counterexample to (1) has $m\le23$. Among its union-closed subfamilies with at least two members take one minimizing its own maximum frequency $d/n$. Merge equal columns and discard zero columns. For its number $h$ of remaining columns we have $h\le1+d^2/n$, by [the counting proof](../finite/README.md) or [Lean](../formal/Frankl/Support.lean). Briefly, set aside the top and, for each column, the union of all rows missing it. These $h+1$ rows are distinct. Every inclusion-maximal column occurs in $h$ of them, so each column has at most $d-h$ hits elsewhere. The $n-d\ge2$ rows avoiding a maximum column include just one set-aside row. Their largest degree is at most $d-h+1$ and at least $(d/n)(n-d)$ by minimality.

There is no singleton row, since adjoining it pairs each row missing its point with a different row containing it. There is no two-point row either, since adjoining it injects the rows missing both points into rows containing both. Thus $n+h+\binom h2\le2^h$. Even with $h=1+\lfloor\lfloor .473n\rfloor^2/n\rfloor$ this fails for $2\le n\le23$. The right side minus both subtracted terms is nondecreasing in $h$.

For $24\le m\le41$ use the following closed intervals. At each integer $m$ the cap $p$ dominates $\lfloor m(\alpha+D(L)/L)\rfloor/m$. For example the right side of (1) at $36$ is slightly **below** $17/36$. Exact log bounds are used before taking floors.

| $m$ | $L$ interval | $p$ |
|---|---|---:|
| 24–25 | [3.17,3.22] | .459 |
| 26–27 | [3.25,3.30] | .462 |
| 28–29 | [3.33,3.37] | .465 |
| 30–31 | [3.40,3.44] | .467 |
| 32–33 | [3.46,3.50] | .469 |
| 34–41 | [3.5263,3.74] | .4706 |

For $m\ge42$ take $p=\alpha+D(L)/L$. In all remaining cases let $D_p=(p-\alpha)L$, $s=L(p-P)$. By (4) we need only $0\le s\le D_p+1$. For $L\le10^5$ this is contained in $[0,4]$.

## 3. The seven finite trees

A root uses one of the six rows above or $L\in[3.7,10^5]$, each with $s\in[0,4]$. Its descendants use closed halves including the split on both sides. The proof consists of the [tree](tree.txt), [rational replay](replay.py) and [edge checks](edges.py). A separate [integer implementation](cover.cpp) builds and checks the trees. Here are the validity conditions implemented by the programs.

* One can discard a box with $s_{\min}>\max D_p+1$. Otherwise enclose $p$ by monotonicity. Intersect the two interval bounds on $P$ from $p-s/L$ and $\alpha+(D_p-s)/L$ with $[0,p_{\max}]$. Use the second choice in (7) if the whole $P$ interval lies above or at $.4$, and the first otherwise.
* For each output separately take $b=1$ and rational $k$, or take $b=u_*$ and specify a positive rational $\delta$ with
  $k=((A+1)\ln A-2(A-1))/(A-1+\delta)$. In both cases $A$ is rational and $\eta=\delta k$. In the second case $T_1=0$ identically. Verify (10), the endpoint and coefficient tests, and the variance condition before (9). For $b=u_*$, $G_j=P\lambda/((1+j)u_*)$ has its minimum at an endpoint of the $P$ interval. Indeed $P/u_*=v$ for the first choice, and for the second its derivative has sign opposite to $4P^3-2P^2+3P-1$, positive as a polynomial on $[.4,.5]$.
* Let $\tau_j$ be an upper bound on $(1+M)/(1-p)$ for test $j$. Then $\ln H_j\le\ln(L+\tau_j s)-\ln L$. Bound the first logarithm from above by its tangent at the box center's argument, or a nearby positive rational. Also take an upper tangent for $D_p$ as a function of $L$.
* Expand $K\Gamma(L-D_0)$ as the maximum over $d\in\{\alpha,1-\alpha\}$ of $K(D_p-s-(P-\alpha)D_0)/d$, where $D_0=\ln(1+s/[L(1-p)])$. Enclose $(P-\alpha)D_0$ from below, and $z\ln(1/v)+wD_0$ from above. With the preceding bounds, the right side of (9) minus the left side is bounded above by the maximum of two affine functions plus $-(B+1)\ln L$. This function is convex, hence testing the four corners covers the whole box.

The [replay](replay.py) gives a strictly negative upper bound for every unpruned leaf among **2,239** leaves. Floating-point suggestions are outside the acceptance logic.

## 4. Unbounded interval

Suppose $L\ge10^5$ and put $J=\ln L$. Then $J>11.5$ and

$$
 0\le s\le .26J+1,\qquad .40428<P\le p<.40434,\qquad
 v\ge 1-p>.595,\qquad w=0,\quad z<.1401 .
$$

Use $u_*$ from the second line of (7) and the fixed, slightly larger $b=.622$. Then $P/(bv)<9/8$. Put $\epsilon=.005$, $(a_0,a_1)=(.425,.111)$ in this paragraph, and for $j=0,1$ use

$$
 A=\frac{a_j L}{s+\epsilon},\qquad
 \lambda=\ln A,\qquad
 k=\frac{(A+1)\lambda-2(A-1)}{A+2},\qquad \eta=3k .
$$

Here $A>2000$ and $7<\lambda<J+5$. Indeed $L/(.26J+1+\epsilon)$ increases on this range. We have $0<k<\lambda$ and $T_1=0$. The ratios $\lambda/A$ and $\lambda^2/A$ are decreasing and are below $.004$ and $.032$. Thus $A-1-\lambda-k-\eta>0$ and $2(A-1-\lambda-\eta)>(\lambda+k)^2$. At $d=9/8$,

$$
 R(-d)\ge 1-2d\lambda+d^2[A-1-2\lambda-3\lambda(1+d)]>1.
$$

Also $1+M\le(A+5\lambda)/b^2$ and $5s\lambda/L\le5(.26J+1)(J+5)e^{-J}<.004$ by decreasing the last expression from the cutoff. Consequently

$$
 H_j\le 1+\frac{a_j+.004}{.595b^2}\le H_j^*,\qquad (H_0^*,H_1^*)=(2.87,1.50).
$$

Here $b c_jH_j^*<3$ for both tests, giving the variance condition. Write $u=.40428/b$. We have $G_j\ge u\lambda/(1+j)$. Split at $P=\alpha$ before using the multiplier $\Gamma$.

**If $P<\alpha$**, both entries in the maximum defining $\Gamma$ are negative. Since $0\le D_0\le .65<L$, we have $\Gamma(L-D_0)\le0$. Using $\lambda>7$ for both scores, the left side of (9) minus the right side, divided by $K$, is greater than

$$
 7u+\frac{.1401\ln .595-B\ln 2.87-\ln 1.50}{K}>3.53 .
$$

**If $P\ge\alpha$**, the maximum is attained with denominator $\alpha$, so

$$
 \Gamma(L-D_0)\le (P-\alpha)L/\alpha=(D(L)-s)/\alpha,\qquad
 D(L)\le .26(J+\ln(.60001)).
$$

Minimize $s/\alpha-u\ln(s+\epsilon)$ using its tangent at $s=\alpha u-\epsilon$. The left side of (9) minus the right side, divided by $K$, is at least

$$
 \begin{aligned}
 &(u-.26/\alpha)\,11.5 +u(1-\ln(\alpha u))-\epsilon/\alpha\\
 &+\frac{u(B\ln .425+\tfrac12\ln .111)-B\ln 2.87-\ln 1.50+.1401\ln .595}{K}
 -\frac{.26\ln(.60001)}{\alpha} > .024 .
 \end{aligned}
$$

Here $u>.26/\alpha$. All endpoint log comparisons are rationally checked in [edges.py](edges.py). This excludes the entire tail.

**Correction to [e5c8fba](https://github.com/shenhuang343/frankl/blob/e5c8fba/hidden/calculation.md).** The previous text used $(D(L)-s)/\alpha+.00002$ as an upper bound in both cases. For $P=\alpha-1/(2L)$ the correct product is at least $-1/(2(1-\alpha))$, exceeding the old upper bound by more than $.39$. The check in [negative.py](negative.py) reproduces that failure. The finite tree already tests both denominators. Its certificate and the stated frequency bound are unchanged.
