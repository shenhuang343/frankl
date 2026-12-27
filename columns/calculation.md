# The finite range of log-sizes

[Main proof](README.md) · [中文](calculation-zh.md) · [Reproduction](verification.md)

This part covers $10.39\le L\le10^5$, including both endpoints. All terminating decimals are exact. Notation is from the main proof.

## 1. Cover in size and input frequency

Use the [bands](bands.txt) for $L$ and [trials](cert.txt) for $P$. A band $[l,h]$ supplies $\tau\in\{3,4\}$, an upper bound $b\ge p$ and $e\ge\epsilon=e^{-L}$. Here $b\le .4301$ and $e\le .000031$. For the cap, $d(L)$ is concave on $L\ge10$. Indeed

$$
 d'(L)=.262\frac{L(L+40)}{(L+20)(L^2+2L+40)}
$$

and the second derivative has the opposite sign to $L^4+80L^3+800L^2-1600L-32000$, positive there. Up to $12$ the tangent at $11.1$ gives $p<.4301$ by checking both endpoints. For $L\ge12$ use $12d'(12)<d(12)$ and concavity to see that $p$ decreases. See [edges.py](edges.py).

For each band use a trial with $P\in[x_0,x_1]$. The first two bands cover $[0,.4043]$ in frequency for their respective powers. The other 179 cover $[.4043,b+5e]$ or more. They match the powers of the first two bands wherever needed. Thus (3) ensures coverage. We may relax the marking and scale conditions to

$$
 t=1-\frac1{2(1-b)}\le\theta,\qquad
 1<Q_-=\frac{(1-x_0)^{-\tau}}{1-t+4e}
 \le Q\le Q_+=\frac{2}{(1-e)(1-b)^{\tau-1}}<\exp(l).
$$

## 2. Expected scores

The two scores at $s\in[0,1]$ are

$$
 f_j(s)=c_j+a_j s-k_j s^2-\sum_i b_{ji}(s-h_i)_+^{n_i},
 \qquad j=0,1,
$$

with $a_j,k_j,b_{ji}\ge0$, $a_1\ge2k_1$, $n_i\in\{1,2\}$. Apply (7) to the cross score, whose base quadratic is increasing. Set $d_i=B b_{0i}+b_{1i}$ and take $c_*$ to be the maximum of $c(x)$ over the trial from the chosen line of the moment table. Use the middle line for $.34\le x_0<.4$ with $x_1\le.4$, the last for $x_0\ge.4$, and the first otherwise.

For a linear penalty we use

$$
 \mathbb E (S(W)-h)_+\le\mathbb E_\mu(2S-h)_+
$$

by convexity on the two inputs. For a quadratic penalty we use the full square of $S(X)+S(X')-h$, whose expectation is $2V+2P^2-4hP+h^2$. It follows that

$$
 B\mathbb E f_0(S(W))+\mathbb E f_1(S(C))\ge R(P)-\mathbb E_\mu J(S),
$$

where

$$
\begin{aligned}
 R(x)&=B(c_0+a_0x(2-x)-k_0U(x))+c_1+\tfrac12(a_1 x(3-x)-k_1 U(x))\\
 &\quad-\sum_{n_i=2}d_i(2x^2-4h_ix+h_i^2),\\
 J(s)&=\left(Bk_0 c_*+\tfrac12 k_1(1+c_*)+2\sum_{n_i=2} d_i\right)s^2
                 +\sum_{n_i=1}d_i(2s-h_i)_+ .
\end{aligned}
$$

The ordinary quadratic need not be increasing. Only the penalties are compared by inclusion on that side.

## 3. A contradiction by integration

For either output let $D_j$ be its entropy deficit and use the score $f_j$. The Gibbs bound and $\ln x\le x-1$ give

$$
 D_j\ge \mathbb E f_j+\ln Q+1-\int e^{f_j}d\nu .
$$

For the cross side this is applied with public choices fixed. Substituting into (4), using $\beta(P)\ge\beta(x_1)$ and $F\ln F\le0$, gives

$$
 \begin{aligned}
 1+B+R(P)&\le G(P)L+(w(P)-G(P))\ln Q+\int V(S)d\nu,\\
 V(s)&=B\exp f_0(s)+\exp f_1(s)+F\{J(s)+\beta(x_1)\ln F\},
 \qquad F=(1-s)^\tau .
 \end{aligned} \tag{8}
$$

Here $V(s)$ denotes a function, distinct from the input second moment $V$. Each trial gives $A,D,C,T,E,Z$, with $C,T,E\ge0$. These letters are local coefficients. Check for both $\delta=0,1$ and all $0\le s\le1$ that

$$
 V(s)\le F(A+Ds)+C(s-1/2)+Z+\delta(E(1-s)-T). \tag{9}
$$

By interpolation put $\delta=r$ on each row. Integration uses $\int F\,d\nu=1$, $\int FS\,d\nu=P$, the uniform mean cap and (2). Thus

$$
 1+B+R(P)\le G(P)L+(w(P)-G(P))\ln Q+A+DP+Q(Z+Ee-Tt). \tag{10}
$$

The left side is concave in $P$. The right side is convex since $G,w$ are convex and $L-\ln Q,\ln Q\ge0$. At $P=x_0,x_1$ check that (10) fails strictly. Choose $L$ from $l,h$ and take the two scale occurrences $\ln Q$ and $Q$ independently at the endpoints of $[Q_-,Q_+]$. This suffices since the relaxed expression is affine in each of the three variables. The sign of $Z+Ee-Tt$ is unrestricted. A [rejected example](negative.py) would pass with $Q_+$ alone in this term.

## 4. Checking every real score

For each flag subtract the right side of (9) from the left.

* The [rational program](replay.py) splits at each $h_i$ and at $h_i/2$ for linear penalties. On each resulting piece both $f_j$ are quadratics and the polynomial part of the residual is a polynomial of degree at most six. For each closed subinterval of length $\ell$, bound its second derivative from below term by term in $y=1-s$. For $F\ln F=\tau y^\tau\ln y$ use the lower bound $-\tau^2(\tau-1)$ on the second derivative, since $-\ln y\le1/y$ and $\tau\ge3$. The endpoint at $y=0$ follows by continuity. For a quadratic $f$ with second derivative $-2k$ use $(\exp f)''\ge-2k\exp f$ and bound the exponential by its larger endpoint value times $\exp(k\ell^2/4)$. For a total second derivative floor $N$, the larger endpoint value plus $\max(0,-N)\ell^2/8$ bounds each residual by the chord inequality.
* The [integer interval program](direct.cpp) encloses the function directly or uses the midpoint value plus the displacement interval times a first derivative enclosure. Across knots use the interval spanning both one-sided slopes, applying the mean value theorem separately on every smooth part. At $y=0$ use the upper bound zero on $F\ln F$ and $-\ln y\le1/y$ to enclose the derivative.

Both subdivide until strict negativity holds for both flags. The [record](checked.txt) gives 10,127 and 19,241 closed intervals, respectively, and an outer gap above $.0178$. This excludes the whole range.
