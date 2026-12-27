# One tangent for a range of two-column laws

[Main proof](README.md) · [中文](pair-zh.md) · [Lean](../formal/Frankl/PairCurve.lean)

Write $v=1-p$, $\varphi=809/500$ and

$$
\begin{aligned}
 I(p,d)&=(p-d)\ln(p-d)+(v-d)\ln(v-d)+2d\ln d-2p\ln p-2v\ln v,\\
 g(p,d)&=\varphi v I(p,d)-I(v^2,2vd-d^2).
\end{aligned}
$$

We use $0\ln 0=0$. The first expression is the mutual information of bits with marginals $p,p$ and off-diagonal probabilities $d,d$.

## Comparison

Suppose $.30\le p\le q\le .46$, $0\le D\le p$, $k\ge0$, $u\ge kq(1-q)$, and $G\ge\max(0,g(p,D))$. Choose $q(1-q)<d_*<q$. Check only at $x=q(1-q),q$ that

$$
 q(1-q)(kx-u)\ \le\ g(q,d_*)+(x-d_*)g_d(q,d_*).
 \tag{A}
$$

Then $(kD-u)p(1-p)\le G$. The two tests at a single frequency thus work for the entire range of $p$ and $D$.

## Derivative signs

In the region $pv\le d<p$, put

$$
 z=v-d,\quad h=z(p-d),\quad a=v^2-z^2=d(2v-d),\quad b=1-2v^2+z^2,
 \qquad R_i=d^2/h,\quad R_o=a^2/(z^2b).
$$

These denominators are positive, since $z>0$ and $v\le .7$. We have $1\le R_o\le R_i$. Indeed $a^2-z^2b=v^4-z^2\ge0$ since $z\le v^2$, and

$$
 zb-(2v-d)^2(p-d)=(d-pv)(2-4p+p-d)\ge0 .
$$

Differentiate to get

$$
\begin{aligned}
 g_d&=\varphi v\ln R_i-2z\ln R_o,\\
 g_{dd}&=\varphi v\left(2/d+1/z+1/(p-d)\right)+2\ln R_o
              -(4+8z^2/a+4z^2/b).
\end{aligned}
$$

The four reciprocals sum to at least 16 by Cauchy–Schwarz. The last parenthesis is increasing in $z^2$ at fixed $v$ since $1-2v^2>0$. At $z=v^2$ it equals $4/(1-v^2)^2$. Hence $g_{dd}\ge16\varphi v-4/(1-v^2)^2\ge0$, bounding $v$ below and $1-v^2$ below separately on $[.54,.60]$ and $[.60,.70]$.

For the other sign, keeping $d$ fixed, we obtain

$$
 g_{dp}=2\ln R_o-\varphi\ln R_i+T-\frac{\varphi v(1-2p)}h,
 \qquad T=-4+\frac{4z(2v-z)}b+\frac{8z}{2v-d}.
$$

The two log terms together are at most $.382\ln R_i\le .191(R_i-1/R_i)$. The second inequality follows by differentiating $x-1/x-2\ln x$ for $x\ge1$. Use $d^2-h=d-pv$ and multiply the upper bound on $g_{dp}$ by $d^2hb(2v-d)$. Its negative is

$$
 M=\big(\varphi v(1-2p)d^2-.191(d-pv)(d^2+h)\big)b(2v-d)
       -d^2h\big(-4b(2v-d)+4z(2v-z)(2v-d)+8zb\big).
$$

Here $M\ge0$, so $g_{dp}\le0$. The following are two ways to verify the polynomial sign.

* Put $d=pv+tp^2$ with $0\le t\le1$. In [PairSign.lean](../formal/Frankl/PairSign.lean) the ring identity `expansion` writes $400^8(1000M)$ as $p^4$ times a polynomial in $50p-15,23-50p,t,1-t$ with 63 positive integer coefficients. All arguments are nonnegative.
* Independently put $p=.3+.16x$. The polynomial in $x,t$ has degrees at most $12,6$ respectively. [edges.py](edges.py) interpolates it at $(i/12,j/6)$ by successive finite differences in each coordinate and converts to the Bernstein basis. With $B_{n,r}(x)=\binom nr x^r(1-x)^{n-r}$ the conversion is $x^i=\sum_{r=i}^n\binom ri B_{n,r}(x)/\binom ni$. All 91 tensor coefficients are positive, the least being $24008477976163468557/30517578125000000000000$.

## Transfer to smaller frequencies

At $d=pv$ both bits are independent, as are the output bits. Thus $g(p,pv)=g_d(p,pv)=0$. Convexity gives $g(p,d)\ge0$ for $pv\le d\le p$, extending to $p$ by continuity.

If $D\le q(1-q)$ the claim follows from $G\ge0$. Otherwise, for $q(1-q)\le x<D$ we have $g_d(p,x)\ge g_d(q,x)$ since $r(1-r)\le x<r$ throughout $p\le r\le q$. Therefore $g(p,x)-g(q,x)$ is nondecreasing in $x$ from a nonnegative initial value. Continuity at $D$, including $D=p$, gives $g(p,D)\ge g(q,D)$. The latter dominates its tangent by convexity. Both sides of (A) are affine, so the two tests suffice at $D$. If $kD-u>0$ use $p(1-p)\le q(1-q)$ to finish. Otherwise $G\ge0$ suffices.

The theorem `Frankl.PairCurve.transfer` proves this implication over the reals. Its hypotheses include (A) and the two lower bounds on $G$. The certificate checks (A) separately, and the main proof derives the bounds on $G$ from entropy.
