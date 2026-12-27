# Two inequalities for clipped binary entropy

[中文](clipped-zh.md) · [Application to unmarked returns](returns.md) · [Main proof](README.md) · [Verification](verification.md)

## 1. Statement

Let $Z$ take finitely many values in $[0,1]$, let $Z'$ be an independent copy and suppose $q=\mathbb E Z\ge q_0=.595699$. With $h$ the binary entropy in nats, put

$$
 d=.206,\quad \beta=.62,\quad \kappa=1.00001,\quad
 e=\mathbb E h(Z),\quad f=\mathbb E h(ZZ'),\quad
 m_c=\mathbb E\min(h(Z),d).
$$

Then

$$
 \begin{array}{ll}
 m_c\le\beta d &\Longrightarrow f\ge\kappa e,\\
 m_c\ge\beta d &\Longrightarrow f-e+(1-q)m_c\ge(1-q)\beta d .
 \end{array} \tag{C1}
$$

The first line can be used successively along a projection because revealing more information only decreases the mean of the concave function $\min(h,d)$ of an updated forecast. The second line will pay for the entropy needed to predict part of a return.

## 2. Two representative values

Write $G(x)=h(x)/x$ and $g(t)=G(e^{-t})$. Tilt the mass at each $Z>0$ by $Z/q$, let $T=-\ln Z$ under this law and use a star for expectation. With $T'$ an independent copy,

$$
 e=q\mathbb E_*g(T),\qquad
 f=q^2\mathbb E_*g(T+T'),\qquad
 m_c=q\mathbb E_*\min(g(T),d e^T).
$$

The function $g$ increases from zero to infinity. For $t>0$,

$$
 g'(t)=-e^t\ln(1-e^{-t})=\sum_{j\ge0}e^{-jt}/(j+1).
$$

This sum is log-convex by Hölder's inequality. Thus $g'(t+a)/g'(t)$ is nondecreasing in $t$ for each $a\ge0$. Consequently $g(g^{-1}(s)+a)$ is convex in $s$, including zero by continuity. This is the change of variables in the [fixed entropy comparison](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/verification.md).

Split the tilted law into the classes $h(Z)\ge d$ and $h(Z)<d$, with first-class mass $u$. In each class replace $g(T)$ by its conditional mean. Denote the resulting $Z$ values by $x,y$, choosing any valid representative of an empty class. Apply conditional Jensen in the two arguments separately. The replacement cannot increase $f$ and leaves $e$ unchanged. Since $g$ is concave and increasing, $\exp(g^{-1}(s))$ is convex. Thus the mean of $d e^T$ in the first class cannot increase. In the second class keep the linear cost $g(T)$ even if the representative leaves the class. We have

$$
 \begin{aligned}
 E&=uG(x)+(1-u)G(y)=e/q,\\
 B&=u^2G(x^2)+2u(1-u)G(xy)+(1-u)^2G(y^2)\le f/q^2,\\
 z&=u\,d/x+(1-u)G(y)\le m_c/q .
 \end{aligned} \tag{C2}
$$

The first class is an interval, so $h(x)\ge d$ and $B\ge E\ge z\ge0$. We need no additional feasibility condition on reversing the tilt. Concavity of $g$ gives $2G(xy)\ge G(x^2)+G(y^2)$, so $B$ is concave quadratic in $u$.

Set $p_0=1-q_0,\ v=\beta d/q_0$. It suffices to check

$$
 z\le v\ \Longrightarrow\ q_0B\ge\kappa E,\qquad
 z\ge v\ \Longrightarrow\ q_0B-E+p_0(z-v)\ge0. \tag{C3}
$$

Indeed, $m_c\le\beta d$ implies $z\le v$. If $m_c\ge\beta d$ and $z\le v$, the conclusion follows from $f\ge e$. Otherwise $B\ge z$ gives

$$
 qB-E+(1-q)(z-v)\ge q_0B-E+p_0(z-v).
$$

Multiply by $q$ and use $m_c-\beta d\ge q(z-v)$. This step and quadratic interpolation are checked in [Clipped.lean](../formal/Frankl/Clipped.lean).

## 3. Endpoints and the breakpoint

Take $a=.052,\ b=.948$. Direct comparisons give $h(b)<d,\ d/b>v,\ G(b)>v$. Hence $a\le x\le b$ and $d/x>v$. By concavity it suffices to check (C3) at $u=0,1$ and at the possible breakpoint $z=v$.

**At zero.** If $G(y)\le v$, then $y\ge b$. By the derivative calculation in [`2 of the main proof](README.md), $G(y^2)/G(y)$ increases on $[b,1)$, and $q_0G(b^2)>\kappa G(b)$. At $y=1$ both sides vanish. If $G(y)\ge v$, we need $q_0(G(y^2)-G(y))\ge p_0v$. We already have this at $G(y)=v$, and $g(2t)-g(t)$ increases with $t$. In fact $2g'(2t)>g'(t)$ is equivalent to $2A(y^2)>yA(y)$ for $A(y)=-\ln(1-y)$. Using $A(y^2)=A(y)-\ln(1+y)$ it is enough to prove $(2-y)A(y)>2\ln(1+y)$. The difference starts at zero and by $A(y)<y/(1-y)$ its derivative is

$$
 -A(y)+\frac{2-y}{1-y}-\frac2{1+y}
 > -\frac y{1-y}+\frac{2-y}{1-y}-\frac2{1+y}>0 .
$$

**At one.** Check

$$
 q_0G(x^2)-G(x)+p_0(d/x-v)>0\qquad (a\le x\le b).
$$

**At $z=v$.** We need only consider $G(y)\le v$, hence $b\le y\le1$. Check

$$
 q_0B-\kappa E>0,\qquad u=\frac{v-G(y)}{d/x-G(y)}. \tag{C4}
$$

The displayed value of $u$ is nondecreasing in both $x$ and $y$. Enclose it on each rectangle, then lower-bound the true concave quadratic at the two ends of that enclosure.

## 4. Two interval implementations

The [direct integer program](direct.cpp) uses only monotonicity of $G$. On $x\in[l,r],y\in[s,t]$, lower-bound $B$ with $G(r^2),G(rt),G(t^2)$ and upper-bound $E$ with $G(l),G(s)$. Logarithms use scaling by powers of two, the atanh series and outward rounding at each step. It checked [3,289 intervals and 4,652,360 rectangles](direct.txt).

The [rational program](clipped.py) writes the same expression as an average of the kernel

$$
 K(x,y)=q_0G(xy)-\kappa(G(x)+G(y))/2.
$$

Its partial derivative with respect to $G(x)$ is

$$
 q_0\frac{-\ln(1-xy)}{y[-\ln(1-x)]}-\frac{\kappa}{2}.
$$

By the log-convexity in `2 this is nonincreasing in $x$ and nondecreasing in $y$. The ratio lies in $[0,1]$, which also gives bounds at the ends by limits. Apply a partial derivative enclosure successively to each variable, subtracting the largest possible drop from a selected corner. The single-variable test uses this kernel and adds back $(\kappa-1)G(x)$. This implementation checked [183 intervals and 24,500 rectangles](clipped.txt). Both checks use concavity of the true quadratic. They impose no concavity assumption on the rounded coefficients.
