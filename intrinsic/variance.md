# A sharp variance correction for binary products

[中文](variance-zh.md) · [Application](README.md) · [Rational checks](points.py)

Use binary entropy $h$ in nats and $A(t)=-\ln(1-t)$. Put $\rho=(\sqrt5-1)/2$.

**Lemma.** Let $Z$ have values in $[0,1]$, mean $q$, and let $Z_i$ be independent copies. For

$$
 s=2,\quad 1/2\le q\le\rho,
 \qquad\text{or}\qquad
 s=3,\quad 1/\sqrt3\le q\le\rho,
$$

one has

$$
 \mathbb E h(Z_1\cdots Z_s)-\mathbb E h(Z)
 \ \ge\ h(q^s)-h(q)+K_s\operatorname{Var}Z, \tag{V1}
$$

$$
 K_s=\min\left\{
 \frac{A(q)-s A(q^s)}{q^2},\
 \frac{h(q)-h(q^s)}{q(1-q)}
 \right\}.
$$

This is the largest possible coefficient for each stated $q,s$. At $q=\rho,s=2$ the coefficient is zero. In these ranges $h(q^s)\le h(q)$ since $q^s\le1-q$. Also $2A(q^2)\le A(q)$ since $(1-q)(1+q)^2\ge1$, and $3A(q^3)\le 3q A(q^2)\le2A(q^2)$ by convexity. Thus $K_s\ge0$.

The constants come from two extremal tests. The proof below uses a first variation to show why these tests suffice. Compare the correction in terms of the **entropy deficit** in [Long's fixed-mean comparison](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/verification.md). We give that comparison separately in [the proof notes](tools.md).

## 1. Why two support points suffice

Minimize the left side of (V1) minus $K_s\operatorname{Var}Z$ over laws of mean $q$. A minimum exists by weak compactness and continuity, including continuity of finite products of probability laws. Fix a minimizing law $\mu$. Put $U=Z_1\cdots Z_{s-1}$ and

$$
 f(y)=s\,\mathbb E h(yU)-h(y)-K_s y^2.
$$

The right derivative towards any other law $\nu$ of the same mean, along $(1-t)\mu+t\nu$, is $\int f\,d(\nu-\mu)\ge0$. Thus $\mu$ minimizes the integral of $f$ at this mean. There is an affine minorant of $f$ touching on the support of $\mu$. Indeed the minimum integral as a function of the mean is convex by mixing, has a supporting line at $q\in(0,1)$ and is bounded above by $f$ by taking point masses. Integrating the nonnegative difference against $\mu$ gives zero.

For $0<y<1$, writing $m_j=\mathbb E Z^j$, one has

$$
 y f''(y)=1-s q^{s-1}
  +(1-s m_2^{s-1}-2K_s)y+
   \sum_{j\ge2}(1-s m_{j+1}^{s-1})y^j. \tag{V2}
$$

Indeed the contribution from each product is $-U/(1-yU)$ after multiplying by $y$, also for $U=0$. On compact subintervals the second derivatives are uniformly bounded and the first derivatives are integrable since $u\ln u$ is bounded. The constant in (V2) is nonpositive. From degree one onwards the coefficients are nondecreasing. Hence the sign can only change from negative to positive. For instance, divide by the power of the first positive coefficient. The resulting function is nondecreasing. The series cannot vanish identically, as that would require $s q^{s-1}=1$, $m_j=q$ for $j\ge3$ (thus $Z\in\{0,1\}$), and $K_s=0$. The two means with $s q^{s-1}=1$ have $K_s>0$.

So $f$ is strictly concave and then strictly convex, with either part possibly absent. After subtracting an affine minorant, no interior point of the strictly concave part can minimize, and the closed convex part has at most one minimum. If the whole interval is concave, only its endpoints can minimize. In all cases the minimizing law is supported on $\{0,r\}$ with $q\le r\le1$, giving mass $q/r$ to $r$.

## 2. The one-variable comparison

Write $k=K_s$. It remains to bound from below on $[q,1]$

$$
 F(r)=(q/r)^s h(r^s)-(q/r)h(r)-kq(r-q).
$$

The variance here is $q(r-q)$. The two conditions $F'(q)\ge0$ and $F(1)\ge F(q)$ are exactly the two upper bounds defining $K_s$. This already proves necessity.

Put

$$
 G(r)= r^{s-1} A(r)-s q^{s-1}A(r^s)-k r^{s+1},
 \qquad F'(r)=qG(r)/r^{s+1}.
$$

Then $G(q)\ge0$. Define

$$
 H_s(r)=\sum_{j=0}^{s-1}r^j+(s-1)(r^{-1}-r^{s-1})A(r),
$$

$$
 C(r)=\frac{1-r^s}{r^{s-1}}G'(r)=
 H_s(r)-s^2 q^{s-1}-(s+1)k r(1-r^s).
$$

We show $C(q)>0$ and that $C$ first increases and then decreases on $[q,1)$, allowing the first part to be empty. Then $G$ can first increase and then decrease, so $F$ takes its minimum at an endpoint. The endpoint conditions finish the proof.

**Initial sign.** Substituting the upper bound $k\le[A(q)-sA(q^s)]/q^2$ gives

$$
 C(q)\ge\frac{1-q^s}{q}
 \bigg[\frac q{1-q}-2A(q)-s\bigg(\frac{s q^s}{1-q^s}-(s+1)A(q^s)\bigg)\bigg].
$$

The first two terms in the bracket together are increasing on $[.5,1)$, starting above $-.387$. The derivative of the inner parenthesis has the sign of $(s+1)q^s-1$. For $s=2$ its maximum on $[.5,.62]$ is below $-.196$ by testing both ends. For $s=3$ it decreases on $[.57,.62]$ from below $-.137$. This proves the strict sign.

**Shape of $C$.** We have $0\le k\le K$ for $K$ in the table. Indeed $A(q)-sA(q^s)$ decreases on the indicated ranges, since its derivative has sign $\sum_{j=0}^{s-1} q^j-s^2 q^{s-1}$. Evaluate the first bound for $k$ at $.5$ and $.577$ respectively. In particular $1/\sqrt3>.577$.

| $s$ | $K$ | $a$ | $b$ | $p$ | $d$ |
|---|---|---|---|---|---|
| 2 | .48 | .50 | .60 | .53 | .20 |
| 3 | .68 | .57 | .65 | 1.66 | .97 |

The series of $H_s$ has positive coefficients through degree $s-1$ and at $j\ge s$ the coefficients are $(s-1)(1/(j+1)-1/(j+1-s))<0$. Thus $H_s'$ is concave, and $H_s'''$ and $H_s''''$ are decreasing. The endpoint checks give $H_s'(a)>p,\ H_s'(b)>d$. On $[a,b]$ let $\ell$ interpolate $(a,p),(b,d)$. Then $H_s'\ge\ell>0$. Also

$$
 \ell(r)-(s+1)K(1-(s+1)r^s)>0
$$

as the expression and its derivative are positive at $a$ and the derivative increases. The two estimates cover $k=0,K$ and hence give $C'>0$ on $[a,b]$.

For $r\ge b$, $C'''(r)<0$. In order two use $H_2'''(b)+18K<0$. In order three use $H_3'''(b)+96Kb<0$ and $H_3''''(b)+96K<0$. Thus $C'$ is concave from $b$ onwards and positive at $b$. Its positive set there is an initial interval. This proves the asserted shape. $\square$

All the numerical comparisons in this proof use only rational endpoints and logarithms. [points.py](points.py) recomputes them with fractions and the remainder $\sum_{j\ge125}t^j/j\le t^{125}/(125(1-t))$. The two-support reduction uses the sign of $1-sq^{s-1}$, which explains the lower restriction on $q$ in the triple case.
