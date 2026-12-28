# A quantitative binary entropy inequality

**AI research draft without independent human peer review.** [中文证明](golden-zh.md) · [Lean theorem](../formal/Frankl/GoldenPair.lean) · [Application](range.md)

To reproduce the numerical coefficient bounds from the repository root, run [the rational checker](check_golden.py) with `python3 rows/check_golden.py` (Python 3.10+, standard library only). This checks the tangent certificate. The analytic argument and the Lean proof are separate.

Use natural logarithms and $h(x)=-x\log x-(1-x)\log(1-x)$ with $0\log 0=0$. Write
$$
 r=(\sqrt5-1)/2,\quad \phi=1+r,\qquad C(x)=x(1-x)(x-r)^2.
$$

**Theorem.** For $0\le x,y\le1$,
$$
 h(xy)\ge\frac\phi2\big[xh(y)+yh(x)\big]
       +\frac c2\big[y C(x)+x C(y)\big]+\frac{xy}4(x-y)^2,\tag{1}
$$
where $c=0.891549285189268902$. Holding the final term fixed, the supremum $c_*$ of all admissible coefficients satisfies
$$
 0.891549285189268902\ \le c_*<\ 0.891549285189268903.
$$
Dropping the two corrections gives [Chase and Lovett, Corollary 3.2](https://arxiv.org/abs/2211.11689). See also the earlier [calculus argument](../collision/README.md#2-an-event-on-which-many-points-are-rare) for the original inequality. Equality in the original inequality holds exactly when $xy=0$, $x=y=r$ or $x=y=1$. The numerical enclosure is specific to these units and this choice of correction terms.

## A supporting line for the diagonal quotient

Write $\delta=1-r$, $m(x)=x^2(1-x)(x-r)^2$ and $F(x)=h(x^2)-\phi xh(x)$. Factoring $1-x^2$ gives
$$
 F(x)=\delta xh(x)-(1-x)\big[(1+x)\log(1+x)+(1-x)\log(1-x)\big].
$$
Thus $F(0)=F(1)=0$ and in the interior
$$
 F'(x)=\delta[h(x)+x\log((1-x)/x)]+2[x\log(1+x)+(1-x)\log(1-x)].
$$
The derivative extends continuously to zero with value zero. Since $r^2=1-r$ and $(1+r)r=1$, both $F$ and $F'$ vanish at $r$. Repeated differentiation yields
$$
 F^{(7)}(x)=-\frac{48\delta}{x^5}-\frac{120\delta}{(1-x)^6}
 +\frac{48r}{(1-x)^5}+\frac{48}{(1+x)^5}+\frac{240}{(1+x)^6}<0 .
$$
Indeed $48r(1-x)<120\delta$ and the last two terms total at most $288/(1+x)^5<48\delta/x^5$ since $1+x\ge2x$ and $32\delta>6$.

For any $0<t<r$, put
$$
 q=F(t)/m(t),\qquad B=(F'(t)-m'(t)q)/m(t),\qquad A=q-Bt .
$$
We claim that $F(x)\ge m(x)(A+Bx)$ throughout $[0,1]$. Equality holds at $0,t,r,1$. If $F(x)\le m(x)(A+Bx)$ at any other $x$, set
$$
 D=\frac{m(x)(A+Bx)-F(x)}{m(x)(x-t)^2}\ge0,\quad
 U(s)=F(s)-m(s)\big[A+Bs-D(s-t)^2\big].
$$
There are five distinct zeros of $U$, namely $0,t,r,1,x$. Rolle's theorem gives four interior zeros of $U'$ strictly between consecutive zeros of $U$. In addition $U'$ vanishes at $0,t,r$, giving seven zeros in $[0,1)$. Six more applications of Rolle's theorem contradict $U^{(7)}(s)=F^{(7)}(s)-5040D<0$ in the interior. No endpoint derivative at one is required.

A single rational choice $t=0.440962734457241552$ gives
$$
 0.89154928518926890284\le q\le0.89154928518926890285,\qquad
 0\le B\le0.0000000000000000016.
$$
In particular $A+Bx\ge A\ge c$ for $x\ge0$. Conversely any admissible coefficient must be at most $q$ by taking $x=y=t$.

For the enclosures use the series for $\frac12\log((1+z)/(1-z))$ through degree $2N-1$ with upper tail $z^{2N+1}/(1-z^2)$. For $1/t,1/(1-t),1+t$ take $z=(1-t)/(1+t),\,t/(2-t),\,t/(2+t)$ and $N=35,27,19$ respectively. Bound $r$ by squaring. The [interpolation](../formal/Frankl/SevenRolle.lean), [derivative calculation](../formal/Frankl/GoldenCurve.lean), [three log enclosures](../formal/Frankl/GoldenLogs.lean) and [coefficient bounds](../formal/Frankl/GoldenRemainder.lean) are proved in Lean over the reals.

## Off the diagonal

For $K(x,y)=xh(y)+yh(x)-h(xy)$ the [Gram series](../formal/Frankl/SignalGram.lean) is
$$
 K(x,y)=\sum_{n\ge0}w_n(x-x^{n+2})(y-y^{n+2}),
 \qquad w_n=\frac1{(n+1)(n+2)}.
$$
It follows by expanding $x+(1-x)\log(1-x)=\sum w_nx^{n+2}$. The series is absolutely convergent up to the endpoints. Therefore
$$
 y^2K(x,x)-2xyK(x,y)+x^2K(y,y)
 =(xy)^2\sum_{n\ge0}w_n(x^{n+1}-y^{n+1})^2 .
$$
For $xy>0$ apply the two diagonal estimates on the left and retain the zeroth square on the right. Dividing by $2xy$ proves (1). When $xy=0$ equality is immediate. The last term of (1) may more generally be replaced by
$$
 \frac{xy}2\sum_{n\in S}w_n(x^{n+1}-y^{n+1})^2
$$
for any finite set $S$ of nonnegative integers. The equality conditions for the original inequality follow from (1).

## Averaging

Let $X,Y$ be independent copies of a variable in $[0,1]$ with finite support. Put $u=\mathbb E X$ and $m_j=\mathbb E X^j$. Then
$$
 \mathbb E h(XY)\ge\phi u\,\mathbb E h(X)
  +cu\,\mathbb E C(X)+\tfrac12(u m_3-m_2^2).
$$
The last term is $\mathbb E[XY(X-Y)^2]/4$. This estimate, (1), the equality conditions and the interval enclosing the supremum are [formalized](../formal/Frankl/GoldenPair.lean).

In the union entropy argument use the two conditional probabilities of absence given the separate input histories. Conditional entropy can increase further when only their union is retained. That additional gain can be combined with this estimate. Two estimates of the same entropy given both histories should be combined by taking their maximum. The [size calculation](range.md) needs only the original inequality and does not treat a positive correction as a numerical improvement in the size bound.
