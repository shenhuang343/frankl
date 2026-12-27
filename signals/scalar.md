# The exact coefficient for a two-term entropy comparison

[Application](README.md) · [中文](scalar-zh.md) · [Reproduction](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

Let $h(x)=-x\ln x-(1-x)\ln(1-x)$ with $0\ln0=0$. Write

$$
 A(x,y)=xh(y)+yh(x)-h(xy),\qquad D(x)=A(x,x).
$$

Let $t$ be the root in $(0,1)$ of $t\ln(1+t)+(1-t)\ln(1-t)=0$. Define

$$
 d=\frac{(1-t)\ln(1+t)}{\ln2},\quad
 c=\frac2{1+d},\quad k=\frac{1/2-t^2}{t^2(1-t)^2},
 \quad R(x,y)=xy[1+k(1-x)(1-y)],\quad g(x)=R(x,x).
$$

**Theorem.** For every $x,y\in[0,1]$ one has $D(x)\ge0$ and

$$
 \boxed{A(x,y)\le\sqrt{D(x)D(y)}\le d\,h(R(x,y)).} \tag{6}
$$

Here $0.234229480066404406\le d\le0.234229480066404408$. Thus the pointwise product scheme of [Jiang, Sections 3–4](https://arxiv.org/abs/2609.08291) attains its endpoint $1-1/c=(1-d)/2$. We use the sign kernel from [Costa and Sadhu, Section 6](https://arxiv.org/abs/2610.02295), with its parameter set by $g(t)=1/2$. The argument reduces the independent defect to its diagonal by a series of products, then proves a one-variable inequality with a double contact at $t$.

## 1. A sum of products

The power series of the logarithm gives

$$
 J(x)=x+(1-x)\ln(1-x)=\sum_{j\ge1}\frac{x^{j+1}}{j(j+1)}.
$$

This also holds at $1$ by telescoping. Direct expansion gives

$$
 A(x,y)=xy-xJ(y)-yJ(x)+J(xy)
 =\sum_{j\ge1}\frac{(x-x^{j+1})(y-y^{j+1})}{j(j+1)}.
$$

The first inequality in (6) now follows from Cauchy–Schwarz, including both endpoints. See [SignalGram](../formal/Frankl/SignalGram.lean).

## 2. The diagonal

One has

$$
 D(x)=(1-x)\big[(1+x)\ln(1+x)+(1-x)\ln(1-x)\big],
 \quad D'(x)=-2[x\ln(1+x)+(1-x)\ln(1-x)].
$$

As in Jiang's computation, $D'>0$ on $(0,1/2]$ by $\ln(1+x)<x$ and $-\ln(1-x)>x$. On $[1/2,1)$,

$$
 D''(x)=2\left(\frac1{1+x}-\ln\frac{1+x}{1-x}\right)<0.
$$

Since $D'(1-)=-2\ln2$, the root $t$ exists and is unique. The stationary equation gives $D(t)=(1-t)\ln(1+t)$. The rational enclosures in [SignalRoot](../formal/Frankl/SignalRoot.lean) place $t$ between $0.690907738725407754$ and $0.690907738725407755$, and give $0<k<1/2$ and the stated bounds for $d$. They use the positive series for $\ln((1+v)/(1-v))$, with an upper geometric tail, on $2$, $2/(1+x)$ and $4(1-x)$ via $v=(z-1)/(z+1)$.

Set $f(x)=d\,h(g(x))-D(x)$. We will show $f^{(5)}(x)<0$ throughout $(0,1)$. This sign suffices because

$$
 f(0)=f'(0+)=f(t)=f'(t)=f(1)=0 .
$$

Indeed $g(t)=1/2$ and $h'(1/2)=0$. At zero the first derivative extends continuously since $g'(x)=O(x)$ and $\ln g(x)=2\ln x+O(1)$. For $0<x<1$, $x\ne t$, subtract $\lambda z^2(z-t)^2(z-1)$ from $f(z)$, choosing $\lambda$ to make the difference zero at $x$. The four distinct zeros give three first-derivative zeros strictly between consecutive zeros. Together with $0,t$ these give five distinct first-derivative zeros. Four more applications of Rolle give $120\lambda=f^{(5)}(\xi)<0$ at an interior point. Hence $f(x)>0$. No derivative at $1$ is required. The full argument is in [SignalRolle](../formal/Frankl/SignalRolle.lean), [SignalChain](../formal/Frankl/SignalChain.lean) and [SignalDiagonal](../formal/Frankl/SignalDiagonal.lean).

### A finite sign certificate

Use $z=g(x)$, $y=1-z$ and $p,q,r,s=g',g'',g''',g''''$ in that order. Define

$$
 \begin{aligned}
 C={}&(5ps+10qr)(z+y)(zy)^3\\
     &-(10p^2r+15pq^2)(y^2-z^2)(zy)^2\\
     &+20p^3q(y^3+z^3)zy-6p^5(y^4-z^4).
 \end{aligned}
$$

Differentiating five times gives $(h\circ g)^{(5)}=-C/(zy)^4$ and

$$
 D^{(5)}=-\frac{12}{(1+x)^4}-\frac4{(1+x)^3}-\frac4{(1-x)^3}<0.
$$

For $0<x<1,\ 0\le k<1/2$ the following polynomial after clearing denominators is positive,

$$
 T=23(1+x)^4 C -100\left(12+4(1+x)+4\frac{(1+x)^4}{(1-x)^3}\right)(zy)^4>0.
$$

Here are exact instructions for checking the expansion. Put $a=x/(1-x)$, $b=k/(1-2k)$, $w=1+a$, $v=1+2b$. Compute $w^{35}v^9 T$ by the same formula for $C$ with arguments

$$
 Z=a^2(w^2v+b),\quad Y=w^4v-Z,\quad
 P=2a[w^2v+b(1-a)],\quad Q=2[w^2v+b(w^2-6a)],\quad
 R_3=12b(a-1),\quad R_4=24b .
$$

In these variables the expression is

$$
 23(w+a)^4 C(Z,Y,P,Q,R_3,R_4)
 -100w^2v[12w+4(w+a)+4(w+a)^4]\,(ZY)^4 .
$$

Its 310 nonzero coefficients are positive, one for each $a^i b^j$ with $5\le i\le35$, $0\le j\le9$. The smallest is $184$. [SignalSign](../formal/Frankl/SignalSign.lean) gives the table and proves the polynomial identity and sign. [SignalFifth](../formal/Frankl/SignalFifth.lean) verifies the change of variables and the deduction. An [alternative check](check.py) differentiates products of polynomials and logarithms recursively and uses a different positive denominator.

Thus $(23/100)(h\circ g)^{(5)}<D^{(5)}<0$. Since $d>23/100$, this proves $f^{(5)}<0$. We have shown $D(x)\le d\,h(g(x))$.

## 3. From the diagonal to the whole square

We include the calculus for the sign kernel to specify the range of validity. The log-derivative argument follows [Costa and Sadhu, Lemmas 4.1 and 6.1](https://arxiv.org/abs/2610.02295). It works here for every $0\le k\le1/2$.

Set $\Lambda=\ln h$. For $0<u<1$,

$$
 \Lambda''(u)<0,\qquad \Lambda''(u)+\frac{\Lambda'(u)}{u(1-u)}<0.
$$

For the second inequality set $\ell=h'(u)=\ln((1-u)/u)$. Clearing positive factors, it is enough to prove $N=h(u)(1-\ell)+u(1-u)\ell^2>0$. This is immediate for $\ell\le1$. For $\ell>1$ use $h(u)=u\ell-\ln(1-u)$ and $-\ln(1-u)\le u/(1-u)$. They give

$$
 (1-u)N\ge u[1-u\ell(\ell+1)+u^2\ell^2]>0 .
$$

Indeed $1/u=1+e^\ell>\ell(\ell+1)$ by the cubic Taylor lower bound, since $2-\ell^2/2+\ell^3/6=((\ell-2)^2(\ell+1)+8)/6$.

On the open square $0<R<1$, $R_x,R_y>0$. The identity

$$
 R R_{xy}=R_xR_y+kx^2y^2
$$

implies $R_{xy}\ge0$. Also $R_x/y\ge1-kx(1-y)$ and $R_y/x\ge1-ky(1-x)$. The product of these last lower bounds is at least $1-k\ge k$, since $x(1-y)+y(1-x)\le1$. Consequently $R R_xR_y\ge kx^2y^2$ and $R(1-R)R_{xy}\le R_x R_y$.

Thus $\partial_{xy}\Lambda(R)=\Lambda''(R)R_xR_y+\Lambda'(R)R_{xy}<0$, using the second log-derivative bound when $\Lambda'>0$ and the first otherwise. Apply this on the square with opposite corners $(x,x),(y,y)$. Symmetry gives $2\ln h(R(x,y))\ge\ln h(g(x))+\ln h(g(y))$. Exponentiate and extend by continuity to the boundary. This and the diagonal bound prove (6). See [SignalLog](../formal/Frankl/SignalLog.lean) and [SignalKernel](../formal/Frankl/SignalKernel.lean).

## 4. Optimality within this product argument

Suppose $0\le a\le1$, $u(1)=0$, $u(x)^2\le\ln2$ and

$$
 a h(xy)+(1-a)u(x)u(y)\ge \frac{c'}2[xh(y)+yh(x)]
$$

for all $x,y$. At $(1,t)$ we have $a\ge c'/2$. At $(t,t)$ the left side is at most $(c'/2)h(t^2)+(1-c'/2)\ln2$, hence $c'\le2/(1+d)$. This is Jiang's obstruction. Equality in the bound for $c'$ is feasible by (6) with $a=1/(1+d)$ and $u=\sqrt{D/d}$. The proof of optimality is also checked in [SignalSharp](../formal/Frankl/SignalSharp.lean).
