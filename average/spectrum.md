# Possible limiting densities and intervals of sharp constants

**AI research draft without independent human peer review.** [中文证明](spectrum-zh.md) · [Lean classification](../formal/Frankl/FourLimits.lean) · [Lean infima](../formal/Frankl/PlateauValues.lean) · [Verification](verification.md#limiting-densities)

Let $P\subseteq 2^S$ be union-closed and satisfy the [internal condition](profile.md). Write $s=|S|$, $m=|P|$, $w=\sum_{X\in P}|X|$, $p=m/2^s$ and
$$
 R_L(P)=((s+L)m-2w)/2^s,\qquad G(P)=w/m-\tfrac12\log_2m
$$
with $G$ used only for $m>0$. Put $p_k=(1-4^{-k-2})/3$ for $k=0,1,\ldots$ and $g(p)=2-1/(3p)+\tfrac12\log_2(1/p)$. The [preceding proof](profile.md) gives $R_4<2/3$ when $s\ge5$.

**Theorem 1.** Along sequences with $m\to\infty$ and $R_4\to2/3$, the possible limits of $p$ are exactly
$$
 \left\{\frac5{16},\frac{21}{64},\frac{85}{256},\ldots\right\}\cup\{1/3\}
 =\{p_k:k\ge0\}\cup\{1/3\}.
$$
More precisely, for $s\ge6$ and every $k\ge0$,
$$
 \begin{aligned}
  R_4+\min(1/30,5/16-p)&<2/3,\\
  R_4+\min(2(p-p_k),p_{k+1}-p)&<2/3.
 \end{aligned}\tag{1}
$$

**Theorem 2.** Fix any integer $m_0\ge10$. Let $F(x)$ be the infimum of $G$ with $m\ge m_0$ and $p\ge x$. Then
$$
 \boxed{\begin{aligned}
 F(x)&=g(p_0) &&(10/37\le x\le p_0),\\
 F(x)&=g(p_{k+1}) &&\big((3p_k+p_{k+1})/4\le x\le p_{k+1}\big).
 \end{aligned}} \tag{2}
$$
In all these ranges the infimum is unattained. The variable $x$ is a lower threshold. Equality of the density to the threshold would give a different optimization problem.

Both proofs are formalized without external score assumptions. This removes the local hypothesis for the range through reciprocal density $37/10$ in [the previous argument](endpoint.md). The examples approaching the infima have an abundant element. The general Frankl conjecture remains open.

## 1. A bound for the binary edge profile

Write $\lambda_j=(1-4^{-j})/3$, so $\lambda_0=0$, $\lambda_{j+1}=(1+\lambda_j)/4$ and $p_k=\lambda_{k+2}$. For dyadic $z=l/2^n$ write
$$
 \phi(z)=\frac{nl-2f(l)}{2^n},\qquad
 f(l)=\sum_{r=0}^{l-1}\operatorname{popcount}(r).
$$
This is the normalized minimum edge boundary on the cube.

**Lemma.** At every $0\le z\le1/3$ of this form and every $j\ge0$, at least one inequality holds
$$
 \phi(z)\ge4z-2\lambda_j,\qquad \phi(z)\ge z+\lambda_{j+1}. \tag{3}
$$

At $j=0$ use the [corner inequality](../formal/Frankl/HalfProfile.lean) for $z\le1/4$, and $\phi(z)\ge2z$ for $z\ge1/4$. If $j\ge1$ and $z\le1/4$ the first inequality follows from $\phi(z)\ge2z$. Otherwise $t=4z-1$ lies in $[0,1/3]$ and
$$
 \phi(z)=\tfrac12+\tfrac14\phi(t).
$$
Indeed, with $n=r+2$ and $l=2^r+u$, split the bit sum at $2^r$. The first part contributes $r2^r/2$ and the rest contributes $u+f(u)$. Substitution of (3) at $j-1,t$ proves (3) at $j,z$. [Lean proof](../formal/Frankl/ThirdCorners.lean).

## 2. From the singletons to the original family

Split $P$ at a minimum shadow as in [the mean size argument](quarter.md#2-the-split-and-the-certificates). Write $A,B$ for the two faces on $V$ with the chosen bit removed and $N=2^{s-1}$. Use normalized densities $a=|A|/N$, $b=|B|/N$, $h=|\uparrow B|/N$, $y=|I_V(B)|/N$ and $x_A=|I_V(A)|/N$ for the two largest increasing parts. Let $T=(2w(B)-(s-1)|B|)/N$ and $S_B(u)=ub-T$. We have
$$
 2R_L(P)=R_{L+1}(A)+S_B(L-1),\quad
 2p=a+b,\quad 2b\le h+y,\quad y\ge hx_A .
$$
Here $a,h\le1/3$ and $x_A\ge2a-7/15$ by the [increasing part estimate](inside.md).

Use the [level argument](endpoint.md#1-an-upper-score-at-115) with no transfer credit. On heights up to $1/2$ use the boundary lower bound twice the density. Above $1/2$ the entire level consists exactly of the singleton classes and has density $y$. Use the full bound $\phi(y)$ there. The integral of the level densities is $b$ and the normalized omission cost is at most $(h-y)/2$. Thus
$$
 T\ge 2b-y+\tfrac12\phi(y)-\tfrac12(h-y).
$$
By (3), at least one of the following holds
$$
 S_B(3)\le h-y+\lambda_j,\qquad S_B(2)\le(h-\lambda_{j+1})/2. \tag{4}
$$
In the first case $S_B(5)\le2h+\lambda_j$. Since $R_4(A)<2/3$, the two branches give respectively
$$
 \begin{aligned}
 2R_6(P)&<2/3+3a+2h+\lambda_j\le7/3+\lambda_j,\\
 2R_3(P)&<2/3+(h-\lambda_{j+1})/2\le5/6-\lambda_{j+1}/2 .
 \end{aligned}
$$
Use $R_6=R_4+2p$ and $R_3=R_4-p$ to get
$$
 R_4+\min\{2(p-\lambda_{j+1}),\lambda_{j+2}-p\}<2/3 .
$$
Taking $j=k+1$ gives the second part of (1). [Upper face](../formal/Frankl/TopInterval.lean) · [Original family](../formal/Frankl/GapSpectrum.lean).

For $j=0$, strengthen the first branch. Since $y\ge h(2a-7/15)$ and $(1-3h)(4/5-2a)\ge0$, we have $3y\ge2a+h-4/5$. Consequently $a+h-y\le3/5$. This branch gives
$$
 2R_4(P)<2/3+a+h-y\le2/3+3/5 .
$$
The other gives $R_4+5/16-p<2/3$ as before. This proves the first part of (1). [Lean proof](../formal/Frankl/FirstCorner.lean).

Now $p\le1/3$. The inequalities exclude a limit below $5/16$ or strictly inside any gap between successive $p_k$. Conversely the [families at exact density $p_k$](profile.md#3-counts-and-filling) have $G\to g(p_k)$ and therefore $R_4\to2/3$, by
$$
 2(G-g(p))=(2/3-R_4)/p . \tag{5}
$$
Choose a diagonal sequence to obtain $1/3$ as well. This proves Theorem 1.

## 3. The logarithmic comparison

Suppose $0<p\le q$ and $R_4+\rho(q-p)<2/3$. By (5),
$$
 2(G-g(q))>
 \log_2(q/p)-\frac{(2/3-\rho q)(q-p)}{pq}.
$$
The right side is nonnegative when $0\le2/3-\rho q$ and $p\ge(7/10)(2/3-\rho q)$, since $\ln(q/p)\ge1-p/q$ and $\ln2<7/10$.

First let $q=p_0$, $p\in[10/37,q]$. Use (3)–(4) at $j=0$ before strengthening the first branch. Both $2(p-1/4)$ and $q-p$ are at least $(9/10)(q-p)$. The comparison applies with $\rho=9/10$ since $(7/10)(2/3-9q/10)=259/960<10/37$.

Next let $q=p_{k+1}$ and $(3p_k+q)/4\le p\le q$. Both terms inside the second minimum of (1) are at least $2(q-p)/3$. The comparison applies with $\rho=2/3$ since $q=(1+p_k)/4$ and $p_k\ge5/16$. This proves $G>g(q)$ in both cases. For $p\ge q$ the same strict inequality follows from the [original lower bound](profile.md#1-a-strict-lower-bound). Ten rows guarantee $s\ge6$. The examples at $q$ prove (2) for any fixed additional lower bound on $m$. [Formal calculation](../formal/Frankl/GapPlateau.lean).
