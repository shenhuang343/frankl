# A bound on average size from two downsets

[中文](lines-zh.md) · [Binary boundary](../formal/Frankl/Tent.lean) · [Score bound](../formal/Frankl/Envelope.lean) · [Nine applications](../formal/Frankl/SectionCaps.lean)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## 1. One intersection-closed section

Let $\mathcal A\subseteq2^I$ be intersection-closed, with $d=|I|$. All densities use uniform measure $\mu$ on the whole cube. Put $H=\downarrow\mathcal A$. For $y\in H$ its closure $X(y)$ is the intersection of all rows containing $y$. Write $G_X=\{y:X(y)=X\}$ and $j_X=|G_X|$. Each row generates itself, so $H_1=\{y\in H:j_{X(y)}=1\}$ consists of exactly those rows generated only by themselves.

Suppose $\mu H\le h$ and $\mu H_1\le b$. Define

$$
 S_{\mathcal A}(q)=2^{-d}\sum_{X\in\mathcal A}(q+2|X|-d),\qquad
 M(q,c)=\sup_{0\le z\le c}\{qz-\phi(z)\}
$$

where the supremum ranges over dyadic $z$. Here $f(k)$ is the total number of binary ones in $0,\ldots,k-1$, and $\phi(k/2^D)=(Dk-2f(k))/2^D$. This is well defined since $f(2k)=2f(k)+k$. The [rank sum bound](../formal/Frankl/Fibre.lean) for downsets gives $\sum_{y\in\mathcal L}|y|\le f(|\mathcal L|)$, so every downset $\mathcal L$ of density at most $c$ satisfies $S_{\mathcal L}(q)\le M(q,c)$.

**Lemma.** For every real $a$,

$$
 \boxed{S_{\mathcal A}(a)\le \tfrac12\big(h+M(a,h)+M(a-1,b)\big).} \tag{1}
$$

In particular, if $a\ge3$ and $0\le b,h\le1/3$,

$$
 \boxed{S_{\mathcal A}(a)\le \tfrac12\big((a-1)h+(a-3)b\big).} \tag{2}
$$

Setting $b=h$ recovers $(a-2)h$. Fewer rows with a unique generator give a further deduction of $(a-3)(h-b)/2$.

**Proof.** If $X\subseteq Z$ are rows, adjoining $Z\setminus X$ sends $G_X$ into $G_Z$. Indeed, the closure contains both $X$ and $Z\setminus X$ and is contained in $Z$. Intersecting with $X$ recovers the input. Hence $j_X\le j_Z$, so in particular $H_1$ is a downset.

In a class $G_X$ of size $j$ the omissions $X\setminus y$ form a downset of size $j$, since every set between $y$ and $X$ has the same closure. Thus

$$
 4\sum_{y\in G_X}|X\setminus y|\le 4f(j)\le j^2.
$$

For the last inequality the vertices numbered $0$ to $j-1$ in a binary cube induce $f(j)$ edges. Parity of the number of ones gives a bipartition, so there are at most $j^2/4$ edges.

Write $r_q(y)=q+2|y|-d$ and $w_X=\min(1/2,1/j_X)$. For $j\ge2$ the omission bound gives

$$
 r_a(X)\le j/2+w_X\sum_{y\in G_X}r_a(y).
$$

For $j=1$, adding $r_{a-1}(X)/2$ to the right gives equality. Upon summation the first term contributes $|H|/2$ and the adjustment contributes $2^{d-1}S_{H_1}(a-1)$. The remaining sum equals

$$
 \sum_X w_X\sum_{y\in G_X}r_a(y)
  =\int_0^{1/2}\sum_{X:w_X\ge t}\;\sum_{y\in G_X}r_a(y)\,dt.
$$

The generators at each height form a downset in $H$ by monotonicity of closure and class size. Thus the integrand is at most $2^d M(a,h)$. This finite step sum is valid for signed scores and proves (1). Section 2 gives $\phi(z)\ge2z$ on $[0,1/3]$. Hence $M(q,c)\le(q-2)c$ for $q\ge2$ and $c\le1/3$, proving (2). The empty family also satisfies both bounds.

## 2. The boundary near one quarter

Splitting at the leading bit and complementing bits gives

$$
 \phi(1-z)=\phi(z),\qquad \phi(z)=z+\tfrac12\phi(2z)\quad(0\le z\le1/2).
$$

Induction on the dyadic denominator gives $\phi(z)\ge2z$ for $z\le1/3$ and $\phi(z)\ge z$ for $z\le2/3$ simultaneously. For the first bound, double the argument and use the second bound. The second follows immediately up to $1/2$. For $1/2\le z\le2/3$ use $\phi(z)=1-z+\phi(2z-1)/2$ and $2z-1\le1/3$.

We claim $\phi(w)\ge8w/3$ for $0\le w\le1/5$. Since $\phi(w)=2w+\phi(4w)/4$, it suffices to prove $\phi(t)\ge2t/3$ at $t=4w\le4/5$. For $t\le2/3$ this follows from the previous paragraph. For $2/3\le t\le3/4$ use $2(1-t)\ge2t/3$. Otherwise put $u=1-t\in[1/5,1/4]$. Then

$$
 \phi(t)=2u+\tfrac14\phi(1-4u)
   \ge2u+\tfrac23(1-4u)=2t/3.
$$

Here $1-4u\in[0,1/5]$ has smaller dyadic denominator, so induction applies. The case $w=0$ is immediate. Also $\phi(w)=2w+\phi(4w)/4\ge4w$ for $0\le w\le1/12$.

For $1/4\le z\le3/10$ use $\phi(z)=1/2+\phi(4z-1)/4$ to obtain

$$
 \begin{aligned}
 \phi(z)&\ge 1/2+(8/3)(z-1/4) &&(1/4\le z\le3/10),\\
 \phi(z)&\ge 1/2+4(z-1/4) &&(1/4\le z\le27/100).
 \end{aligned}
$$

Taking endpoints on the affine pieces and using $2z$ up to $1/4$ yields

$$
 \begin{aligned}
 M(q,3/10)&\le \max(0,(q-2)/4,3q/10-19/30),\\
 M(q,27/100)&\le \max(0,(q-2)/4,27q/100-29/50).
 \end{aligned}
$$

## 3. Nine rational bounds

We use the [section numbering](../projection/README.md) with $a=s-21/8$. Both $h$ and $b$ are upper bounds. No extra restriction is needed when $b=h$. The two bounds on $M$ can be used without simultaneous attainment.

| Lean suffix | $s$ | $h$ | $b$ | $M(a,h)$ | $M(a-1,b)$ | Upper bound on $S_{\mathcal A}(a)$ |
|---|---:|---:|---:|---:|---:|---:|
| D63 | 6 | 3/10 | 3/10 | 91/240 | 3/32 | **371/960** |
| D72 | 7 | 27/100 | 27/100 | 481/800 | 11/32 | **243/400** |
| D73 | 7 | 3/10 | 3/10 | 163/240 | 91/240 | **163/240** |
| D82 | 8 | 27/100 | 27/100 | 697/800 | 481/800 | **697/800** |
| D83 | 8 | 3/10 | 3/10 | 47/48 | 163/240 | **47/48** |
| D6B | 6 | 1/3 | 3/10 | 11/24 | 3/32 | **85/192** |
| D7B | 7 | 1/3 | 1/4 | 19/24 | 11/32 | **47/64** |
| D7C | 7 | 3/10 | 1/4 | 163/240 | 11/32 | **127/192** |
| D7D | 7 | 1/3 | 3/10 | 19/24 | 91/240 | **361/480** |

The nine [`section_` theorems](../formal/Frankl/SectionCaps.lean) start from actual finite set families and conclude the stated rational bounds times $2^d$. The `score_envelope` theorem takes pointwise `LineBound` witnesses in place of suprema. `Closed.large_parameter` is (2). These local estimates are independent of numerical optimization and of Long's and Dumitru's manuscripts. The global ordering, induction and certificates for other sections require separate arguments.
