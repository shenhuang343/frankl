# Generator classes and a low-average case of Frankl's conjecture

**AI research draft without independent human peer review.** [中文证明](classes-zh.md) · [Lean theorem](../formal/Frankl/ClassCriterion.lean) · [Sharp local bound](../formal/Frankl/ThirdSharp.lean) · [Verification](verification.md#generator-classes)

The [minimum-shadow proof](minimum.md) gives a later $7/5$ criterion with the mean taken over nonempty rows.

Let $\mathcal F$ be a finite union-closed family of distinct finite sets, including at least one nonempty set. Call its members rows. Write $m=|\mathcal F|$ and $w(\mathcal F)=\sum_{X\in\mathcal F}|X|$. All logarithms are binary, with $0\log0=0$. Set
$$
 c=2\log(3/2)=1.1699250014\ldots,\qquad
 d=13-\tfrac{15}{2}\log 3=1.1127812445\ldots .
$$

**Theorem 1.** If
$$
 \frac{w(\mathcal F)}m\le\frac12\log m+c+\frac d m ,
 \tag{1}
$$
some point occurs in at least half the rows. This holds for all numbers of rows and points. One may adjoin the empty set before testing. For $m\ge5$, (1) is equivalent to
$$
 2^{2w(\mathcal F)+4m}\le 2^{26}m^m3^{4m-15}.
 \tag{2}
$$

The [two-line proof](lines.md) gave the constant $53/48$. Section 6 there showed that its specified recurrence permits at most $281/252=1.115079\ldots$, even with a unit of slack at each step. We obtain a larger increment by estimating the total size on the upper face via the sizes of the generator classes. The general conjecture remains open.

## 1. Up-closure density at most one third

Let $P\subseteq 2^V$ be nonempty and union-closed, $n=|V|, b=|P|$. Put
$$
 D=\uparrow P=\{Y\subseteq V:\exists X\in P,\ X\subseteq Y\},\qquad h=|D|.
$$
Let $F(j)$ be the number of ones in the binary expansions of $0,\ldots,j-1$. Suppose $k\ge0$ satisfies
$$
 2F(j)+kj\le nj\qquad(1\le j\le h).
 \tag{3}
$$
Then for every $q>0$ with $qh\le b2^n$,
$$
 2w(P)\ge b(\log q+k). \tag{4}
$$
In particular $k=2$ works whenever $3h\le2^n$, by the [binary edge bounds](../stability/README.md#3-binary-edge-counts) or [StopProfile](../formal/Frankl/StopProfile.lean).

**Theorem 2.** Over all such nonempty union-closed families with $3h\le2^n$,
$$
 \inf\left(\frac{w(P)}b-\frac12\log b\right)=1+\frac12\log3 .
 \tag{5}
$$
Each individual family has a strictly larger gap. Sharpness here refers to the up-closure hypothesis. The optimal global bound in (1) remains unknown.

## 2. Level sets of the generator weights

Take complements in $V$ to get an intersection-closed family $A$. Its down-closure $K=\{y:\exists X\in A,\ y\subseteq X\}$ has size $h$. For $y\in K$ let $x(y)$ be the intersection of the members of $A$ containing $y$. Put
$$
 G_X=\{y\in K:x(y)=X\},\qquad J_X=|G_X|,\qquad v(y)=1/J_{x(y)} ,
$$
and put $v=0$ off $K$. Each class contains $X$ itself and has total weight one.

The weight is decreasing under inclusion. If $X\subseteq Z$ lie in $A$, then $y\mapsto y\cup(Z\setminus X)$ injects $G_X$ into $G_Z$. The new set lies in $Z$ and its closure contains $X$ and $Z\setminus X$. Intersecting with $X$ recovers the original generator. The assertion follows by monotonicity of the closure.

Each positive level $H_t=\{y:v(y)\ge t\}$ is a downset with at most $h$ members. Any $j$ vertices induce at most $F(j)$ internal cube edges, for example by the [profile inequality](../formal/Frankl/Profile.lean) and induction on dimension. The total size of a downset equals its number of internal edges. Hence by (3)
$$
 \sum_{y\in H_t}(n-2|y|)\ge k|H_t|.
$$
Integrating in $t>0$, a finite sum over steps, gives
$$
 \sum_{y\in K}v(y)(n-2|y|)\ge kb.
$$

For $y\in G_X$ the omissions $X\setminus y$ also form a downset, since increasing $y$ inside $X$ preserves its closure. Thus $\sum_{y\in G_X}|X\setminus y|\le F(J_X)$. Summing by classes and using $n-2|X|=2|V\setminus X|-n$ gives
$$
 (n+k)b\le 2w(P)+\sum_{X\in A}\frac{2F(J_X)}{J_X}.
 \tag{6}
$$
This uses the class counts and level-set argument of [Aguilera, Section 7.3](https://hexagonmath.org/pdf/2612.08211v1) and [Long, version 2, Proposition 6](https://hexagonmath.org/pdf/2612.08301v2). Here the untruncated weights suffice. We have derived the version for a general $P$ directly.

Now $2F(j)\le j\log j$. Since $\sum_X J_X=h$, concavity of the logarithm bounds the sum in (6) by $b\log(h/b)$. Use $h/b\le 2^n/q$ to get (4). Taking $q=3b,k=2$ proves the lower bound in (5). Equality would give $2^{2w(P)}=(12b)^b$, impossible by divisibility by 3.

## 3. Approaching the infimum

Start with the empty family in dimension zero. Add two coordinates, putting the old rows in face $10$ and the whole old cube in face $11$, leaving the other two faces empty. The new family is increasing, hence union-closed with $h=b$ at each stage. For old dimension $n$, the new size is $b+2^n$ and the new total weight is
$$
 w(P)+b+(n/2+2)2^n .
$$
Induction gives $3b+1=2^n$ and $2w(P)=(n+2)b$ in dimension $n=2t$. For $t\ge1$ the difference from the limiting value in (5) is $\tfrac12\log(1+1/(3b))$, tending to zero. These [examples](../formal/Frankl/ThirdModel.lean) have abundant points.

## 4. Application to internal rows

Call a family with every frequency strictly below one half a strict counterexample. For nonempty finite $S$ and $i\in S$, put
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
Every strict counterexample satisfies
$$
 \text{for every nonempty }S,\quad \exists i\in S,\quad 6|U_i(S)|<2^{|S|}.
 \tag{7}
$$
Otherwise group the rows according to their parts outside a violating $S$. The traces of each group on $S$ form a union-closed family stable under unions with the internal rows. The [local rank inequality](../rows/boolean.md) gives average trace size at least $|S|/2$ in each group. Summing contradicts strict failure.

We show that for any union-closed $\mathcal F$ satisfying (7), each internal family $R=\mathcal F\cap2^S$ with $m=|R|\ge3$ satisfies
$$
 w(R)\ge G(m),\qquad G(x)=\tfrac12 x\log x+cx+d.
 \tag{8}
$$
Induct on $|S|$. By (7) each nonempty row has size at least three and two distinct nonempty rows have union of size at least four. Hence $w(R)\ge3m-2$. This covers $m=3,4$ since $G(3)=7$ and $G(4)=9+\tfrac12\log3<10$.

For $m\ge5$ choose $i$ by (7), let $V=S\setminus\{i\}$, and split into $A=\mathcal F\cap 2^V$ and $B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}$. Put $a=|A|,b=|B|$. When $b=0$ apply induction. Otherwise $B$ is union-closed and stable under unions with $A$. By the [union image inequality](README.md#1-size-of-a-family-of-unions) and (7),
$$
 a|\uparrow B|\le b2^{|V|},\qquad 3|\uparrow B|<2^{|V|}.
$$
Set $q=\max(a,3b)$. By (4),
$$
 w(B)+b\ge b(2+\tfrac12\log q). \tag{9}
$$
Write $J(x)=x\log x$. By convexity first shift the starting point of the increment to $q$, then use the chord on $[q,4q/3]$ to get
$$
 J(a+b)-J(a)\le J(q+b)-J(q)\le b\log q+4b\log(4/3).
$$
Subtracting half this bound from (9) leaves at least $cb$. For $a\ge3$ we get $w(R)=w(A)+w(B)+b\ge G(a)+G(m)-G(a)$.

For $a\le2$ we have $w(A)\ge J(a)/2+2(a-1)$. Use $J(m)-J(a)-J(b)\le m$ and the weaker form $w(B)+b\ge J(b)/2+8b/3$ of (9). Thus
$$
 w(R)-J(m)/2\ge2(a-1)+8b/3-m/2\ge6m/5+9/8\ge cm+d.
$$
The middle comparison uses $a\le2,m\ge5$ and the last uses $19/12\le\log 3\le8/5$. This proves (8).

A strict counterexample has at least five rows. Otherwise each degree is at most one, so every nonempty row coincides with the top and gives an abundant point. Apply (8) to the full family. Equality would imply equality in (2), impossible by divisibility by 3. Thus (1) gives an abundant point. Adjoining the empty set preserves both union closure and strict failure.

## 5. Integer increments

For $j\le2^n$ one has the quadratic bound
$$
 nj-2F(j)\ge2j(1-j/2^n).
$$
Use symmetry under $j\leftrightarrow2^n-j$ to reduce to $j\le2^{n-1}$. There the same inequality one dimension lower suffices. The zero-dimensional case is immediate. Consequently for all integers $r\ge0$ and $1\le j\le2^n$,
$$
 \frac{2F(j)}j\le n-r-1+\frac{2^r j}{2^n}.
$$
For $r=0$ the quadratic bound suffices. When increasing $r$ to $r+1$, the right side increases weakly if $2^r j\ge2^n$. Otherwise $r\le n$ and the quadratic bound at dimension $n-r$ gives the result.

Substitution into (6) gives $2w(P)\ge(k+r+1)b-2^rh/2^n$. For the upper face in Section 4 we obtain
$$
 w(B)+b\ge\frac b2\left(r+5-\frac{2^r}q\right),
 \qquad r=\lceil\log q\rceil .
 \tag{10}
$$
One may take the maximum of this and the [previous cost](lines.md) at each split. The [integer recurrence](cone.md#7-keeping-integer-rounding) starts at $0,0,3,7,10$, rounds each increment up and takes the minimum over splits. The table gives necessary lower bounds on total size in a strict counterexample.

| Rows | Earlier recurrence | Formula (1) | Recurrence with (10) | Both costs |
|---:|---:|---:|---:|---:|
| 64 | 268 | 268 | 273 | 273 |
| 128 | 598 | 599 | 607 | 608 |
| 731 | 4,326 | 4,334 | 4,360 | 4,360 |
| 1,024 | 6,270 | 6,320 | 6,358 | 6,358 |

**Scope.** Lean proves Theorem 1, the local infimum, the internal induction and (10). The formal versions of (3) and (4) take natural $k$ and positive integer $q$, covering the application. The recurrence table uses a written argument and separate computations. See the [verification record](verification.md#generator-classes).
