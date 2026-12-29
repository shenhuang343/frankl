# How many rows have all their supersets?

**AI research draft without independent human peer review.** [中文证明](inside-zh.md) · [Lean bound](../formal/Frankl/InsideBound.lean) · [Lean sharpness](../formal/Frankl/InsideSharp.lean) · [Checks](verification.md#largest-increasing-subfamily)

The [mean size proof](sharp.md) attains the six-row limit below and classifies every equality case.

Let $P\subseteq 2^S$ be union-closed. For each nonempty $W\subseteq S$ require
$$
 6\min_{i\in W}|\{Y\subseteq W:\exists X\in P,\ i\in X\subseteq Y\}|<2^{|W|}. \tag{1}
$$
This is the [internal condition](levels.md#1-splitting-at-a-minimum-shadow) used in the mean size proof. Every strict failure of Frankl's conjecture satisfies it. It passes to subfamilies. Define
$$
 I_S(P)=\{X\subseteq S:\text{every }Y\text{ with }X\subseteq Y\subseteq S\text{ belongs to }P\}.
$$
This is the largest increasing subfamily of $P$. Equivalently it consists of the rows which are alone in their class when each point above a row is assigned to its largest subrow in $P$.

**Theorem.** Write $s=|S|\ge3$, $a=|P|$, $x=|I_S(P)|$. Then
$$
 2a-x\le\tfrac7{15}\,2^s,\qquad a-x\le\tfrac15\,2^s. \tag{2}
$$
The supremum of $(2a-x)/2^s$ is $7/15$ even if $a$ must exceed an arbitrarily large fixed cutoff. We prove sharpness for the first bound. For example, along any sequence satisfying (1) with densities tending to $1/3$, the limiting lower bound on $x/2^s$ is $1/5$, and that is attainable as a limit.

## 1. How the two faces interact

Choose $i$ witnessing (1) on $S$. On $V=S\setminus\{i\}$ take the lower face $A$ and the upper face $B$ with $i$ stripped off. Both are union-closed. Unions of rows from $A$ and $B$ belong to $B$. Use the abbreviations
$$
 N=2^{|V|},\quad H=\uparrow B,\quad
 p=|A|/N,\quad b=|B|/N,\quad d=|H|/N,\quad
 u=|I_V(A)|/N,\quad y=|I_V(B)|/N.
$$
Here $\uparrow B$ denotes all supersets in $V$ of members of $B$. Then $b\le d<1/3$, and
$$
 I_V(A)\cap H=I_V(A)\cap I_V(B).
$$
Indeed all supersets within $V$ of a point in the left side are in $A$ and contain a row of $B$. Taking the union gives membership in $B$. Put $z=|I_V(A)\cap H|/N$. Since both families in this intersection are increasing, Harris's inequality gives $z\ge ud$. Equivalently apply the [union image inequality](README.md#1-size-of-a-family-of-unions) to $I_V(A)$ and $B$, with image contained in $I_V(A)\cap H$. The two faces of $I_S(P)$ are exactly this intersection and $I_V(B)$. Thus
$$
 2a/2^s=p+b,\qquad 2x/2^s=z+y,\qquad ud\le z\le y. \tag{3}
$$

We also have $2b\le d+y$. Every $X\in B\setminus I_V(B)$ has a missing immediate superset $X\cup\{j\}$, since otherwise union closure gives all supersets. Its largest subrow in $B$ is $X$, since any subrow containing $j$ would produce the missing set by union with $X$. Choosing one such missing point per row therefore injects $B\setminus I_V(B)$ into $H\setminus B$. This proves the bound and the class interpretation.

## 2. Induction

Include $3a\le 2^s$ in the induction. In dimension three, (1) on any nonempty row forces its size to be at least three. Only the empty and full rows are possible. When both occur the full row contributes to $x$. This proves all three bounds. In higher dimensions $p\le1/3$ by induction and $b\le1/3$, giving the count bound. Set $\alpha=a/2^s$ and $\xi=x/2^s$. From (3) and $2b\le d+y$,
$$
\begin{aligned}
 2\alpha-\xi &\le p+\tfrac12 d(1-u)
 \le \tfrac23p+\tfrac16(2p-u)+\tfrac16 \le \tfrac7{15},\\
 \alpha-\xi &\le \tfrac12 p+\tfrac14 d(1-3u)
 \le \tfrac14(2p-u)+\tfrac1{12}\le \tfrac15.
\end{aligned}
$$
Here $u\le p\le1/3$ and $2p-u\le7/15$ by induction. In particular the projection $y\ge d\max(0,2p-7/15)$ holds whenever $|V|\ge3$.

## 3. Approaching the first bound

Start with an empty family and keep the empty row absent. At each step add a block of $2t$ fresh bits and a distinguished new point $i$. On the block take the increasing family $Q$ of the last $(4^t-1)/3$ binary numbers. Its density is $d=(1-4^{-t})/3$.

* On the face missing $i$ take the old family with the block coordinates free.
* On the other face take $Q$ with the old coordinates free.

The result is union-closed by the increasing property of the second face. Freeing new coordinates in the first face preserves (1). On a subground meeting the old ground use a witness on its old part. The shadow and the cube size acquire the same factor. Else there are no internal rows, since the empty row was absent. On subgrounds containing $i$, use $i$ itself. Its shadow density on the full ground is $d/2<1/6$, and shadow density cannot increase on restriction, by doubling each shadow point for each additional bit.

By independence on disjoint blocks, (3) sends $(\alpha,\xi)$ to
$$
 \left(\frac{\alpha+d}2,\frac{d(1+\xi)}2\right).
$$
After $k$ steps the densities are $d(1-2^{-k})$ and $d(1-(d/2)^k)/(2-d)$. Taking $t=k\to\infty$ gives $1/3$ and $1/5$. The number of rows tends to infinity. The last distinguished point occurs in more than half the rows since the upper density $d$ exceeds the previous density. These families show sharpness under (1) and have an abundant element.

## 4. A separate obstruction at six rows

Write strings for subsets of five points. The family
$$
 \varnothing,\quad 134,\quad 234,\quad 1234,\quad 125,\quad 12345
$$
is union-closed. Delete points $5,1,2$ in order, passing to rows avoiding each selected point. The three shadow sizes are $4,2,1$ in cubes of sizes $32,16,8$. Only the empty row remains. The [recursive test](minimum.md#7-exact-infimum-for-increasing-families) gives (1). The total size is $18$ and point $1$ occurs four times.

Consequently any lower bound on mean size of the form $\tfrac12\log_2 a+c$ deduced from union closure and (1) for **every** $a\ge5$ must have
$$
 c\le 3-\tfrac12\log_2 6=1.7075187496\ldots .
$$
The [proved value $8/5$](levels.md) leaves a gap. This six-row bound does not apply to a proof requiring more rows or additional conditions of strict failure. The [increasing examples](minimum.md#7-exact-infimum-for-increasing-families) still give an upper bound $1+\tfrac12\log_2 3$ at every fixed lower cutoff.
