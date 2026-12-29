# Sharp mean size bounds at a sequence of densities

**AI research draft without independent human peer review.** [中文证明](profile-zh.md) · [Lean theorem](../formal/Frankl/DyadicDensity.lean) · [Wider density range](endpoint.md) · [Verification](verification.md#sharp-densities) · [Limiting densities and sharp intervals](spectrum.md)

Let $P\subseteq 2^S$ be a union-closed family of distinct rows on a finite ground set. Write $s=|S|$, $m=|P|$, $w=\sum_{X\in P}|X|$, $p=m/2^s$ and $G=w/m-\tfrac12\log_2m$. Assume the internal condition
$$
 6\min_{i\in V}|\{Y\subseteq V:\exists X\in P,\ i\in X\subseteq Y\}|<2^{|V|}
 \qquad(\varnothing\ne V\subseteq S). \tag{1}
$$
This is a [necessary condition](truncation.md#1-internal-rows) for strict failure of Frankl's conjecture. The examples below have an element in more than half the rows. They limit proofs that use only union closure and (1).

**Theorem.** For every integer $k\ge0$ put
$$
 p_k=\frac{1-4^{-k-2}}3,\qquad g(p)=2-\frac1{3p}+\frac12\log_2(1/p).
$$
Over the families above with $m\ge2$, either restriction $p=p_k$ or $p\ge p_k$ gives
$$
 \boxed{\ \inf G=g(p_k)\ } .
$$
The infimum is never attained and remains the same with any fixed additional lower bound on $m$. This includes all of $5/16,21/64,85/256,\ldots$. The result is proved in Lean with **no local estimates as extra hypotheses**.

In particular, with any fixed minimum row count, a uniform bound derived from these assumptions can have additive constant at most
$$
 g(5/16)=14/15+\tfrac12\log_2(16/5)=1.77236928589\ldots .
$$
This is smaller than the exact infimum $1+\frac12\log_2 3$ for [increasing families](minimum.md#7-exact-infimum-for-increasing-families).

## 1. A strict lower bound

If $s\le4$ and $m\ge2$, the [discrete bounds](levels.md#4-parity-and-the-dense-range) give $p<5/16$. For $s\ge5$ those bounds and the impossibility of $3\mid2^{s+1}$ give
$$
 p\le1/3,\qquad (s+4)m-2w<\tfrac23\,2^s.
$$
Rearranging gives $G>g(p)$. The derivative of $g$ is positive through $1/3$, since $\ln2>1/2$. This proves the required lower bound. See [the formal argument](../formal/Frankl/DenseProfile.lean).

## 2. A construction with one adjustable face

Use $T(F)=2w(F)-n|F|$ on a cube of dimension $n$. In binary order a final segment consists of all integers from some cut up to $2^n-1$, identifying sets with their bit masks. It is increasing under inclusion. Starting with the empty family and adding two high bits, use the rule
$$
 \text{higher bit present and (lower bit present or old row selected)} .
$$
If the old cube has $L$ points and $c$ selected points, the new count is $L+c$ and the new $T$ is $2L+T_{\rm old}$. The two new bits contribute zero together when exactly one is present. Starting with an empty family on $d$ bits and repeating this step gives the final segment of size $(2^n-2^d)/3$ in dimension $n$ with $T=2|F|$, for every even $n-d\ge0$.

Fix even $t\ge2k+6$. Put $H=2^t$, $M=4^{t-k}$, so $M\ge64H$. Use two blocks of $t$ bits each, called base and extension, with union $W$, and four extra bits $x,u,j,i$. Put $s=2t+4$ and $V=S\setminus\{i\}$. A lower face $A$ and an upper face $B$ are both specified on $V$. Our family consists of $A$ and all $Y\cup\{i\}$ with $Y\in B$.

* **Lower face.** Let $Q$ be the final segment of size $(H-1)/3$ on the base. Require $u$ and at least one extension bit. Require also $x$ or a base row in $Q$. Leave $j$ free.
* **Upper face.** Let $D,E$ be final segments on $W$ of sizes $(H^2-1)/3,(H^2-M)/3$, respectively, in the same binary order. Require $x$. If $u$ is present, allow all other bits. With $u$ absent require a row in $D$ when $j$ is absent, and in $E$ when $j$ is present.

The lower face is increasing. The upper face is union-closed by monotonicity of the two segments, including a union across the two values of $j$. A union across the two values of $i$ contains both $x,u$ and belongs to the upper face. Since $E\subseteq D$, the upper shadow of $B$ is obtained by replacing $E$ with $D$ and
$$
 3|\uparrow B|=8H^2-2<2^{|V|}.
$$

Here is a direct check of (1). Delete bits in the order $i,j$, then all extension bits, then the remaining bits in any order. At a deletion use only rows contained in the current ground. The upper face at $i$, after stripping the bit, has shadow density below $1/3$. At $j$ the corresponding density is $(4H-1)(H-1)/(12H^2)$. At each extension bit it is $(4H-1)/(12H)$. Then no rows remain. For any nonempty subground take its first bit in this order. The fraction of points in the increasing shadow can only decrease upon fixing further bits to zero. The requirement that the chosen bit itself be present supplies the factor $1/2$ in (1). The recursive proofs are in [DenseLower](../formal/Frankl/DenseLower.lean) and [NestedModels](../formal/Frankl/NestedModels.lean).

## 3. Counts and filling

Writing $a=|A|, b=|B|$, we have
$$
 \begin{aligned}
 3a&=8H^2-10H+2,&3T(A)&=6a+2t(4H-1),\\
 3b&=8H^2-M-1,&3T(B)&=16H^2-3M-1.
 \end{aligned}
$$
Indeed $A$ is a product of the segment on the base with $x,u$ added by the two-bit rule, the nonempty extension rows and the free bit $j$. On the extension factor $T=t$. In $B$ the rows with $u$ contribute $4H^2$ to $T(B)$, and the two other parts contribute $|D|$ and $3|E|$. Thus for the unfilled family
$$
 3m=16H^2-M-10H+1,\qquad
 3T(P)=32H^2-4M-10H+2t(4H-1)
$$
using $T(P)=T(A)+T(B)+b-a$.

Increase $|E|$ by $\delta=(10H-1)/3$, still taking a final segment. This integer exists since $t$ is even, and $M\ge64H$ ensures $E$ stays in $D$. Closure and the shadow calculation are unchanged. All $a$ lower rows contain $u$, and $a>b+\delta$. The filled family $P'$ has
$$
 m'=m+\delta=p_k2^s\ge5H^2,\qquad
 3(T(P')-4m')+32H^2\le(30+28t)H .
$$
The inequality follows by charging at most $s$ elements per added row. In fact $T(P')\le T(P)+s\delta$. Substituting and using Section 1 gives
$$
 0<G(P')-g(p_k)
 =\frac{3(T(P')-4m')+32H^2}{6m'}<\frac{2t}{2^t}.
$$
Let $t$ tend to infinity through the even integers.

The formal construction uses a [general filling lemma](../formal/Frankl/FillUpper.lean). For an upper face stable under union with the lower face and with shadow density below $1/3$, one may enlarge it to any prescribed cardinality still below a third of the cube. First insert an inclusion-maximal missing point of its shadow, as long as one exists. Every strict superset is already present. When the family equals its shadow, insert an inclusion-maximal point of the complement. This preserves the two union conditions and controls the shadow at each step. See [exact counts](../formal/Frankl/DenseFill.lean) and the [error estimate](../formal/Frankl/DenseProfile.lean).

[Direct enumeration](check_models.py) tests the explicit final segments and also smaller parameters with enough room to fill. For $t=8$ the filled counts for $k=0,1,2$ are $327680,344064,348160$ on twenty bits. [Reproduction output](check_models.txt).
