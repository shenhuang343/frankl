# Five complete edges force an eight-point intersection and two columns that agree on one side

**AI research draft without independent human peer review.** [中文证明](bottom-zh.md) · [Lean inputs](../formal/Frankl/FiveBottom.lean) · [Second point](../formal/Frankl/SidePair.lean) · [Verification](verification.md#five-complete-edges)

Let $\mathcal F$ be a finite union-closed family with nonempty union and all degrees strictly below half. Minimize the number of rows among all such families, then the number of columns, and take a representative containing the empty row. Thus columns are distinct. Write $m=2D+1$. Call a point of degree $D$ tight. A complete edge in direction $i$ has endpoints $X,X\cup\{i\}$ in $\mathcal F$, with $i\notin X$. The lower endpoint is its base.

**Theorem.** Suppose direction $i$ has precisely five complete edges.

1. The intersection of their five bases has at least **eight points**.
2. There are distinct points $y,x$ different from $i$ with $d_y=D$ and $d_x\ge D-1$ that agree on **every** row omitting $i$. All complete edges in either of these two directions lie on the side containing $i$.
3. If $i$ is tight, there must be **at least four tight points**. In particular, with exactly three tight points each tight direction has at least six complete edges.

The [signature theorem](signatures.md) strengthens the last sentence of assertion 3 to **seven** complete edges, at least four through either specified other tight point.

There is no upper bound on either the number of rows or the number of columns. The theorem constrains a global minimum. The general conjecture remains open.

The order of the bases and the balanced deletion in Section 3 are due to [Long, Sections 2–4](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/five-edges.md). That note derives a six-point intersection using a 151-member exclusion. With the [653-member bound](fifteen.md), simple counting already gives seven. We bound the second class by combining a transversal with Daykin's inequality. For the second point we apply [Long's two-mark completion theorem](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/completion.md) **after** deleting one row of each one-sided type. Section 4 proves the special case used here.

## 1. The five classes

Write $Q$ and $R$ for the rows omitting and containing $i$, and $q=|Q|,\ u=|R|$. Keep $i$ on the rows in $R$. Let $P$ be the five bases, and $G$ the family after erasing $i$ and collapsing repeats. By the [directional argument](directions-zh.md),
$$
 P=\{L,N,B,C,M\},\qquad
 L\subsetneq N\subsetneq B,C\subsetneq M,\qquad
 B\cup C=M=\bigcup Q .
$$
There are tight points $y\in B\setminus C$ and $z\in C\setminus B$. We have
$$
 |G|=2D-4,\qquad d_G(w)=d_w-j_w\le D-2\quad(w\ne i),
 \qquad j_w=|\{X\in P:w\in X\}|.
$$
The bound is attained by $y,z$. It improves to $D-5$ on $L$ and off $M$. Indeed every base contains $L$, and a point outside $M$ other than $i$ appears only in $R$ and misses all five upper endpoints. Every $G$-row contained in a member of $Q\setminus P$ belongs to $Q\setminus P$, since an upper preimage would give an upper neighbour of that member.

For $X\in Q$, taking unions with both endpoints of the edge at $L$ gives $X\cup L\in P$. This partitions $Q$ into five classes, in the displayed order, of sizes
$$
 a,\quad b,\quad p,\quad t,\quad v.
$$
The first consists of the rows inside $L$. The last three classes have traces $10,01,11$ on $y,z$. Within each class the part outside $L$ is fixed. Put $\ell=|L|$. The lower bound $D\ge326$ gives $327\le q\le5\cdot2^\ell$, so $\ell\ge7$.

## 2. A product bound for a block of infrequent points

Let $R$ be any finite union-closed family of $u$ rows. Suppose each point of a nonempty set $S$ occurs in at most $c$ rows. Let $r,h$ count rows disjoint from $S$ and containing $S$, respectively. Assume $h>0$. Let $\mathcal A$ be any family with
$$
 S\subseteq Y\subseteq S\cup L\quad(Y\in\mathcal A),
 \qquad X\cup Y\in R\quad(X\in R,\ Y\in\mathcal A).
$$
**Product bound.** If $c<2^k$ and $kc\le u$ for some integer $k\ge1$, then
$$
 (u-c)|\mathcal A|\le 2^{|L|}c. \tag{1}
$$

Take a minimum transversal $T\subseteq S$ of the nonempty traces of $R$ on $S$. Put $j=|T|$. Each $w\in T$ has a witness row meeting $T$ in $\{w\}$. Unions of witnesses give distinct rows for all nonempty subsets of $T$. Fixing a specified point gives $2^{j-1}\le c$, hence $1\le j\le k$. The rows with nonempty proper trace on $S$ meet $T$. Each point of $T$ occurs in at most $c-h$ of them. Thus
$$
 r\ge u-jc+(j-1)h,\qquad rc-(u-c)h\ge(u-jc)(c-h)\ge0.
$$
Apply [Daykin's inequality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/FourFunctions.html#Finset.le_card_infs_mul_card_sups) to the $r$ rows and $\mathcal A$. Every intersection is contained in $L$ and every union is among the $h$ rows. Hence $r|\mathcal A|\le2^{|L|}h$. Multiply by $c$ and cancel $h$ to obtain (1).

**Application.** Suppose $\ell=7$. The [local restrictions](../free/proof-zh.md#一局部限制) exclude singletons and pairs and allow at most two triples at each point. Each six-set contains at most [six quadruples](../free/balance.md). Counting incidences gives at most $\lfloor14/3\rfloor=4$ triples and $7\cdot6/3=14$ quadruples in $L$. Thus
$$
 a\le1+4+14+21+7+1=48.
$$
Set $S=N\setminus L$ and take for $\mathcal A$ the second class, of size $b$. All $q-a$ rows outside the first class in $Q$ contain $S$. In $R$, therefore,
$$
 c=D-q+a\le47,\qquad u-c=D+1-a\ge279 .
$$
Four upper endpoints contain $S$, and taking unions with $\mathcal A$ preserves $R$. Since $5c\le235<279$, we have $6c\le u$ and $c<2^6$. Formula (1) gives
$$
 279 b\le128\cdot47,\qquad b\le21. \tag{2}
$$

## 3. Minimal joint rows

We include the deletion argument to specify exactly which minimality is used. If $E$ is inclusion-minimal in the joint class, either $E=M$ or $E\in Q\setminus P$. Assume the latter. Let $\mathcal Y,\mathcal Z$ be the $y$-only and $z$-only rows of $G$ contained in $E$. Every cross union is $E$ by minimality and the subrow property in Section 1.

Write $s=\min(|\mathcal Y|,|\mathcal Z|)$. Delete $E$ and the first $s$ rows in each list in order of increasing size. A representation of a removed one-sided row by two proper subrows requires a smaller row of its own type. A representation of $E$ by two proper subrows requires both types, one of which was exhausted. The remaining family is union-closed, including when $s=0$.

Each point in $E$ loses at least $s+1$ occurrences. For $s>0$ it lies in all rows of one side since every cross pair covers $E$. Each point outside $E$ lies in $L$ or outside $M$ because $E\cup L=M$. Its degree is already at most $D-5$. If $s\le2$, all degrees after deletion are at most $D-3-s$ on $2D-5-2s$ rows. This smaller strict counterexample is impossible. Thus $s\ge3$.

All cross intersections agree outside $L$ and have their remaining part in $E\cap L$. Daykin's inequality now gives
$$
 9\le|\mathcal Y||\mathcal Z|\le 2^{|E\cap L|}\cdot1.
$$
Consequently every joint row contains at least four points of $L$, also when its minimal joint subrow is $M$. If $\ell=7$, complementary pairing on $2^L$ gives $v\le64$. Moreover a trace on $L$ occurring in both one-sided classes occurs in the joint class, by taking the union. Thus $p+t\le128+v$. Together with (2),
$$
 327\le q=a+b+p+t+v\le48+21+128+2\cdot64=325,
$$
a contradiction proving the first assertion.

## 4. Two marked columns

Here is the version of the completion argument used below. Suppose a union-closed family $H$ contains $\varnothing$, has $2d\ge4$ rows, has no singleton at either of two distinct marks $y,z$, has degree $d$ at both marks, and has all other degrees at most $d-2$. Then there is a strict counterexample with at most $2d+3$ rows.

For a set of marks $T$ call $W\setminus T$ the bare part of a row $W$. If some occurring bare part is missing as a row, choose an inclusion-maximal such $U$ and adjoin it, closing under union. This gives exactly
$$
 H^+=H\cup\{U\cup X:X\in H\}.
$$
Any new row has bare part $U$. Indeed a larger bare part $V$ occurs by joining $X$ with an old row at $U$. By maximality $V$ is present, so $U\cup X=V\cup X$ was present too. Also no new row contains all marks, since adjoining an old row at $U$ to $X$ would already give that union.

First consider one mark of degree exactly half, no singleton at this mark and all other degrees strictly below half. Some row through the mark cannot have the mark erased within the family. Otherwise erasure injects half the rows into the other half while missing the empty set. With just this mark, the preceding operation adds only $U$. The mark becomes strictly below half, and every other degree can increase by at most one, giving strict failure.

Return to the two marks. Take a row $W$ through $y$ for which $W\setminus\{y\}$ is missing. If $W\setminus\{y,z\}$ is present, then $z\in W$. A smallest row through $z$ inside $W$ must contain $y$, or its union with the bare part gives the missing row. This smallest row can be deleted, since a union representing it would need a smaller row through $z$. Both marks lose one and we are done.

Otherwise use the preceding operation with $T=\{y,z\}$. It adds $U$ and possibly one or both of $U\cup\{y\},U\cup\{z\}$. One or three additions give strict failure at once. After two additions just one mark remains at half. Its singleton is still absent since $U$ is nonempty and disjoint from the marks. Apply the one-mark case. This proves the claimed bound.

## 5. Deleting two rows before completion

There is an unpaired row of $Q$ through $y$. In fact at most $u-3\le D-3$ rows through $i$ contain $y$, since the upper endpoints at $L,N,C$ omit it. Of the at least three remaining rows through $y$, only $B,M$ are bases. Choose a smallest unpaired row $A$ through $y$. Every proper $G$-subrow of $A$ omits $y$. Thus $A$ cannot be joint, by the deletion argument in Section 3. We have $A\cup L=B$. Likewise choose $A'$ through $z$ with $A'\cup L=C$. Both are irreducible in $G$, so removing them together leaves a union-closed $H$.

Now $|H|=2(D-3)$ and $d_H(y)=d_H(z)=D-3$. Erasing $i$ could not have created a singleton because $\mathcal F$ has neither singletons nor pairs. If every other point had degree at most $D-5$ in $H$, Section 4 would give a strict counterexample of size at most $2D-3<m$. Hence there is a third point $x$ with $d_H(x)\ge D-4$.

This $x$ lies in $M\setminus L$. A point in $(B\cap C)\setminus L$ occurs in at least three bases and in both removed rows. Its remaining degree is at most $D-5$. Thus, interchanging sides if necessary, $x\in B\setminus C$. It occurs in exactly two bases and in $A$ alone among the removed rows. Therefore $d_x=d_H(x)+3\ge D-1$. The five classes now show $x\in X$ if and only if $y\in X$ for every $X\in Q$. This proves the second assertion.

**Consequence for tight columns.** A generator is a nonempty row that is not a union of two proper subrows. Any two distinct generators must jointly miss a tight point, since deleting both otherwise leaves $2D-1$ rows of maximum degree at most $D-1$. Take a row through $y$ missing $x$. Such a row exists because $d_y\ge d_x$ and the columns are distinct. A smallest such row is a generator, and contains $i$ by agreement on $Q$. Pair it with $A'$, a generator through $z$ omitting $i$ in the original family as well. Their union contains $i,y,z$. If $i$ is tight, there must be a fourth tight point.

If $L$ has no tight point, $i$ is tight and **each** side contains at least two tight points. The two generators $A,A'$ cover $M\setminus L$, and off $M$ only $i$ can be tight. Take any $w\in N\setminus L$. Every row of $Q$ through $y$ contains $w$. Since $y$ is tight and its column differs from that of $w$, some generator contains $y$ without $w$. It must contain $i$. Together with $A'$ it covers all tight points outside $B\setminus C$, and $y$ itself, so this side has a second tight point. Interchange the two sides. In particular the absence of tight points in $L$ forces at least **five** tight points overall.

## 6. A refinement using every witness union

One can also prove the eight-point assertion using just the [five-point local tests](../free/local.py) and the [701-member bound](bridge.md). This route illustrates what is lost by a union bound on the transversal.

In Section 2 put $f=2^{j-1}-1$. Set aside one witness union for each nonempty **proper** subset of $T$. This removes $2f$ distinct rows from the count. All of them have nonempty proper trace on $S$, and each point of $T$ occurs in exactly $f$ removed rows. The original $T$ still hits every surviving nonempty trace, so
$$
 r\ge (u-2f)-j(c-f)+(j-1)h,\qquad h\le c-f .
$$
Thus when $j(c-f)\le u-2f$ the same arithmetic and Daykin step give
$$
 (u-c-f)|\mathcal A|\le 2^{|L|}(c-f). \tag{3}
$$
No closure assumption on the residual rows is needed. Daykin still uses the original disjoint rows, and the full rows have not changed.

On seven points every five-set contains at most two triples and four quadruples. Counting gives at most seven triples and 28 quadruples, so $a\le1+7+28+21+7+1=65$. Now $c\le64$, $u-c\ge286$ and $j\le7$. For $j=1,\ldots,7$ the maxima of $(j-1)c-(j-2)f$ at $c=64$ are respectively
$$
 0,\ 64,\ 125,\ 178,\ 211,\ 196,\ 69.
$$
They are all at most $286$, giving the condition for (3). Since $(64-f)/(286-f)\le64/286$, we have $b\le28$. Section 3 now gives $351\le q\le65+28+256=349$, again impossible.

**Scope.** The [Lean guide](../formal/README.md) describes the 63 checked statements. The [first route](../formal/Frankl/FiveBottom.lean) takes the diagram, size and seven-point local cap as hypotheses. The [second point](../formal/Frankl/SidePair.lean) uses the given maximum columns and minimality, including a proof of [two-mark completion](../formal/Frankl/TwoMarks.lean). The last two paragraphs of Section 5, the refinement in Section 6, the reductions to these inputs and the local certificates are outside this formalization.
