# Projected maxima, edge counts and pairs of generators

**AI research draft without independent human peer review.** [中文证明](signatures-zh.md) · [Main Lean statements](../formal/Frankl/MinimumProjection.lean) · [Reproduction](verification.md#edge-signatures) · [Five-edge structure](bottom.md)

Suppose a finite union-closed family with nonempty union has all its column degrees strictly below half. Among all such families minimize the number of distinct rows, then the number of columns, and use a representative containing the empty row. Thus the columns are distinct and the number of rows is odd, say $m=2D+1$. For even size we could remove a minimal row and still have a smaller strict failure. Through four rows, any point of a nonempty proper row occurs there and in the top, hence at least half the time. If there is no such row, there are at most two rows and the conclusion is immediate. Thus $D\ge2$. A point of degree $D$ is **tight**. A **generator** is a nonempty row that is not a union of two proper subrows. Full edges in direction $i$ have the form $X,X\cup\{i\}$ with $i\notin X$. Call $X$ the base.

For a fixed $i$ let $P$ be its family of bases, $r=|P|$, and let $G$ be the family obtained by dropping $i$ and identifying repeats. Fix $y\ne i$. Write $j$ for the number of bases containing $y$.

**Theorem 1.** Suppose $y$ is tight, has maximum degree in $G$ (ties allowed), and no generator contains both $i$ and $y$. Then
$$
 j\ge4,\qquad 2j+1\le r\le j+2^{j-2}+2.
$$
For $j=4$ necessarily $r=9$. In particular if $r\le8$ and $y$ has maximum degree in $G$, **some generator contains $i,y$**, even if $y$ is not tight. In this last case $d_y\ge D-1$.

**Theorem 2.** Suppose exactly three points are tight. For every ordered pair $i,y$ of distinct tight points there are at least **seven** complete $i$-edges, at least **four** of which have $y$ on both endpoints. If $r=7$ or $8$, every maximum of $G$ had original degree $D-1$, occurred in exactly two bases, and shares a generator with $i$.

Both theorems concern a global minimum. They have no upper cutoff on the number of rows or columns. The [Lean proof](../formal/Frankl/MinimumProjection.lean) starts with odd size, $D\ge2$, the degree cap and the two minimality conditions in `Global`. It does not use a finite-size exclusion or a numerical entropy computation. The general conjecture remains open.

## 1. Projection and the first deletion

This step uses [Long's directional argument](directions-zh.md), also given in the [five-edge note](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/five-edges.md). We give the details so that the projection hypotheses in the two new arguments are explicit.

Let $Q$ be the original rows missing $i$. The identities
$$
 |G|=2D+1-r,\qquad d_G(x)=d_x-d_P(x)\quad(x\ne i)
$$
follow by removing exactly the lower endpoints before projecting. The $r$ upper endpoints give $r\le D$. If $r=0$ then $G$ is a strict failure of the same size on fewer points. Thus $r\ge1$. We have $Q\subseteq G$, $P\subseteq Q$ and $P\vee Q\subseteq P$, where $\vee$ denotes all pairwise unions. In particular $M=\bigcup Q\in P$. Rows of $G$ below a row of $Q\setminus P$ are also in $Q\setminus P$, since an upper preimage would supply an upper neighbour by taking a union.

Take any point $y$ of maximum degree in $G$. Set $a=D-d_G(y)$. By minimality $2(D-a)\ge |G|$, so $2a<r$. Also $a\ge j$. Points outside $M$ have projected degree at most $D-r$, since they can occur only through original rows containing $i$ and miss all $r$ upper endpoints. Hence $y\in M$ and $j\ge1$.

At most $D-r+j$ rows containing $i$ can contain $y$, as $r-j$ upper endpoints omit it. Consequently at least
$$
 d_y-(D-r+j)-j=r-a-j\ge r-2a
$$
rows through $y$ belong to $Q\setminus P$. Delete the first $r-2a$ of these from $G$ in increasing order of size. Union closure survives, since any representation of a removed row by two proper subrows uses a smaller row of this list. The surviving size is $2(D-r+a)+1\ge3$. Thus some removed row $X$ must miss a point $z$ with $d_G(z)>D-r+a$. Otherwise every point is strictly below half after deletion. Such a point belongs to $M$ and is absent from some base $A$, since points present on all bases are at most $D-r$ in $G$. Then $X\cup A$ is a second base through $y$, different from $M$ because it misses $z$. We have shown
$$
 2\le j\le a,\qquad 2a+1\le r,\qquad r\ge5. \tag{1}
$$
In particular if $r\le6$ then $a=j=2$ and $d_y=D$.

## 2. Recovering a base from the marked bases above it

Call $y$ maximal if for each $x\ne y$ some original row contains $y$ without $x$. This holds for $d_y\ge D-1$. Otherwise the column of $x$ would contain the column of $y$ and also all the bases of the at least five $y$-edges, an impossibility.

Assume now that $y$ is maximal and no generator contains $i,y$. Every row through $y$ contains a smallest subrow through $y$, necessarily a generator, hence in $Q$. In particular every row of $G$ through $y$ contains such a witness from $Q$, and every $x\ne y$ can be avoided by some such witness.

Let $J$ be the bases containing $y$ other than $M$, and $d=|J|=j-1$. Here $y\in M$ by the existence of a witness. For each base $A$ omitting $y$, form its signature
$$
 U(A)=\{B\in J:A\subseteq B\}.
$$
One recovers $A$ as $(\bigcap (U(A)\cup\{M\}))\setminus\{y\}$. Indeed for any $x\in M\setminus(A\cup\{y\})$, choose $W\in Q$ containing $y$ and missing $x$. Then $W\cup A$ is a proper marked base in the signature, missing $x$. Write $\mathcal T$ for the distinct signatures. We have proved
$$
 s=|\mathcal T|=r-j\le 2^d. \tag{2}
$$
This applies even if $y$ is not a maximum in $G$. It is related to the [intersection masks](orders.md#4-the-intersection-order-of-the-bases), with only the marked bases used in the code.

## 3. A counting lemma on pairs

For any family $\mathcal T\subseteq 2^J$, a pair of distinct positions is **shattered** if all four traces occur. Let $K$ be the positions shattering a pair with every other position. Write $g=|K|,\ B_0=J\setminus K,\ b=|B_0|$ and let $p$ count the traces on $B_0$.

**Lemma.** If $b>0$, then $p\le2^{b-1}+1$. When $2s>2^d$ and $g\ge2$,
$$
 s\le d+1+\sum_{B\in K}\max(0,m_B-1),\qquad
 m_B=|\{T\in\mathcal T:B\notin T\}| . \tag{3}
$$

For the first claim join two vertices of $B_0$ by an edge if their pair is not shattered. Every vertex has a neighbour. By [Pajor's inequality](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/Shatter.html#Finset.card_le_card_shatterer) there are at least $p$ shattered subsets for the projected family. Each is independent in this graph. Take a maximum independent set $C$ of size $c$ and put $W=B_0\setminus C$. Both parts are nonempty. Every point of $W$ has a neighbour in $C$ by maximality, and every point of $C$ has a neighbour in $W$. The empty trace on $W$ allows at most $2^c$ choices, the full trace only one, and each other trace at most $2^{c-1}$. Their sum is $2^{b-1}+1$. The independent sets of a star attain this bound.

Each specified pattern on $K$ occurs at most $p$ times. For $O=\sum_{B\in K}m_B$ this gives
$$
 2s\le O+(g+2)p .
$$
Indeed only the pattern omitting nothing and the $g$ patterns omitting one position need extra credit, two and one units respectively. Under the hypotheses of (3), $(g+2)p\le s+b+1$. When $b=0$ this follows from $2^{g-1}\ge g$. The case $b=1$ is impossible. For $b\ge2$, use $s\ge 2^{g+b-1}+1$ and
$$
 (2^g-g-2)2^{b-1}+b\ge g
$$
which follows from $2^g\ge3g-2$ for $g\ge2$. Hence $O\ge s-b-1$. Subtract at most $g$ to get (3).

## 4. Several deletion lists for one projected maximum

Assume now that $y$ is tight and has maximum degree $D-j$ in $G$, with no joint generator for $i,y$. By (1) and (2), $s>j$ and $j\ge3$. Let $K$ be as in Section 3 for the signatures from Section 2. We prove
$$
 \sum_{B\in K}\max(0,m_B-1)<s-j. \tag{4}
$$
Here the strict sign comes from minimality.

Fix $B\in K$. For each other $C\in J$, the patterns $10$ and $01$ show that $B,C$ are incomparable, and $11$ gives a base $A\subseteq B\cap C$ omitting $y$. Hence $B\cup C=M$, since any proper marked base strictly above $B$ would contradict incomparability.

Form the list $\mathcal L_B$ of rows of $G$ that contain $y$ and miss at least one point of $M\setminus B$. Write $L=\bigcap P$. There are three facts about these lists.

* **Each row in the list contains $B\setminus L$.** Take $X\in\mathcal L_B$, $x\in M\setminus B$ missed by $X$, and a witness $W\subseteq X$ from $Q$ through $y$. Then $W\cup B=B$ since this marked base misses $x$. Suppose $X$ misses $z\in B\setminus L$. A base $E$ omitting $z$ gives $C=W\cup E\in J$, distinct from $B$. Take the common base $A$ above. Then $W\cup A$ is a marked base below both $B,C$, impossible.
* **The lists are disjoint.** For $C\ne B$ in $K$, every point of $M\setminus C$ belongs to $B\setminus L$.
* **List length and degree gap.** For $x\in M\setminus B$ the only marked base missing $x$ is $B$. Any unmarked base missing $x$ lies below $B$ by joining it with $B$. Conversely every base below $B$ misses $x$. Therefore
$$
 d_P(x)=j-1+m_B,\qquad
 d_G(y)-d_G(x)\ge c_B:=\max(0,m_B-1).
$$
There are at least $c_B$ rows in $\mathcal L_B$, just by comparing degrees.

If the sum in (4) is at least $s-j=r-2j$, take an initial segment in order of increasing row size from each list, with at most $c_B$ rows from list $B$ and exactly $r-2j$ in total. Every $G$-subrow through $y$ of a listed row is on the same list. Thus the deletion preserves union closure. A point outside $M$ or in $L$ already has degree at most $D-r$. For any other point missed by a deletion, it belongs to $M\setminus B$ on every list where it is missed. There is at most one such list. It can therefore miss at most $c_B$ deletions, covered by its degree gap. All surviving degrees are at most
$$
 (D-j)-(r-2j)=D-r+j
$$
on $2(D-r+j)+1$ rows. This contradicts minimality, proving (4).

## 5. Consequences

If $s>2^{d-1}$, (3) and (4) force $g\le1$. By the first part of the counting lemma,
$$
 s\le2^gp\le 2^{d-1}+2 .
$$
Here $d\ge2$, so $b>0$ when $g\le1$. If $d=2$ or $3$ then $g=1$ is impossible. Indeed the one position belongs to at most $p\le d$ signatures, and its list allowance alone is at least $s-d-1=s-j$, contradicting (4). For these dimensions $s\le2^{d-1}+1$. Since $s>j$, this rules out $j=3$ and gives $s=5$ for $j=4$. This proves the bounds of Theorem 1.

If $r\le8$, (1) gives $j\ge2$ and $a\le3$, hence $d_y\ge D-1$. If $y$ is tight the bounds just proved force a joint generator. If $d_y=D-1$, then $j=2$ and (2) would give $r\le4$ without a joint generator. This proves the last assertion of Theorem 1.

Suppose exactly three points are tight. No generator contains two of them. Indeed a generator containing all three can be removed. Otherwise pair a generator through two with any generator through the remaining point, and remove both. In either case the remaining degrees are strictly below half. This is the union-side form of [Spence's exact-three incidence condition](https://github.com/Fieldnote-Echo/frankl-conjecture-audit/blob/1e182bffea21048ba817ed5a94213ed0e20f7c95/frankl-conjecture-audit.tex#L427). See also [Long's discussion of exactly three tight columns](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/README.md#exactly-three-tight-columns-of-a-minimum).

Take a tight direction $i$. If $r\le8$, no maximum of $G$ was tight, by the joint generator conclusion. Thus $r\ge7$ by Section 1, and all these maxima have $d_y=D-1$, $j=2$ and projected degree $D-3$. Every other tight point therefore loses at least four occurrences. If $r\ge9$, a tight $y\ne i$ occurring in at most three bases would give $r\le3+2^2=7$ by (2). This proves Theorem 2.

**Verification.** All proof steps from the assumptions of `Global` through `top_effect` and `triple` are covered by [Lean statements](../formal/Frankl/MinimumProjection.lean), including [signatures](../formal/Frankl/EdgeSignature.lean), [shattered pairs](../formal/Frankl/ShatteredPairs.lean), [initial segments](../formal/Frankl/DeletionLists.lean) and [their application](../formal/Frankl/SignatureBands.lean). The normalization from a hypothetical arbitrary counterexample to `Global` remains a written argument. Two [small enumerations](verification.md#edge-signatures) test the combinatorial interpretation. Neither is needed for the proof.
