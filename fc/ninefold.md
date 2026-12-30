# A sharp ninefold bound for the smallest positive bias on one endpoint

**AI research draft without independent human peer review.** [中文](ninefold-zh.md) · [Multiplier theorem](multipliers.md) · [Sharp bounds in Lean](../formal/Frankl/FreshMinimum.lean) · [Equality in Lean](../formal/Frankl/RayRigidity.lean) · [Checks](verification.md#ninefold-bound)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-frequencies.html) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1) · [PDF](../docs/fc-frequencies-v1.pdf)

Partition the marked columns $V$ into $s$ singletons and $p\ge2$ disjoint pairs. Write $P$ for all unions of the blocks, including the empty union. The extension $H$ must be a finite union-closed family with **exactly** these internal rows, $H\cap 2^V=P$. All new columns are allowed. Write $b_l(H)=2|\{X\in H:l\in X\}|-|H|$.

Fix a pair $T=\{i,j\}$. We require $b_i(H)>0$ and $b_l(H)=0$ on every other marked column. By the [pair obstruction](multipliers.md#2-the-obstruction-from-a-single-pair), the smallest possible positive bias is at least
$$
 2^d,\qquad d=s+p-1.
$$

**Theorem.** Among extensions with $b_i(H)=2^d$ and all other marked biases zero, the two minima are
$$
 \boxed{\min |H|=9|P|=18\cdot 2^d,\qquad
 \min\left|\left(\bigcup H\right)\setminus V\right|=2.}
$$
One construction attains both. All extensions attaining the row minimum are given in Section 1. In particular a marked column of maximum frequency in such an extension has frequency $19/36$, and some added column has frequency at least $13/18$.

For four pairs and no singletons, the smallest bias is 8. One can use **144 rows on ten columns**, with counts $76,72,72,72,72,72,72,72,104,88$. Neither a ninth column alone nor any reduction below 144 rows can suffice. This optimizes the size of a witness under explicit marked-column constraints. The general Frankl conjecture remains open.

## 1. Construction and equality pattern

Choose one other pair $R=\{a,b\}$, in either order. Denote an arbitrary subset of $T$ by $D$. Choose any incomparable sets $Y,Z$ of new columns. A trace means the intersection of a row with the new columns. For the moment omit all blocks except $T,R$. Use exactly the following rows.

| Trace | Allowed $D$ | Allowed intersection with $R$ | Rows |
|---|---|---|---|
| $\varnothing$ | $\varnothing,T$ | $\varnothing,R$ | 4 |
| $Y$ | $\varnothing,T$ | $\varnothing,\{b\},R$ | 6 |
| $Z$ | all four | $\varnothing,R$, also $\{a\}$ when $i\in D$ | 10 |
| $Y\cup Z$ | all four | all four | 16 |

Each layer is union-closed and stable under adding either whole pair. A union between the two intermediate layers goes to the full top layer. The four marked counts are $19,18,18,18$. Now take the product with the binary choices of absence or full presence on all $d-1$ remaining blocks. This multiplies the size and all four biases by $2^{d-1}$ and gives zero bias on each remaining mark. Taking distinct singleton tags gives two added columns. In general, an added column that is used lies in $Y$ alone, $Z$ alone, or both. Its frequency is respectively $22/36$, $26/36$, or $32/36$. Incomparability ensures both exclusive types occur.

[Lean six-column family](../formal/Frankl/SixLabels.lean) · [Product and counts](../formal/Frankl/RayEquality.lean) · [Expanded examples](check_ninefold.txt)

## 2. Removing whole blocks

Call blocks other than $T$ auxiliary. On any auxiliary block $U$ the injection from rows missing $U$ to rows containing $U$, by adding $U$, is a bijection. For a singleton this follows from its zero bias. For a pair it follows because the sum of its biases is twice the excess of full over absent rows. Thus even from a row splitting a pair we can delete the entire pair, by first adding it and then using the inverse. We call this the ability to toggle a block.

Whenever no row splits $U$, this gives a direct product with $\{\varnothing,U\}$. Remove this factor. The size and all remaining biases are halved, the internal rows are still exactly the unions of the remaining blocks, and no used new column disappears. This replaces $d$ by $d-1$. We cannot reach $d=0$, since biases 1 and 0 in the same family would have different parities. We may therefore assume every auxiliary block is a pair admitting a split. Both split orientations occur by equality of its endpoint counts.

On $T$, let $n_{00}, n_{10}, n_{01}, n_{11}$ count the four states in order $i,j$, and set $D_0=2^{d-1}$. We have
$$
 n_{11}-n_{00}=n_{10}-n_{01}=D_0.
$$
In particular a split of type $10$ occurs. Toggling all $d$ auxiliary blocks independently gives at least $2^d$ rows of this type, so type $01$ also occurs. All splits require nonempty outside traces.

[Lean toggles](../formal/Frankl/Switchable.lean) · [Reduction](../formal/Frankl/RaySystem.lean) · [Splits](../formal/Frankl/SplitPairs.lean)

## 3. At least two split auxiliary pairs force strict inequality

Suppose $d\ge2$ after the reduction. Let $\Omega=(\bigcup H)\setminus V$. The layer with outside trace $\Omega$ and $T$ full contains every assignment on the auxiliary pairs. Indeed, begin with the largest row and delete all auxiliary blocks. Add a witness for any desired split, remove all other auxiliary blocks again, and combine the individual choices by union.

For each fixed state on any one auxiliary pair, this gives $4^{d-1}>D_0$ rows. Globally just $D_0$ rows with $T$ full have no partner with $T$ absent. Thus one can realize the fixed state at $\Omega$ with $T$ absent. Delete the remaining blocks and combine these witnesses. We obtain all auxiliary assignments at $\Omega$ with $T$ absent. Finally add the two split witnesses for $T$, delete the auxiliary blocks and combine again. Hence the top is a full cube.

The top and the internal layer are disjoint and give
$$
 |H|\ge4^{d+1}+2^{d+1}\ge18\cdot2^d .
$$
Equality would leave just the two layers, each giving zero bias to $i$, which is impossible. The same obstruction rules out a single new column even without a size bound. [Lean full layer](../formal/Frankl/FullTop.lean) · [Strict inequality](../formal/Frankl/SplitRigidity.lean)

## 4. Four marked columns

We now have $d=1$. Delete $R$ from each row and retain its former state as a label. The states $\varnothing,R$ give the same projection $K$. The states $\{a\},\{b\}$ give projections $A,B\subseteq K$ with $|A|=|B|=m$. Each of $A,B$ is stable under union with $K$, and neither contains a subset of $T$. Then
$$
 |H|=2(|K|+m),\qquad b_l(H)=2b_l(K)+b_l(A)+b_l(B)\quad(l=i,j).
$$

For each projection the sum of the two endpoint biases of $T$ is even and nonnegative by addition of $T$. The weighted sum of these three sums is 2. After exchanging $a,b$ if necessary, $K,B$ have sum zero and allow toggling $T$, while $A$ has sum 2. [Lean decomposition](../formal/Frankl/ThreePieces.lean)

Let $F=\{\Omega\cup X:X\subseteq T\}$. All four members belong to $K$, by toggling $T$ at the largest row and using both splits. Since $A$ has positive bias sum, $B$ has the same nonzero size as $A$. It has a row missing $T$, so $F\subseteq B$ by stability. If $A$ has no row missing $T$, the bias sum gives just one row containing $T$, and every row maps to it by adding $T$. This gives $m\le3$, impossible. Thus $F\subseteq A$ as well.

The sets $A,B$ differ because their bias sums differ. So $B\setminus F$ is nonempty, and toggling $T$ there gives $m\ge6$. Let
$$
 E=\{\varnothing,T\},\qquad M=(K\setminus B)\setminus E.
$$
We have $E\subseteq K\setminus B$. For $X\in K\setminus B$, its deletion $X\setminus T$ cannot belong to $B$, since union with $X$ would put $X$ there. Nor can $X\cup T$ belong to $B$, by toggling in $B$. Choosing $X\in A\setminus B$ thus gives two distinct rows of $M$. Consequently $|K|\ge m+4$, enough when $m\ge7$.

For $m=6$, $B\setminus F$ is a binary pair of rows with $T$ absent and full, so $b_j(B)=0$. In $A\setminus F$ the two rows are a split $X$ and $X\cup T$. Indeed the excess of full over absent is one, and addition of $T$ is allowed. Thus $X\notin B$, and $M$ contains $X\setminus T,X,X\cup T$. If these were all of $M$, we would get
$$
 b_j(K)=b_j(M)=b_j(A)-1,\qquad 0=2b_j(K)+b_j(A)=3b_j(A)-2,
$$
impossible over the integers. Hence $|M|\ge4$, $|K|\ge12$, and $|H|\ge36$. A single new column allows at most $2^5=32$ rows.

[Common four rows](../formal/Frankl/CommonFour.lean) · [Counting](../formal/Frankl/CountingSlices.lean) · [Last two](../formal/Frankl/LastTwo.lean) · [Four-column bound](../formal/Frankl/FourColumnCount.lean) · [General bound](../formal/Frankl/MinimumRows.lean)

## 5. Equality forces the table

The strict bound in Section 3 implies that exactly one auxiliary pair splits. Strip off all other factors. In Section 4 equality means $|K|+m=18$, so $m=6$ or $7$. For $m=7$, $M$ is just the binary pair obtained from $X\in A\setminus B$. Hence $b_j(K)=b_j(B)$ and $b_j(A)=-3b_j(B)$. But $K\setminus A$ has size four and contains $E$, giving $|b_j(K)-b_j(A)|\le2$. This contradicts the odd parity of $b_j(B)$.

Thus $m=6$, $|K|=12$, $|M|=4$. All rows of $M$ have nonempty outside trace by the exact internal condition. Therefore toggling $T$ preserves $M$. The three known rows of $M$ have trace $Z=X\setminus T$, and a second trace would cost at least two more rows. So $M$ is full over $Z$. It follows that $b_j(K)=b_j(A)=0$, forcing $X=Z\cup\{i\}$.

Write $Y$ for the common trace of $B\setminus F$. The union of $Y$ with $Z\cup T$ lies in $A\cap B$ by both stability conditions. This intersection is exactly $F$, since $A\setminus F\subseteq M$. Hence $Y\cup Z=\Omega$, and $Y,Z$ are incomparable as both are strictly below $\Omega$. Reassembling $K,A,B$ gives exactly the table in Section 1.

[One split auxiliary block](../formal/Frankl/SplitRigidity.lean) · [Sizes](../formal/Frankl/PieceRigidity.lean) · [Middle layer](../formal/Frankl/MiddleLayer.lean) · [Incomparability](../formal/Frankl/SplitLayers.lean) · [All numbers of blocks](../formal/Frankl/RayRigidity.lean)

## 6. Supplement on a single new column

For the same $P$ and any $p\ge1$, allow a general positive bias $m_0$ on $i$ and keep the other marked biases zero. With just one new column, the exact list is
$$
 \frac{m_0}{2^{s+p}}\in
 \{2^u:0\le u\le p-1\}\ \cup\
 \{2^u-2^v:0\le v<u\le p-1\}.
$$

In the layer containing the new column take the four projections onto the auxiliary blocks for the four states of $T$. Write $L$ for state $00$ and $D$ for $11$. All projections are contained in $D$. Each nonempty one is a product of its individual block choices by toggling and union, and contains $L$ by adding its row having all auxiliary blocks empty to any row of $L$.

If $D$ allowed just one orientation of a split on some auxiliary pair, that orientation would occur with no opposite in the entire family. If $L$ allowed just one, every nonempty projection would contain that orientation and have either the same imbalance or zero imbalance on that pair, again impossible. Here the product property gives the sign of each imbalance. Thus $|D|=2^{s+p-1}2^u$ and either $|L|=0$ or $|L|=2^{s+p-1}2^v$. The pair sum equals $2(|D|-|L|)=m_0$.

Conversely, on $u$ auxiliary pairs use both splits in $D$, and on all other pairs use only whole blocks. Use all singleton choices. Take $L$ empty or of the same form with only $v$ of those pairs allowing splits. Use $D$ for both states containing $i$ and $L$ for the other two. This layer is union-closed and stable under adding internal rows. Direct counting gives the target. This supplement is a separate mathematical argument outside the Lean statements listed above.
