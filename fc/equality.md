# When no marked column has a strict majority

**AI research draft without independent human peer review.** [中文证明](equality-zh.md) · [Density bound](prices.md) · [Lean classification](../formal/Frankl/DenseEquality.lean) · [Size gap](../formal/Frankl/MarkedGap.lean) · [Verification](verification.md#piecewise-prices)

Let $H$ be a finite union-closed family of finite sets. Fix $n=|V|\ge2$ marked columns. Denote the internal family by $G=H\cap2^V$. There may be any number of outside columns.

**Theorem.** Suppose $|G|\ge(5/18)2^n$ and every column in $V$ occurs in at most half the rows of $H$. Then $\varnothing\in H$. Put
$$
 F=\{i\in V:\{i\}\in H\},\qquad N=V\setminus F .
$$
Each of the following possibilities occurs.

| $N$ | Exact internal family $G$ | Internal density |
|---|---|---|
| Empty | $2^V$ | $1$ |
| One column | $2^F$ | $1/2$ |
| Two columns | $2^F\cup\{Y\cup N:Y\subseteq F\}$ | $1/2$ |

These are the only possibilities. In all three cases the columns in $F$ vary freely **throughout the extension**. For every $X\in H$ and $Y\subseteq F$ we have $(X\setminus F)\cup Y\in H$.

In particular, **internal density in $[5/18,1/2)$ forces a strict majority among the marks**. Another consequence concerns a prescribed family $P$. Suppose $P\cap2^V$ reaches density $5/18$, covers $V$ and separates each pair of its columns, meaning that some row contains exactly one of them. Every extension with no strict marked majority is a product with $2^V$. The last two cases in the table would contradict coverage or separation.

The scope of the table matters. All three entries are realized by taking $H=G$. For an example with outside columns take $V=\{i,j\}$ and one outside column $k$. Include $\varnothing,\{i,j\}$ and all four rows containing $k$. The family is union-closed. Both marks occur in three of six rows. On internal rows they agree, while outside rows distinguish them.

## 1. A strict inequality passes from one face to the whole test

We use the [one-face proof, Section 3](README.md#3-why-the-cuts-control-every-stable-test). Fix nonnegative prices $q$ passing its cut test for $P\subseteq2^V$. For a stable test $K\subseteq 2^V$ let
$$
 L_q(K)=\sum_{i\in V}q_i(2|\{X\in K:i\in X\}|-|K|).
$$
Stable means closed under union both internally and with rows of $P$. We know $L_q(K)\ge0$. Suppose $\varnothing\in K$ and $L_q(K)=0$. For each $i$ let $B_i$ be all subsets of $V\setminus\{i\}$ that meet every row of $P\cup K$ containing $i$. Then
$$
 c_q(B_i)=q_i |B_i| \qquad (i\in V), \tag{1}
$$
where $c_q$ is the total price of edges entering a set.

To see this, recall the decreasing function $v$ of reciprocal generator class sizes in the one-face proof. The complement family contains the top $V$ because $K$ contains the empty row. Thus every point has a class and $v$ has a positive minimum $\epsilon$ on the whole cube. In the payment inequality for $B_i$ apply the same level-set argument to $v-\epsilon$. Adding back the constant gives
$$
 \sum_{j\ne i} q_j\sum_{y\to y+j\ \mathrm{entering}\ B_i}v(y+j)
 -q_i\sum_{y\in B_i}v(y)
 \ \ge\ \epsilon\big(c_q(B_i)-q_i|B_i|\big).
$$
Here the notation $y+j$ means $y\cup\{j\}$. If any right side is positive then the sum of payments is strict. The directional estimates and class balance in the one-face proof would give $L_q(K)>0$. This proves (1). [Lean](../formal/Frankl/TightEntry.lean)

## 2. Dense cubes contain a small internal row

The [density theorem](prices.md) applied to $G$ first forces $\varnothing\in H$, since otherwise it gives a strict majority. Choose a minimal $W\subseteq V$ of size at least two such that $P=H\cap2^W$ still meets the density test. If $|W|=2,3$, direct counting gives a singleton or a pair.

In higher dimension the single and double deletions give the count hypotheses (1) in [the price proof](prices.md). Use the resulting weights on $W$. Group the rows of $H$ by their outside part relative to $W$. The traces in each group form a stable test and their scores add. Every score is nonnegative and the sum is nonpositive by the marked frequencies. Thus $P$, the group at the empty outside part, has score zero.

Apply Section 1 with $K=P$ on $W$. Each $B_i$ is increasing. By the [cut equality case](prices.md#4-three-quadratic-comparisons) it is empty or consists of all subsets containing some particular $j\ne i$.

* If $B_i$ is empty, $W\setminus\{i\}$ fails to meet some row through $i$. That row is $\{i\}$.
* In the second case $\{j\}\in B_i$ forces every row through $i$ to contain $j$. Since $W\setminus\{i,j\}\notin B_i$, one such row lies in $\{i,j\}$ and must equal the pair.

We have proved that if no singleton is present among the marks, some internal pair is present. [Lean for a tight event](../formal/Frankl/TightColumns.lean) · [Empty outside part](../formal/Frankl/InternalBalance.lean) · [Minimal ground](../formal/Frankl/BalancedCore.lean)

## 3. Deleting singletons and pairs

If $\{i\}\in H$ with $i\in V$, the injection adding $i$ from rows omitting $i$ to rows containing it must be onto, by the assumed frequency bound. Hence both addition and deletion of $i$ preserve $H$. This proves free variation on $F$.

If $B=\{i,j\}\in H$ with $i,j\in V$, let $a,b,c,d$ count the rows with patterns $00,10,01,11$ on this pair. Adding $B$ gives $a\le d$. Summing the two frequency bounds gives $d\le a$. The injection is onto. For any $X\in H$, apply surjectivity to $X\cup B$ to obtain $X\setminus B\in H$.

For any set $B\subseteq V$ removable from every row this way, the map $X\mapsto(X\setminus B,X\cap B)$ gives
$$
 |H\cap2^V|\le |H\cap2^{V\setminus B}|\,2^{|B|}.
$$
Thus internal density cannot decrease on deleting $B$. The marked frequency hypotheses on the remaining columns still refer to the same $H$. [Lean for singletons](../formal/Frankl/BalancedPairs.lean) · [Pairs and density](../formal/Frankl/PairRetraction.lean)

## 4. At most one pair remains

Delete $F$ from the marked set. On the remaining $N$ we have density at least $5/18$ and no singletons. We show by induction that for any such marked set either $|N|\le1$ or $|N|=2$ and $N\in H$.

For $|N|\ge2$ Section 2 gives an internal pair $B$. Apply induction to $W=N\setminus B$ using Section 3. In every row $X\in H\cap2^N$ the part $X\cap B$ belongs to $H$. Indeed if $|W|\le1$, the row $X\setminus B$ lies in $W$ and must be empty since there are no singletons. In the other case $W$ itself is a pair in $H$, so we can remove it from $X$.

Consequently $X\cap B$ is either empty or $B$. If $W$ is nonempty, its internal family has density at most $1/2$ by the induction alternatives and the absence of singletons. Hence
$$
 |H\cap 2^N|\le 2|H\cap 2^W|\le 2^{|W|}=2^{|N|}/4,
$$
a contradiction. Thus $N=B$. The table now follows by varying $F$ freely, using the empty row and the pair when present. [Lean induction](../formal/Frankl/TwinRemainder.lean) · [Exact internal description](../formal/Frankl/DenseEquality.lean) · [Counts and product](../formal/Frankl/MarkedGap.lean)
