# Which integer multiples realize every admissible bias?

**AI research draft without independent human peer review.** [中文证明](multipliers-zh.md) · [Exact ties](neutral.md) · [Lean classification](../formal/Frankl/UniversalCriterion.lean) · [Calculator](multipliers.py) · [Checks](verification.md#ties-and-multipliers)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-frequencies.html) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1) · [PDF](../docs/fc-frequencies-v1.pdf)

Fix a finite union-closed family $P\subseteq 2^V$. An extension $H$ is finite and union-closed, may use new columns, and has $H\cap2^V=P$. On marked columns the bias is $b_i(H)=2|\{X\in H:i\in X\}|-|H|$. An integer target $z$ is **admissible** if
$$
 z_i\ge0\quad(\{i\}\in P),\qquad z_i+z_j\ge0\quad(\{i,j\}\in P,\ i\ne j).
$$
Every attainable bias satisfies these inequalities, by adding the indicated short rows. A **universal multiplier** is a positive integer $M$ such that every admissible $z$ has an extension with $b(H)=Mz$ on $V$. The extension may depend on $z$.

## 1. Complete list

The zero target requires all marked columns to tie. Thus $P$ must satisfy the [eligibility criterion](atoms.md). By the [exact tie theorem](neutral.md), this requirement is equivalent to having an extension with every marked bias nonpositive. Assume eligibility for the rest of the proof.

Use the decomposition $V=S\sqcup Q\sqcup W$ from the exact tie theorem. There are $s$ singleton blocks on $S$, $p$ genuine pairs on $Q$ and $t$ uncovered columns in $W$. Put $L=S\cup Q$, $k=2^s$ and $r=\max(p-2,0)$. For an integer $d\ge0$ define
$$
 G_d=\left\{\sum_{j=0}^d c_j2^{d-j}3^j:c_j\in\mathbb Z_{\ge0}\right\}.
$$

**Theorem.** The following table gives exactly the positive universal multipliers.

| Blocks | Condition on $M$ | Smallest $M$ |
| --- | --- | --- |
| $p\ge1$ | $M\in 2kG_r$ | $2^{s+1+r}$ |
| $p=0,\ t\ge2$ | $2k\mid M$ | $2^{s+1}$ |
| $p=0,\ t=1$ | $k\mid M$ | $2^s$ |
| $p=t=0$ | $2^{\max(s-1,0)}\mid M$ | $2^{\max(s-1,0)}$ |

For example let $P$ consist of all unions of four disjoint pairs on eight columns. Then $M$ must be a nonnegative integer combination of $8,12,18$. The smallest one is $8$. The value $22$ fails, $26=8+18$ works, and **every even integer from 24 onward** works. This concerns all admissible targets at once. Individual targets can have smaller multipliers.

For each fixed $V$ of size $n\ge1$, the multipliers that work for **all** eligible $P$ are exactly the multiples of $2^{n-1}$. Indeed each minimum in the table is a power of two dividing $2^{n-1}$, and all multiples of a universal multiplier work by scaling the target. For sharpness take $P=2^{V\setminus\{i\}}$, with any $i\in V$. This has $s=n-1,p=0,t=1$ and witnesses its own eligibility. [Lean sharpness](../formal/Frankl/UniversalSharp.lean)

## 2. The obstruction from a single pair

Suppose $p\ge1$. Fix a pair $T=\{i,j\}$. For any extension with all other blocks at equality, we claim
$$
 b_i(H)+b_j(H)\in 2kG_r.\tag{1}
$$
Here equality means zero bias on each singleton and zero sum on each of the other pairs. Thus the endpoints of another pair may have opposite nonzero biases. Applying (1) to the target $Me_i$ gives the necessary multiplier condition.

The proof uses a factorization forced by equality. On every other pair, the map from $00$ to $11$ by addition is bijective. From a split row $10$ or $01$ first add the whole pair, then use the inverse. This allows deletion from any row. Singleton blocks can also be added and deleted freely.

Set $U=L\setminus T$. Group rows by their trace outside $L$, including all added columns and $W$. In each group take the projections on $U$ of rows of type $00$ on $T$, and likewise for $11$. Call these families $A$ and $B$ respectively. Adding $T$ gives $A\subseteq B$. Both are union-closed and allow every block of $U$ to be added and deleted. The contribution of this group to the pair sum is $2(|B|-|A|)$, since split rows contribute zero. [Lean count identity](../formal/Frankl/PairSlacks.lean)

Each nonempty such family is the **product** of its projections onto the individual blocks of $U$. Indeed one can delete all but one block from a row and then combine the projections by union. Each singleton has both states. Each other pair has $00$ and $11$ and may also have one or both split states. Consequently, if $A$ is nonempty, the two sizes have the form
$$
 |A|=k\prod_{\nu=1}^{p-1}a_\nu,\qquad |B|=k\prod_{\nu=1}^{p-1}d_\nu,\qquad
 2\le a_\nu\le d_\nu\le4.
$$
For $p=1$ the difference is a multiple of $k$ immediately. Otherwise telescope the two products. Each term after division by $k$ is a nonnegative integer times a product of $p-2$ factors in $\{2,3,4\}$. Replacing each $4$ by $2$ and multiplying the coefficient by two shows membership in $G_r$. When only $B$ is nonempty, absorb an entire factor in the coefficient if $p\ge2$. If both are empty the difference vanishes. Sum over groups to prove (1). [Lean product](../formal/Frankl/BlockToggle.lean) · [Nested counts](../formal/Frankl/PairProducts.lean) · [All traces](../formal/Frankl/SectionDifferences.lean) · [Obstruction](../formal/Frankl/PairObstruction.lean)

When $p=0$ and $t\ge1$, take the target $Me_v$ for $v\in W$. By the [singleton factorization](neutral.md#2-why-the-factor-and-the-parity-are-necessary), $k$ divides $M$. If $t\ge2$, comparison with another uncovered column forces $M/k$ even. When $p=t=0$ and $s\ge1$, take $Me_i$ on one singleton. The remaining $s-1$ singleton blocks are free, so $2^{s-1}$ divides $M$. The case of no marks imposes no condition. [Lean](../formal/Frankl/NoPairs.lean)

## 3. Reducing to positive directions

For eligible $P$ the attainable vectors form an additive monoid. In particular we can add a stable test, or any [neutral correction](neutral.md) vanishing on $S$, having sum zero on each pair, and satisfying
$$
 y_v=k(2a_v+w)\qquad(v\in V\setminus S) \tag{2}
$$
for a common $w\in\mathbb Z$. Write $z=z'+z''$ where $z'$ is a nonnegative integer vector supported on $L$ and $z''$ is neutral. Take $z'_i=z_i$ on singletons. On a pair put the entire nonnegative sum on one endpoint and zero on the other. Then $Mz''$ meets (2) for every $M$ in the table. If $2k$ need not divide $M$, there is at most one uncovered column and there are no pairs.

It suffices to realize $Me_i$ for $i\in L$. When $p\ge1$, by addition it suffices to use
$$
 M=2k g,\qquad g=2^{r-j}3^j,\quad 0\le j\le r.
$$
The constructions first give a family on $L$ closed under unions and under adding each whole block. We pad it by including all rows meeting $W$. As in the [proof of exact ties](neutral.md#4-reaching-every-neutral-vector-in-1), this gives a stable test with unchanged biases on $L$ and constant bias $2^{|L|}$ minus the size of the starting family on $W$.

## 4. An extra row realizes a generator

For a target on a pair $T=\{i,j\}$ with $p\ge2$, select a different pair $R=\{a,b\}$. The following five rows on the two pairs are closed under union and adding either pair.
$$
 \varnothing,\quad T,\quad R,\quad T\cup R,\quad T\cup\{a\}.
$$
The first four give zero biases. The last contributes $(1,1,1,-1)$ in the order $i,j,a,b$. Take the product with $2^S$ and the remaining $p-2$ pairs. On each of those pairs choose either $00,11$ or $00,10,11$, with the sizes multiplying to $g$. This makes the bias sum on $T$ equal to $2kg=M$ and leaves all other blocks at equality. If $p=1$, simply require $T$ present and use $2^S$.

After padding, this bias has all singleton entries zero. Hence it satisfies (2) by the singleton factorization. So does $Me_i$, and the difference is neutral. Add the difference to obtain $Me_i$. [Five-row construction](../formal/Frankl/FiveRows.lean) · [Realizing one endpoint](../formal/Frankl/PayingPair.lean)

For $i\in S$ with $p\ge2$, require $i$ present, leave the other singletons free, use $00,11$ on two pairs and realize the $g$ choices on the others as above. The size on $L$ is
$$
 2^{s-1}\cdot4g=M .
$$
The bias on $i$ is $M$. The only other nonzero biases on $L$ occur on the three-state pairs. Each is $\pm M/3$, a multiple of $2k$ since in this case $3\mid g$. When $p=1$, use the two-state pair and take two copies of the padded test, giving $M=2k$. In both cases the bias on $W$ is a multiple of $2k$. The correction to $Me_i$ therefore satisfies (2) and is neutral. [Lean](../formal/Frankl/PayingSingleton.lean)

Finally if $p=0$ and $i\in S$, take all rows of $2^S$ containing $i$ and pad. The bias is $2^{s-1}$ on $i$ and on every uncovered column, zero elsewhere. Use enough copies for $M$ and correct all uncovered biases by (2). This proves the table. [Combination of directions](../formal/Frankl/RaySums.lean) · [Singleton case](../formal/Frankl/PureRays.lean)

## 5. Deciding membership and locating the last gap

In $G_r$ write $g_j=2^{r-j}3^j$. The relation $2g_j=3g_{j-1}$ lets us reduce all coefficients except that of $g_0$ to $0$ or $1$, working down from $j=r$. Parity determines the coefficient at $j=r$. Subtract that coefficient times $3^r$ and divide by two, reducing to $G_{r-1}$. This proves uniqueness of the reduced form and gives the decision algorithm, with $G_0=\mathbb Z_{\ge0}$.

The $2^r$ choices of the binary coefficients represent distinct residues modulo $2^r$, by the same parity recursion. They give the smallest representable number in each residue class when the coefficient at $g_0$ is zero. Their maximum is
$$
 \sum_{j=1}^{r}2^{r-j}3^j=3(3^r-2^r).
$$
Subtracting $2^r$ gives the last gap $3^{r+1}-4\cdot2^r$ for $r\ge1$. For $r=0$ the formula gives $-1$, consistent with no gaps. In Lean the [direct induction](../formal/Frankl/CoinReduction.lean) proves that every integer from $x$ onward belongs to $G_r$ if and only if $x+4\cdot 2^r>3^{r+1}$.

Run `python3 -IBS fc/multipliers.py 0 4 0 26` to obtain the generators and a representation of $26$. The four arguments are $s,p,t,M$. The calculator assumes eligibility. It classifies uniform multipliers and does not test whether a particular unscaled vector is attainable.

## 6. Explicit examples on four pairs

For the full family of unions of $p\ge2$ pairs, here is a short construction for a single generator on the first column of $T$. On the other $p-1$ pairs define two products $A\subseteq B$. The first factor is binary in $A$ and has three states in $B$. The remaining $p-2$ factors are identical, of product size $g=2^{p-2-j}3^j$. A test uses $A$ when the first column is absent and $B$ when it is present, independently of the other column of $T$. Its first two biases are $2(|B|-|A|)=2g$ and zero. The others are $2b(A)+2b(B)$. This is a stable test because $A$ adds into $B$ and both products allow adding whole blocks.

Mirror each of $A,B$ by swapping the two endpoints in every factor. Take each mirror separately with the two states $00,11$ on $T$. These two tests precisely cancel the remaining biases. The mirror of $A$ can be left out when $j=0$. Assign the tests distinct, equal-size nonempty tags, and use full marked cubes for all strict supersets of the tags. Combining the constructions for $8$ and $18$ gives $26$.

| First bias | Total columns | Rows | First column count | Count on each other mark |
| --- | --- | --- | --- | --- |
| 8 | 10 | 336 | 172 | 168 |
| 12 | 11 | 392 | 202 | 196 |
| 18 | 11 | 452 | 235 | 226 |
| 26 | 12 | 1540 | 783 | 770 |

The 336 rows in the first line arise from using the full marked cube on the top tag. For bias 8 the [sharp construction and classification](ninefold.md) reduce the size to 144 rows, still using only two new columns.

[Rebuild every row](multiplier_examples.py) · [Counts including the added columns](multiplier_examples.txt)
