# The quarter endpoint and all dense internal families without a strict majority

**AI research draft without independent human peer review.** [中文](endpoint-zh.md) · [Lean threshold](../formal/Frankl/SharpQuarter.lean) · [Lean classification](../formal/Frankl/QuarterProduct.lean) · [Independent checks](check_endpoint.py) · [Scope](verification.md#inclusive-endpoint)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-quarter.html) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1) · [PDF](../docs/fc-quarter-v1.pdf)

Let $V$ have $n$ marks. For a finite family of finite sets $P$, let $\langle P\rangle$ contain all unions from $P$, including the empty union. An internal row is a member contained in $V$. The other rows can use arbitrarily many additional columns.

**Theorem 1.** Suppose $n\ge5$ and $|\langle P\rangle\cap 2^V|\ge 2^{n-2}$. Every finite union-closed $H$ containing $P$ satisfies
$$
 \exists i\in V,\qquad 2|\{X\in H:i\in X\}|\ge |H\cup\{\varnothing\}|.
$$
The same condition on the given rows suffices. Thus a non-FC system has fewer than a quarter of all possible internal unions on **every** set of at least five of its marks. The example $\varnothing,123,124,1234$ [fails on four marks](../formal/Frankl/FourthSharp.lean). The general Frankl conjecture is still open in this work.

**Theorem 2.** Suppose $n\ge2$, $H$ is union-closed, $|H\cap 2^V|\ge 2^{n-2}$ and no mark occurs in more than half of $H$. Then $\varnothing\in H$. Put
$$
 F=\{i\in V:\{i\}\in H\},\quad R=V\setminus F,\quad P_R=H\cap 2^R.
$$
For every $X\in H$ and $Y\subseteq F$ one has $(X\setminus F)\cup Y\in H$. In particular $H\cap 2^V=2^F\times P_R$ under disjoint union. The list below is exhaustive. Each possibility occurs.

| Residual marks | Internal family on those marks |
|---|---|
| $0,1,2$ | $\{\varnothing\}$ |
| $2,3$ | $\{\varnothing,X\}$ with $X\subseteq R$, $|X|\ge2$ |
| $4$ | $\varnothing$, a pair, its complementary pair, and $R$ |
| $4$ | $\varnothing$, two distinct triples, and $R$ |

The [quarter proof](quarter.md) established Theorem 1 above a quarter and at equality for $n\ge7$. Separate [finite computations](verification.md#internal-density) already cover five and six marks and give the stronger six-mark bound of 15 rows. Here both endpoint cases follow analytically in Lean. No enumeration of union-closed families enters the proof.

## 1. A common reduction

We treat two possible failures together. One is a prescription on $V$ that fails to force a column in at least half the rows. Inserting the empty row into both prescription and extension preserves failure. The other is a union-closed family with every mark at most half, and **no** internal row of size one or two. We call this second situation clean. In the second case take its internal rows as the prescription. The empty row is present by the [quarter proof](quarter.md#8-strict-majorities-and-free-columns).

Write $B$ for the internal prescription after these reductions. It has no rows of size one or two, since either size by itself forces a half. Every subground $W\subseteq V$ of at least two marks satisfies
$$
 |B\cap 2^W|\le 2^{|W|-2}.
$$
Indeed a strict violation gives completeness on $W$ and, in the clean case, a [strict majority](../formal/Frankl/FourthEquality.lean). Thus $|B|=2^{n-2}$. First solve the two failures for five marks, then on six marks every deletion of one mark leaves at most seven rows.

For $i\in V$, write $B_i=\{X\in B:i\in X\}$, $\Gamma_i$ for its upper closure in $2^V$, and $m_i=|\Gamma_i|$. Choose one positive weight $q_i$ per mark, given below as a function of $m_i$. For the [single-face criterion](README.md#2-the-networks-and-their-cuts), fix $i$, put $U=V\setminus\{i\}$, $M=2^{n-1}$ and consider any increasing family $D\subseteq 2^U$ containing $\{X\setminus\{i\}:X\in\Gamma_i\}$. This includes every reflected complement used in [the earlier reduction](quarter.md#1-reduction-and-the-weights). Use unnormalized counts
$$
 h=|D|,\qquad r_j=|\{X\in D:j\notin X\}|,\qquad d_j=h-2r_j,\qquad
 s=\sum_{j\in U}d_j,\quad T=\sum_{j\in U} d_j^2 .
$$
All $d_j$ are nonnegative. A common mark has $d_j=h$. It suffices to prove
$$
 L=\sum_{j\in U}q_jd_j\ \ge\ (M-h)q_i. \tag{1}
$$
Such weights also eliminate the clean case by the [strict inequality for minimal rows](atoms.md#1-a-quantitative-strict-inequality).

Write $x=|B_i|$ and let $A$ consist of the nonempty members of $B$ avoiding $i$. Put $z=|A|=M/2-1-x$. For $j\in U$ let $Y_j$ be the upper closure in $2^U$ of rows in $A$ containing $j$, and $b_j=|Y_j|+|Y_j\setminus D|$. Then
$$
 x\le m_i\le h,\qquad
 m_j\ge b_j+\max(x-r_j,m_i-2r_j). \tag{2}
$$
The first part of $b_j$ counts rows without $i$. The second counts their copies with $i$ whose restrictions lie outside $D$. Inside $D$ at least $x-r_j$ of the original upper rows survive with $j$. Also, among the $m_i$ rows of $\Gamma_i$, each one absent from $\Gamma_j$ has a witness in $B_i$ omitting $j$. Deleting $j$ preserves that witness and leaves at most two preimages per row omitting $j$. This gives the second estimate.

## 2. Five marks

Use $q_j=2+\min(8,m_j)$ and $w=\min(8,m_i)$. Here $M=16$, $x\ge4$, $z=7-x\le3$, and every $q_j\ge6$. A row of $A$ missing $j$ must be the coatom $U\setminus\{j\}$. Thus $b_j\ge z-1$, and (2) gives
$$
 q_j\ge 8-r_j,\qquad q_j\ge 2+w-h+d_j,\qquad
 q_j\ge \min(10,2+w-h+d_j+b_j). \tag{3}
$$
If $b_j\ge z$ the first bound improves to $9-r_j$, and if $b_j\ge z+1$ to $10-r_j$.

Call $j$ deficient if $b_j<z$. Then $U\setminus\{j\}\in A$. For each $k\ne j$, that coatom and $U$ both belong to $Y_k$. Thus when $z\le2$ there is at most one deficient mark. If $j$ is common, the coatom lies outside $D$, so every $k\ne j$ has $b_k\ge\max(z,3)$. If $k$ too is common then $b_k\ge z+1$, since the coatom missing $k$ would give an extra copy for $j$ and prevent deficiency.

### Geometry

On a four-cube the edge bound gives $s\ge10$ for $h=5,6,7,9,10$, and $s\ge2(16-h)$ for $h\ge11$. If $h\le8$ and $s<12$, there is a common mark. Otherwise all four coatoms and $U$ occur. No singleton occurs, since it forces eight rows sharing its mark. Now $s=\sum_{X\in D}(2|X|-4)\ge4+4\cdot2$. Likewise for $h=4$, $s<10$ forces two common marks. At $h=9$, $s<12$ forces $d_j=7$ for some $j$ by reflecting the complement of $D$, which preserves the directional counts. For distinct marks $d_j+d_k\le8$ by counting rows containing both.

We have $T\ge4s-16$ and $T\ge6s-36$ by summing squares. For even $h$, all $d_j$ are even, so $(d_j-2)(d_j-4)\ge0$ gives $T\ge6s-32$. For $h=5$ with a common mark, $\sum(d_j-1)(d_j-3)\ge8$ gives $T\ge4s-4$. For $h=7$ we may keep the square at a specified $j$ and use $(d_j-3)^2\ge2(d_j-3)$ by odd parity.

### Paying the cut

Always
$$
 L\ge6s,\qquad L\ge(8-h/2)s+T/2.
$$
Replacing 8 by 9 in the second bound costs at most $\sum_{j\ \mathrm{deficient}}d_j$.

* For $h\ge10$ the floor $6s$ works. For $h=9$ it works if $s\ge12$. Otherwise $d_j=7$ gives $q_j\ge w$, so $L\ge7w+18$.
* For $h=4$, $s\ge10$ gives $L\ge72$. Below 10 the two common marks have combined price at least 18 by the extra-copy argument.
* For $h=5$ and $s\ge12$ the square bound suffices. Otherwise there is a common mark and the estimate with 9 loses at most $\max(5,s-5)$. Indeed if the common mark is deficient, all others are covered. Thus $L\ge(9-5/2)s+(4s-4)/2-\max(5,s-5)\ge78$, while at most 77 is due.
* For $h=6$ and $s\ge12$, even parity gives $L\ge80$. Otherwise a common $j$ has $q_j\ge8$, enough for $w\le5$. For $w=6$, if $b_j\ge2$ we have $q_j=10$. If $b_j=1$, $q_j\ge9$ and no other mark can be deficient since that would give $|Y_j|\ge2$. Each positive remaining direction has $d_k\ge2$ and $q_k\ge7$, giving $54+28$. If $b_j=0$ then $z=1$ and all other $b_k\ge3$. The positive directions there have $q_k\ge9$, giving at least $48+36$.
* For $h=7$ a common $j$ pays at least $7(2+w)$, and $6(s-7)\ge18$ finishes. Otherwise $s\ge12$ and $d_j\le6$ for every $j$. The square bound gives 72, enough for $w\le6$. For $w=7$ and $z=3$, (3) gives $L\ge4s+T\ge84$. For $z\le2$ the estimate with 9 loses at most one $d_j$. Using $T\ge6s-36+2(d_j-3)$ absorbs the loss and gives 81.
* For $h=8$ a common mark suffices alone. Otherwise $s\ge12$, $d_j\le6$, $T\ge40$. Only $w=8$ needs work. If no mark is deficient, $L\ge5s+T/2\ge80$. If $z=1$ and $j$ is deficient the other $b_k\ge2$ give $L\ge6s+T/2-2d_j\ge80$. For $z=2$ we have $q_k\ge4+d_k$ except for a loss of at most 1 at a single mark. Thus $L\ge4s+T-6$. For $z=3$ no loss is needed.

[Geometry](../formal/Frankl/SmallDirection.lean) · [Coatoms](../formal/Frankl/SmallLower.lean) · [Final cases](../formal/Frankl/QuintCenter.lean) · [Transfer](../formal/Frankl/QuintTransfer.lean) · [Five-mark consequence](../formal/Frankl/QuintConsequence.lean)

## 3. Six marks

Now $M=32$, $x\ge9$, $z=15-x$, $w=m_i$. The weight $q_j=Q(m_j)$ is given by

| $m_j$ | 9 | 10 | 11 | 12 | 13 | $\ge14$ |
|---|---|---|---|---|---|---|
| $Q(m_j)$ | 75 | 81 | 86 | 90 | 97 | 100 |

Deletion of two marks leaves at most four rows, and deletion of three leaves at most two. One such row is empty. Thus $t_j=|\{X\in A:j\notin X\}|\le3$, and at most one row of $A$ omits any specified pair. By (2),
$$
 m_j\ge\max(9,12-r_j,w-2r_j). \tag{4}
$$

If $j$ is common, $m_j\ge w+z-t_j$. For $k\ne j$, at least $t_j-1$ rows of $A$ avoid $j$ and contain $k$. They are outside $D$, and each has a distinct copy with $j$ in $Y_k$. Therefore
$$
 b_k\ge\max(z-3+t_j-1,3(t_j-1)).
$$
If $m_j\le13$ then $t_j\ge2+w-x$ and
$$
 m_k\ge \max(13,w+3)-r_k.
 \quad\text{If }m_j=12,\quad m_k\ge w+6-r_k . \tag{5}
$$

### No common mark, $h\le16$

All five coatoms and the full set occur and all rows have size at least two. If there are $p$ pairs, summing $2|X|-5$ gives $s\ge h+14-2p$. A pair forces three triples. Two distinct pairs share at most one triple. Thus at least one, two or three pairs force at least three, five or six triples respectively. It follows that $p=0$ at $h=9$, $p\le1$ at $10\le h\le12$, $p\le2$ at $h=13,14$, $p\le3$ at $h=15$, and $p\le4$ at $h=16$.

Using $q_i\le Q(h)$, the bound $75s$ suffices except at $h=10,11$ with one pair or $h=13$ with two. In the first two cases each endpoint of the pair occurs at least nine times, counting its eight supersets and the coatom missing the other endpoint. For $h=10$ this gives $d_j\ge8$ at price at least 86 on both endpoints. We have $75\cdot22+2\cdot8\cdot11\ge22\cdot81$. For $h=11$ it gives $d_j\ge7$ at price at least 81, with $75\cdot23+2\cdot7\cdot6\ge21\cdot86$.

For $h=13$ the two pairs meet, since disjoint pairs have $8+8-2=14$ supersets between them. Their common endpoint occurs at least $8+8-4=12$ times. Hence $d_j\ge11$, $q_j\ge86$ and $75\cdot23+11\cdot11\ge19\cdot97$.

### Common mark or large cut

The binary edge bound on the five-cube gives the following lower bounds.

| $h$ | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18–21 | 22–32 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| $s$ | 19 | 20 | 21 | 20 | 21 | 20 | 19 | 16 | 19 | 20 | $2(32-h)$ |

For $h\ge18$ the floor $75s$ suffices. At $h=17$ it suffices unless $s<20$. Reflect the complement to 15 rows. Without a common mark there, the preceding argument gives $s\ge23$. A common mark on the reflected side has $d_j=15$ here, so $m_j\ge11$ by (4) and $75\cdot19+11\cdot15\ge1500$.

Suppose $j$ is common on the original side, so $q_j\ge\max(90,q_i)$. For $13\le h\le16$, use $L\ge h q_i+75(s-h)$. For $h=11,12$ each other positive direction has $r_k\le5$.

* At 11 rows $q_i\le86$. The bound $11\cdot90+750$ suffices if $w\le10$, and $11\cdot97+750$ if $m_j\ge13$. Otherwise $w=11$ and $m_j=12$ so (5) gives at least 90 on all positive directions.
* At 12 rows $q_i\le90$. The same argument gives $12\cdot90+600$ for $w\le10$, $12\cdot100+600$ when $m_j\ge14$, and $12\cdot97+600$ for $w\le11$ and $m_j=13$. With $w\ge11$ and $m_j=12$, (5) gives at least 90 on all positive directions. Finally if $w=12$ and $m_j=13$, the other positive directions cost at least 81 so $L\ge12\cdot97+8\cdot81$.

For $h=9,10$, first suppose $s\ge h+12$. At 10 rows $10\cdot90+12\cdot75$ suffices. At 9 rows $9\cdot97+12\cdot75$ suffices if $m_j\ge13$. If $m_j=12$, (5) gives $m_k\ge11$ for each other positive direction.

If $s<h+12$, delete the common mark. On the resulting four-cube reflect the complement. Its size is $16-h$ with boundary below 12, so Section 2 forces a common mark $k$ there. Thus $d_k=16-h$ and $r_k=h-8$. For $h=10,w=9$ we already have $10\cdot90+750$. In all remaining cases the table lists the lower price at $k$ from (4) and (5), followed by the payment bound
$$
 75s+(q_j-75)h+(q_k-75)(16-h).
$$

| $(h,w)$ | $m_j$ | $q_k$ at least | $L$ at least | Due |
|---|---|---|---|---|
| $(9,9)$ | 12 | 100 | 1735 | 1725 |
| $(9,9)$ | 13 | 90 | 1728 | 1725 |
| $(9,9)$ | $\ge14$ | 86 | 1727 | 1725 |
| $(10,10)$ | 12 | 100 | 1800 | 1782 |
| $(10,10)$ | 13 | 86 | 1786 | 1782 |
| $(10,10)$ | $\ge14$ | 81 | 1786 | 1782 |

This proves (1) for both dimensions. Applying it to the internal unions and the extension with the empty set adjoined proves Theorem 1.

[Pairs](../formal/Frankl/PentagonPairs.lean) · [Boundary](../formal/Frankl/PentagonRange.lean) · [Weights](../formal/Frankl/SextetWeight.lean) · [Low cuts](../formal/Frankl/SextetLower.lean) · [Copies](../formal/Frankl/SextetCopies.lean) · [Face test](../formal/Frankl/SextetFaces.lean) · [Six-mark consequence](../formal/Frankl/SextetConsequence.lean)

## 4. The product and the exceptional trace

The [singleton deletion argument](quarter.md#8-strict-majorities-and-free-columns) gives the free factor $2^F$. The residual density is at least a quarter and no singleton remains. If a pair occurs, [deleting it](../formal/Frankl/FourthFree.lean) raises the density strictly above a quarter and leaves at most two marks. Otherwise the clean case just proved rules out five or more residual marks. This proves $|R|\le4$.

On three or four residual marks the density is exactly a quarter, since above it [the classification](quarter.md#8-strict-majorities-and-free-columns) leaves at most two. Thus there are two or four rows. In the four-mark case any pair forces its complement, by deletion and the above-quarter classification. Without pairs there must be at least two distinct triples, whose union is full. This gives the table in Theorem 2.

Every listed family except the last itself meets the frequency restriction. For the last, take marks $a,b,c,d$ and five new labels $1,\dots,5$. Use $\varnothing,abc,abd,abcd$ when no labels are present. When all are present allow every subset of the four marks. For every other used exterior, describe it by its **missing** labels.

| Missing labels | Allowed subsets of the marks |
|---|---|
| $\{1\}$ | $2^{abc}\cup\{abd,abcd\}$ |
| $\{2\}$ | $2^{abd}\cup\{abc,abcd\}$ |
| Any nonempty proper subset of $\{3,4,5\}$ | $\varnothing,c,d,cd,abc,abd,abcd$ |

These are all the other exteriors. Unions intersect the missing-label sets. Within a group the result stays there or has all labels. Between groups it has all labels. Each displayed family is union-closed and stable under the original internal rows. The size is $4+16+2\cdot10+6\cdot7=82$ with each mark in 41 rows. A product with a full cube adds any number of free marks.

The [Lean product theorem](../formal/Frankl/QuarterProduct.lean) proves necessity. The construction and the [integer checks](check_endpoint.txt) are separate. The checks visit all 168 and 7,581 upsets of the smaller cubes. They verify relaxations of (1) using (2) for five marks and (4)–(5) for six. Tight counts concern the relaxed inequalities and can include unrealizable data.
