# When a prescribed internal family forces a strict majority

**AI research draft without independent human peer review.** [中文证明](atoms-zh.md) · [Ordinary completeness](README.md) · [Lean criterion](../formal/Frankl/PatternCriterion.lean) · [Checks](verification.md#prescribed-internal-rows)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-frequencies.html) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1) · [PDF](../docs/fc-frequencies-v1.pdf)

Take a finite set $V$ of $n$ marked columns. The rows of a family are finite sets. A family on $V$ is **Frankl-complete** (FC) if every finite union-closed family containing it has some column in $V$ occurring at least half the time. The containing family may use new columns. On an empty set of marks no family is FC.

Fix a union-closed family $P\subseteq 2^V$. Here we prescribe **exactly** the rows with no new columns, so an extension $H$ must satisfy $H\cap2^V=P$. This distinction matters for a strict majority. If all internal rows could be added freely, the entire cube would have every column at exactly half.

Call singletons and pairs **short rows**. Set
$$
 L=\bigcup_{\substack{R\in P\\1\le |R|\le2}}R,\qquad W=V\setminus L,\qquad P_0=P\cap 2^W.
$$

**Theorem.** There exists a finite union-closed extension with exact internal family $P$ in which every marked column occurs at most half the time if and only if both conditions below hold.

1. For every short row $R\in P$ and every $X\in P$, $X\setminus R\in P$.
2. $P_0$ is not FC on $W$.

Whenever the conditions hold, the extension can be chosen with **at most $n^2+3$ new columns**, every column of $L$ at exactly half and every column of $W$ strictly below half. Conversely in any extension with no strict majority on $V$, every column of $L$ is at exactly half. This gives a decision procedure using one [ordinary FC test](README.md) on the columns that remain after deleting the short rows.

For example, if $P$ has no short rows then ordinary completeness of $P$ already forces a strict majority in every extension having precisely these internal rows. New columns can still occur more than half the time in the constructions below. The theorem does not decide Frankl's conjecture.

## 1. A quantitative strict inequality

For a family $H$ put $b_i(H)=2|\{X\in H:i\in X\}|-|H|$ and $L_q(H)=\sum_{i\in V}q_i b_i(H)$. Here $q_i\ge0$ and $q(R)=\sum_{i\in R}q_i$. An atom is a nonempty row minimal among the nonempty rows under inclusion.

Let $Q\subseteq 2^V$ have weights $q$ satisfying the [single-face inequalities](README.md#2-the-networks-and-their-cuts). Let $H$ be union-closed, contain $Q$ and contain $\varnothing$. Write $\mathcal A$ for the atoms of $H\cap 2^V$. Then
$$
 \boxed{\quad L_q(H)\ \ge\
 \sum_{\substack{R\in\mathcal A\\ |R|\ge3}}
 \left(1-\frac{2|R|-1}{2^{|R|}-1}\right)q(R).\quad}\tag{1}
$$
The gain can be summed even when the atoms overlap.

To see this, partition $H$ by the part outside $V$. Each family of internal traces is a stable test for $Q$ and contributes nonnegatively. Keep just the part with empty outside trace, namely $B=H\cap2^V$. We recall the needed step from the [weighted transfer proof](README.md#3-why-the-cuts-control-every-stable-test), which develops the generator argument of [Aguilera, Lemma 7](https://hexagonmath.org/pdf/2612.08211v1) and [Long, Lemmas 3 and 4](https://hexagonmath.org/pdf/2612.08301v2).

Take complements of $B$ in $V$ to form the intersection-closed family $C$. It contains $V$. The closure of $y\subseteq V$ is the smallest $X\in C$ containing $y$. There are $J_X$ generators $y$ with closure $X$. For each direction $j$, adding $j$ starting in class $X$ can lead to a different class $Z$. Call such a transition $X\to Z$ and write $h=|Z\setminus(X\cup\{j\})|$. The calculation of the entry sums in that proof bounds $L_q(B)$ below by the sum over $j$ and $Z$ of
$$
 q_j\sum_{X\to Z}\left(1-(2h+1)J_X/J_Z\right).\tag{2}
$$
Indeed the weight drop of this group of edges is $1-J_X/J_Z$, and the entry sums cost $2hJ_X/J_Z$. For each fixed $j,Z$ the sum in (2) is nonnegative. If $Z\setminus\{j\}\notin C$, each individual summand is nonnegative by $(2^h+1)J_X\le J_Z$.

Now take $Z=V$, an atom $R$ of size $r\ge3$ and $j\in R$. The singleton $\{j\}$ is absent from $B$ by minimality of $R$, so the individual bounds apply. For $X=V\setminus R$ and any generator $y$ of $X$, adjoining **any nonempty subset** $D$ of $R$ produces a generator of $V$. In fact any closed superset of $y\cup D$ must contain $X$. Its complement in $V$ is a row contained in $R$ and disjoint from $D$, hence empty. The parts $y,D$ can be recovered by splitting along $R$. Consequently
$$
 J_V\ge(2^r-1)J_X .
$$
Taking $D=\{j\}$ gives an actual transition $X\to V$ with $h=r-1$. Distinct atoms give distinct starting classes for that direction. Keeping just these terms in (2) proves (1). [Lean injection](../formal/Frankl/AtomGain.lean) · [Lean transfer](../formal/Frankl/AtomTransfer.lean)

Suppose now all atoms have size at least $k\ge3$. Choose a column of least weight from each atom and let $D$ be the set of chosen columns. Every nonempty row of $Q$ contains an atom, so $D$ meets it. For any $i\notin D$ in $V$, apply the face inequality for $i$ to the family of all supersets of $D$ in $V\setminus\{i\}$. Its entering boundary in each direction of $D$ equals its size, and the other entering boundaries vanish. Thus $q(D)\ge q_i$. This also holds when $i\in D$. Hence
$$
 \sum_{R\in\mathcal A}q(R)\ge kq(D)\ge kq_i.
$$
The coefficient in (1) is at least $2/7$ for every $r\ge3$, by induction. We get
$$
 L_q(H)\ \ge\ \tfrac{2k}{7}\max_{i\in V}q_i\qquad(V\ne\varnothing).\tag{3}
$$
If $\varnothing$ was missing, adjoin it first. Returning to $H$ increases the score by $q(V)$. Whenever $Q$ is FC we have a nonzero such $q$ by the [certificate theorem](README.md#1-the-criterion). This proves strict majority as soon as $H$ has no internal short rows. [Transversals](../formal/Frankl/AtomCover.lean) · [Strict majority](../formal/Frankl/StrictAtoms.lean)

## 2. Necessary conditions and the structure of the short rows

Assume every marked column is at most half. Adding an internal singleton pairs each row missing its column with a row containing it. The injection must be onto. For an internal pair $ij$, where $ij$ denotes $\{i,j\}$, adding the pair injects rows of type $00$ into those of type $11$. The sum $b_i+b_j$ is twice the difference of the two counts, in the order $11$ minus $00$. Thus both columns are exactly balanced and the injection is onto. Even for a row of type $10$ or $01$, first add the pair then use the inverse to delete both. Restriction to the internal rows gives condition 1. On $W$ there are no internal short rows, so (3) gives condition 2. [Lean](../formal/Frankl/ShortRows.lean)

For the converse assume both conditions. Repeated deletion gives $X\setminus L\in P_0$ for each $X\in P$. On $L$ there are disjoint blocks consisting of singletons in $P$ and pairs in $P$ neither of whose singletons belongs to $P$. Indeed if only one endpoint of a pair had its singleton, deletion would give the other. Two distinct remaining pairs sharing a column would also yield a singleton. Write $g(i)=i$ on singleton blocks and let $g$ exchange the two members of each pair block.

Every $X\in P$ contained in $L$ is a union of blocks, since a split pair would leave a singleton after deleting all other blocks. On rows using $W$, a pair may split. Write $r_i=|\{X\in P:i\in X\}|$. Adding and deleting a block gives a bijection between the rows avoiding the block and those containing it. Thus
$$
 r_i+r_{g(i)}=|P|,\qquad b_i(P)=r_i-r_{g(i)}\qquad(i\in L).\tag{4}
$$
If $W=\varnothing$, no pair splits and $P$ itself works. [Lean block structure](../formal/Frankl/ShortBlocks.lean)


## 3. Cancelling opposite biases

Suppose $t=|W|\ge1$ and write $m=|L|$, $D=2^{\max(m-2,0)}$. For each $i\in L$ use the test
$$
 B_i=2^V\setminus\{X\subseteq L:i\in X,\ g(i)\notin X\}.
$$
It is union-closed and contains $P$ by the block description. If $i=g(i)$ it is the entire cube. Otherwise exactly $D$ rows were deleted, and each column of $L$ other than the pair occurs in half of those rows. Thus for $j\in L$,
$$
 b_j(B_i)=D(\mathbf1_{j=g(i)}-\mathbf1_{j=i}).
$$
Start a formal sum of bias vectors with
$$
 v=D b(P)+\sum_{i\in L} r_i b(B_i).
$$
Equation (4) shows that $v$ vanishes on all of $L$. On any column of $W$ we have
$$
 v_j\le(m+1)2^n 2^m < A\,2^m,\qquad A=2^{n+m+1},
$$
using $m+1\le2^m$. [Tests](../formal/Frankl/PairLayer.lean) · [Cancellation](../formal/Frankl/LayerBalance.lean)

Condition 2 gives one union-closed test $T_i\supseteq P_0$ on $W$ per $i\in W$ and nonnegative integers $c_i\le2^{(t-1)^2}$ with
$$
 \sum_{i\in W}c_i b_j(T_i)\le -1\qquad(j\in W).
$$
Apply the [integer multiplicity argument](witness.md#1-from-a-failed-test-to-small-integer-multiplicities) with demand vector all ones, the bias of the one-row family $\{W\}$. Lift each test to
$$
 T_i^+=\{X\cup Y:X\in T_i,\ Y\subseteq L\}.
$$
It contains $P$ by the deletion property, is union-closed, has zero bias on $L$ and multiplies each bias on $W$ by $2^m$. Thus
$$
 v+\sum_{i\in W}A c_i b(T_i^+)
$$
is zero on $L$ and strictly negative on $W$. [Residual tests](../formal/Frankl/ResidualTests.lean) · [Combined sum](../formal/Frankl/ExactPlan.lean)

## 4. Realizing the sum with distinct rows

Keep one copy of $P$ with no new columns. There are $n+1$ further types of tests, namely $P$ with multiplicity $D-1$, each $B_i$ with multiplicity $r_i$ and each $T_i^+$ with multiplicity $Ac_i$. Each multiplicity is at most $2^b$ where
$$
 b=n+m+1+(t-1)^2.
$$
Use $b$ new columns and an additional set of $s$ label columns with $\binom{s}{u}\ge n+1$ for some $u>0$. Assign distinct labels of size $u$ to the types. For a type of multiplicity $a$, take an increasing family of $a$ subsets of the $b$ columns, for example the last $a$ in binary order. Unite every row of the test with each of these subsets and its label. For label sets of size greater than $u$ include every possible row on the other columns.

Two different labels unite to a larger label. With one label the product is union-closed, and each test contains the base $P$. The larger label sets contribute zero to every marked bias. Every added row uses a nonempty label, so the internal family remains exactly $P$. Taking $s=n+1,u=1$ gives
$$
 b+s=2n+m+2+(t-1)^2\le n^2+3
$$
since $n=m+t$ and the difference is $m(m+2t-3)\ge0$ for integers $m\ge0,t\ge1$. This proves the theorem. [Exact labels](../formal/Frankl/ExactLabels.lean) · [Extension](../formal/Frankl/ExactExtension.lean) · [Equivalence](../formal/Frankl/PatternCriterion.lean)

**Example.** Take $P=\{\varnothing,12,345,1345,12345\}$ on five columns, using strings for sets. Columns 1 and 2 occur three and two times respectively. Use one copy of the cube without $\{1\}$ and, for each $i=3,4,5$, one copy of all rows either missing $i$ or containing $345$. Use four distinct two-element labels on four new columns. All five larger labels get full cubes. This gives 256 distinct rows with counts $128,128,127,127,127$ and exactly the original five internal rows. The [separate program](check_atoms.py) checks every union in this example and checks the criterion for every union-closed family on one through four columns. [Output](check_atoms.txt)

## 5. Consequence for density

When the two conditions hold,
$$
 |P|\le2^{|L|}|P_0|.
$$
Indeed the part in $L$ and the projection onto $W$ determine a row. If no nonempty row remains in $P_0$ and $P\ne\varnothing$, every row of $P$ is contained in $L$. In this case $P$ is precisely all unions of blocks, including the empty union by deletion, and $|P|$ is a power of two. Hence for
$$
 1/4<|P|/2^n<1/2
$$
we necessarily have $|W|\ge3$ and a non-FC residual family of at least the same density. Any FC density threshold in this interval therefore also gives a strict majority threshold up to $1/2$ for exact internal rows. See [the application at $11/40$](sections.md#5-rigid-internal-densities), [Lean on blocks](../formal/Frankl/ShortAlgebra.lean) and [Lean on densities](../formal/Frankl/ResidualDensity.lean).
