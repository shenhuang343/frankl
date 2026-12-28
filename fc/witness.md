# How many new points witness failure of Frankl-completeness?

**AI research draft without independent human peer review.** [中文](witness-zh.md) · [Criterion](README.md) · [Lean](../formal/Frankl/SmallWitness.lean) · [Code](extension.py) · [Verification](verification.md#finite-extensions)

Let $P\subseteq2^V$ be any prescribed system on $n=|V|\ge1$ marks. An extension is a finite union-closed family containing $P$. The system is FC on $V$ if every extension has an abundant mark, one in at least half its rows. An extension with all marks strictly below half can have abundant new points.

Write $a(n)$ for the least positive $s$ for which $\binom{s}{\lceil s/2\rceil}\ge n$. In particular $a(n)\le n$ and $a(n)=O(\log(n+1))$.

**Theorem 1.** If $P$ fails to be FC, it has a witnessing extension on at most
$$
 (n-1)^2+a(n)
$$
**new** points. One may prescribe the set of available new points in advance. In particular, $n^2+1$ points **in total** always suffice.

This gives a finite bound for realizing a failure, in addition to the [linear program for deciding FC](README.md). The proof uses one negative test at every mark, a common divisor in Cramer's rule, and shared labels for many copies of the tests.

## 1. From a failed test to small integer multiplicities

Write $b_j(H)=2|\{X\in H:j\in X\}|-|H|$. Put $K=2^{n-1}$. For **any** $H\subseteq2^V$,
$$
 \sum_j b_j(H)^2\le K^2. \tag{1}
$$
On the uniform cube the signs $2\mathbf1_{j\in X}-1$ are orthonormal. Their inner products with $2\mathbf1_H-1$ equal $b_j(H)/K$. Bessel's inequality proves (1). [Elementary expansion in Lean](../formal/Frankl/CubeSigns.lean)

Suppose $P$ is non-FC. The [alternative](README.md#4-a-common-certificate-or-one-obstruction-per-point) gives union-closed tests $H_i$ containing $P$ and $2^{V\setminus\{i\}}$ and a common $q\ge0$ with
$$
 M_{ij}=-b_j(H_i),\qquad Mq>0 .
$$
The off-diagonal entries are nonpositive by adjoining a singleton, so every $q_i$ and $M_{ii}$ is positive. If $Mx\ge0$ but $t=\min_j x_j/q_j<0$, at a minimizing $i$ one has $(Mx)_i\le t(Mq)_i<0$. Thus $Mx\ge0$ implies $x\ge0$. In particular $M$ is invertible and $M^{-1}$ is entrywise nonnegative. [Lean proof](../formal/Frankl/FaceMatrix.lean)

Take any union-closed $B$ containing $P$ and $\varnothing$ and contained in all $H_i$. The closure of $P$ under unions including the empty union works. In Lean we take the intersection of all eligible tests. Set
$$
 y_j=|b_j(B)+1|=|b_j(B\setminus\{\varnothing\})|.
$$
The absolute value ensures nonnegativity and preserves the norm and parity of the entries. Let $M_i$ denote $M$ with row $i$ replaced by $y^\top$. Every entry in a given row has the same parity. Subtracting the first column from all other columns shows that $\det M$ and every $\det M_i$ are divisible by $K$. By (1) every row has Euclidean norm at most $K$, so Hadamard's inequality gives $|\det M_i|\le K^n$.

Since $M^{-\top}y\ge0$, Cramer's rule yields
$$
 c_i=\frac{|\det M_i|}{K}\in\mathbb Z_{\ge0},\qquad
 c_i\le 2^{(n-1)^2},\qquad M^\top c=\frac{|\det M|}{K}y\ge y .
$$
Consequently
$$
 b_j(B)+\sum_i c_i b_j(H_i)\le -1 \quad(j\in V). \tag{2}
$$
This deals also with $c_i=0$ and negative initial balances. [Hadamard](../formal/Frankl/OrthogonalDet.lean) · [Divisibility](../formal/Frankl/ParityDivisor.lean) · [Cramer's rule](../formal/Frankl/IntegerCopies.lean) · [Application](../formal/Frankl/TestMatrix.lean)

## 2. Turning counts into distinct rows

Take disjoint new sets $W,L$ with $|W|=b$, $|L|=s$. Suppose $c_i\le2^b$, $r>0$ and $\binom{s}r\ge n$. Give each mark $i$ a distinct $r$-set $L_i\subseteq L$. Choose an increasing family $C_i\subseteq2^W$ of size $c_i$. For example order the subsets by their binary masks and take the last $c_i$, since adjoining a point never decreases a mask. Use the following rows.

* Include $B$ with no new points.
* For each $i$ include $X\cup Y\cup L_i$ for $X\in H_i,\ Y\in C_i$.
* For each subset of $L$ of size greater than $r$, include all its unions with subsets of $V\cup W$.

The first two kinds are compatible since $B\subseteq H_i$. Within one tag both factors are union-closed. Distinct tags unite to a larger tag, where every row is available. The last kind is closed under union with every row and contributes zero balance at each mark. Thus the displayed construction realizes (2). Taking $b=(n-1)^2$, $s=a(n)$ and $r=\lceil s/2\rceil$ proves Theorem 1. [Lean construction](../formal/Frankl/CodedWitness.lean) · [Finite ambient equivalence](../formal/Frankl/SmallWitness.lean)

More generally one can divide $c_i$ into chunks of size at most $2^b$, and give every nonzero chunk its own tag. For each $b$ one needs
$$
 \binom{s}{\lceil s/2\rceil}\ \ge\ \sum_i\lceil c_i/2^b\rceil .
$$
If all counts are zero, use $B$ alone. The [program](extension.py) minimizes $s+b$ in this scheme and breaks ties by the number of traces filled with a full marked cube. The bound on new points does not bound the row count by a polynomial.

## 3. The least counts for fixed tests

Start all counts at zero. Whenever the left side of (2) is nonnegative at $i$, increase $c_i$ by one. Given any solution $d$ of (2), at every step $c\le d$ coordinatewise. Indeed if $c_i=d_i$, the balance at $i$ is at most that for $d$, because all the other contributions there have nonnegative coefficients. Thus $i$ cannot be chosen. Induction proves the claim, and $\sum_i d_i$ bounds the number of moves. Every complete run produces the same vector, the componentwise least solution. This assertion fixes $B$ and the $H_i$. [Formal proof](../formal/Frankl/LeastCopies.lean)

The program batches successive increases of a count until the current mark becomes deficient in occurrences. For large systems it can replace the initial balances by the common upper bound $\min(2^{n-1}-1,2^{|P|}-2)$ for the closure including the empty union. Indeed that closure contains the empty set, has at most $2^{|P|}$ members, and at most $2^{n-1}$ contain any given point. In this mode the counts are minimal for the substituted bound. The actual initial balances may be smaller.

## 4. Fewer labels when links are small

For each $i$ let $s_i$ be the number of vertices used by its link after dropping members properly containing others. If the link is empty, take $s_i=0$. A singleton generator forces FC, so empty members of a link do not arise here.

**Theorem 2.** Another upper bound on the number of new points is
$$
 \sum_i s_i+\lceil\tfrac12\log_2 n\rceil+a(n).
$$
Take a minimizing cut on the used vertices at each mark, at the same $q$ as before, and its product with the free cube on $g_i=n-1-s_i$ vertices. The score remains strictly negative by the [product formula for the minimum ratio](components.md). The free coordinates have zero balance. Every entry of row $i$ of $M$ is divisible by $2^{g_i}$, so put $R_{ij}=M_{ij}/2^{g_i}$. This integer matrix has nonnegative inverse by the same argument as $M$. Its row $i$ has norm at most $2^{s_i}$. After dividing a row, some zero entries on free coordinates may have different parity from other entries, so we use the following target instead.

Write $R_i$ for $R$ with row $i$ replaced by all ones. Cramer's rule and Hadamard give
$$
 c_i=2^{s_i}|\det R_i|\le\sqrt n\,2^{\sum_j s_j},\qquad
 M^\top c=K|\det R|\mathbf1\ge K\mathbf1 .
$$
The initial balances are at most $K-1$ since $\varnothing\in B$, proving (2) again. Theorem 2 follows by Section 2. For a system of rank at most $k$, $\sum_i s_i\le k(k-1)|P|$. In particular this gives a linear bound when the rank is bounded and $|P|=O(n)$. For linear $k$-uniform systems with fixed $k\ge2$, [Long, Theorem 2](https://hexagonmath.org/pdf/2612.01186v1#page=2) implies that non-FC requires $k(k-1)|P|<(2^{k-1}-1)n$ on the support. Extra unused marks only increase the right side.

## 5. A 17-point extension for six quadruples

Take [the seven marks](uniform.md#1-six-quadruples) with
$$
 P=\{1245,1356,2356,3456,1237,1247\},\qquad P^+=P\cup\{356\}.
$$
The closure of $P$ including $\varnothing$, with the fixed tests from $P^+$, gives least counts $(47,47,72,26,72,56,23)$. Using six copy bits and five tag bits instead of 343 separate tags reduces the row count from 159,822 to 77,902 with the same eleven new points.

One can also vary the tests. Take the closure of $P^+$ including $\varnothing$ as $B$. Write $H_i$ for the test containing all sets missing $i$ and all supersets of members of $P^+$ that contain $i$. Use the counts
$$
 (29,29,44,16,44,34,14).
$$
For each $i$ split off a first chunk of 32 if needed. There are ten chunks. Assign the ten three-element tags on five points, in lexicographic order by increasing triples, to the chunks in order. Use five copy bits and the last masks as in Section 2. In the **last copy of the last chunk** at each of the following three marks enlarge $H_i$ by all supersets of the indicated sets.

| Mark | Additional sets generating the upper face | Original size | Enlarged size |
| ---: | --- | ---: | ---: |
| 1 | 136, 1246 | 85 | 92 |
| 4 | 1246, 2345 | 82 | 86 |
| 5 | 12567, 2456 | 86 | 89 |

Each enlarged family is union-closed, includes the old one and is placed at the maximal copy mask. Thus the union argument still applies. The base contributes 17 rows. The tagged tests contribute 17,608 and the six larger tags contribute $6\cdot32\cdot128=24,576$. The family has **42,201** rows. Every old mark occurs exactly **21,100** times. All ten new points occur strictly more often than half. [Construction and independent reconstruction from generators](seventeen.py) · [Counts](seventeen.txt)

Here is one way to search for such variants. At direction $i$ allow several tests containing $B$ and let $z_{iY}$ be the number deleting $V\setminus Y$ for $Y\subseteq V\setminus\{i\}$. The array is nonnegative, integral, increasing in $Y$, and zero outside the event of hitting every link member of $B$. Conversely its positive integer levels are increasing cuts, hence define nested tests. The number needed is $z_{i,V\setminus\{i\}}$. Their joint balance is linear in the array by the [cut formula](README.md#2-the-networks-and-their-cuts). Therefore one can search by integer linear programming and then check the proposed families directly. The 17-point calculation uses just the displayed data. The search does not establish a minimum over arbitrary extensions.

## 6. Running the construction

From the repository root run

```sh
out=$(mktemp -d)
f=fc/examples/six
python3 -IBS fc/extension.py "$f.json" "$f.blocks.json" > "$out/w.json"
python3 -IBS fc/check_extension.py --expand "$f.json" "$f.blocks.json" "$out/w.json"
python3 -IBS fc/seventeen.py
```

The first program accepts either [global](algorithm.md) or [component](components.md) certificates of non-FC. Its output describes the construction by counts, copy bits, tag bits and level. Split each positive count into maximal chunks in order and then a remainder if needed. Use the first available tags in lexicographic order of increasing lists. Tags use the low exterior bits. Within a tag take the final segment of copy masks of the specified size. Larger tags get full cubes. Use `--coarse` for large systems to avoid enumerating the base. The checker accepts this representation and verifies strict deficits by counting on the local blocks. Use `--expand` only on small exact reports to materialize the family and reconstruct its unions. [Tests and limitations](verification.md#finite-extensions)
