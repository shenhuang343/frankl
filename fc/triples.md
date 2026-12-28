# Twelve extra points suffice for non-FC triple systems

**AI research draft without independent human peer review.** [中文](triples-zh.md) · [General bound](witness.md) · [Lean theorem](../formal/Frankl/TwelvePoints.lean) · [Verification](verification.md#triple-extensions)

Let $P$ be a collection of triples on a finite set of marks $V$. A union-closed family $F$ of distinct finite sets containing $P$ is an extension. We call $P$ Frankl-complete (FC) if every extension has a mark appearing in at least half its members. The new points in an extension are unrestricted.

**Theorem.** If $P$ is non-FC, then for any set $W$ of twelve new points there is an extension $F\subseteq 2^{V\cup W}$ with
$$
 2|\{X\in F:j\in X\}|<|F|\qquad(j\in V).
$$
The number of connected components is unrestricted. We do not determine the least possible uniform bound. The new points themselves can be abundant.

## 1. The input from the classification

Join triples that intersect. By [C. D. Long, Theorem 1, version 2](https://hexagonmath.org/pdf/2612.06648v2), the connected components of every non-FC triple system are copies of the following seven patterns. We list a vector $c$ in point order, its sum $T$, and a budget $M$ used below. Each digit in a triple stands for one point.

| Type | Triples | $c$ | $T$ | $M$ |
|:---|:---|:---|---:|---:|
| P1 | 123 | 1,1,1 | 3 | 3 |
| P2 | 123 345 | 1,1,3,1,1 | 7 | 21 |
| P3 | 123 345 567 | 2,2,6,3,6,2,2 | 23 | 69 |
| P4 | 123 345 567 789 | 8,8,23,11,27,11,23,8,8 | 127 | 261 |
| D2 | 123 124 | 3,3,1,1 | 8 | 24 |
| D3 | 123 124 356 | 6,6,5,2,2,2 | 23 | 69 |
| D4 | 123 124 356 678 | 46,46,42,14,17,35,12,12 | 224 | 477 |

Here is an independent way to check the classification input. A connected system can be built one triple at a time with each new triple meeting the part already built. FC persists on adding triples or marks. Starting with one triple, the [classification script](triple_class.py) continues from each new non-FC type on $n$ points by trying every new triple on $[n+2]$. Two fresh labels suffice. It [solves](components.py) and [checks](check_blocks.py) each decision by the [flow criterion](README.md). The least sorted list of incidence columns over all row orders is a complete isomorphism invariant on the support. The search stops after 471 additions, with the seven negative types above. Deletion tests on the positive extensions recover the seventeen minimal FC systems in Long's Table 2. The proof below and the Lean theorem start with arbitrary disjoint copies of the seven patterns. Unused marks can be omitted from every row.

## 2. Paying for tests on disjoint sets of points

Write $b_j(H)=2|\{X\in H:j\in X\}|-|H|$. Use a union-closed base $B$ containing the prescribed triples and $\varnothing$. A list of union-closed families $H$ on the marks, each containing $B$, works if at every mark $j$
$$
 S_j=\sum_{H\text{ in list}} b_j(H)\le0,\qquad b_j(B)+S_j<0. \tag{1}
$$
Repetitions count. If there are at most $\binom{12}{6}=924$ entries, give each entry a different six-element subset of $W$. Use $B$ at exterior trace $\varnothing$, each listed family at its assigned trace and the full cube on $V$ at every trace of size greater than six. All other traces are empty. Two different six-element subsets unite to a larger set, so the family is union-closed. Full cubes contribute zero at every mark. Equation (1) gives the claim. [Lean construction](../formal/Frankl/ListWitness.lean)

On disjoint supports let the product of two families consist of all pairwise unions, one row from each. For two working lists take the product of their bases. Concatenate their lists, multiplying each entry by the full cube on the other support. At a mark in the first support, the new balance of the base is its old balance times the size of the second base. The sum $S_j$ is multiplied by the size of the second cube. This factor is at least as large, and $S_j\le0$, so (1) is preserved. The same argument applies in the other direction. Thus **budgets add**. [Lean proof](../formal/Frankl/TestLists.lean)

For one pattern on $l$ points take $B$ to be all unions of triples, including the empty union. Let $H_i$ consist of all sets missing $i$ and all supersets of any prescribed triple through $i$. Put $a=|B|$, $h_i=|H_i|$ and $b_{ij}=b_j(H_i)$. We also allow the full cube as a test of size $2^l$ and balance zero. Every test contains $B$. A product of tests has size equal to the product of the sizes, and the balance divided by this size at a fixed mark equals the corresponding ratio in its factor.

## 3. Three lists for repeated copies

Use $B^m$ on $m$ copies of the pattern. Its balance at a copy of mark $j$ is $a^{m-1}b_j(B)$ for $m>0$. With zero copies the empty list works.

**Synchronous choices.** Give all copies the same test at a time. To use $u_i$ entries of type $H_i^m$ it suffices that
$$
 a^{m-1}\max(0,b_j(B))+\sum_i u_i h_i^{m-1} b_{ij}<0\quad\text{for every }j. \tag{2}
$$
This follows from the product formula. For P1 all $h_i=5$, every base balance is zero and the sum of the three test balances at each mark is $-1$, so three entries work for all $m$. In the other cases we use (2) only for small $m$. [Integer lists](triple_powers.json) · [Lean rule](../formal/Frankl/ParallelCopies.lean)

**One rotation on many blocks.** For the $c,T$ in the table put
$$
 Z(c)=\prod_i h_i^{c_i},\qquad R_j(c)=\sum_i c_i b_{ij}/h_i .
$$
For each pattern there is a positive common multiple $D$ of the $h_i$ with
$$
 D R_j(c)\le-1,\qquad Z(c)\ge D a^T. \tag{3}
$$
The least common multiple works. These small integer checks and the ones below are reproducible from the triples in Section 1. The formal calculation may include the full cube size in the common multiple.

Take $g\ge T$ and $m=qg$ with $q\ge1$. Form a list of length $g$ with $c_i$ copies of each $H_i$ and $g-T$ full cubes. Partition the $m$ components into $q$ blocks of size $g$. For each of the $g$ cyclic shifts assign the shifted list to **each** block and take the product over all $m$ components. Each product has the same size
$$
 U=\big(Z(c)\,2^{l(g-T)}\big)^q\ge D a^m .
$$
At every copy of mark $j$, the sum of the $g$ balances is $UR_j(c)\le-a^m$. Since $B^m$ contains $\varnothing$, its balance is strictly less than $a^m$. Hence (1) holds. We can handle **any multiple of $g$ at cost $g$**. [Lean rotation](../formal/Frankl/TestRotation.lean) · [Blocks](../formal/Frankl/CyclicGrid.lean)

**Two rotations on one block.** The following lists cover intermediate sizes in the two longest paths. Complete each vector to length $K$ with full cubes.

| Pattern | $K$ | $u$ | $v$ |
|:---|---:|:---|:---|
| P4 | 17 | 0,0,3,1,3,3,5,1,1 | 2,2,3,2,4,0,1,1,1 |
| D4 | 31 | 8,8,0,2,5,8,0,0 | 5,5,11,2,0,2,3,3 |

Counting full cubes in $Z$, we have
$$
 Z(u)R_j(u)+Z(v)R_j(v)\le -a^K \qquad\text{for every }j. \tag{4}
$$
For any $m\ge K$, add $m-K$ full cubes to both lists. Take all $m$ rotations of each on the same block of $m$ copies. This multiplies the left side of (4) by $2^{l(m-K)}$, so the sum is at most $-a^m$. This costs $2m$. [Lean proof](../formal/Frankl/ShortRotations.lean)

## 4. Uniform budgets

It remains to check that the budgets $M$ in Section 1 work for every number $m$ of copies. The following argument is also in [RotationCounts](../formal/Frankl/RotationCounts.lean) and [TemplateBudget](../formal/Frankl/TemplateBudget.lean).

* For P2, P3, D2 and D3 and $1\le m<T$, inequality (2) costs at most $12,44,22,49$ respectively, each at most $3T$.
* For P4 and D4 use $(T,K,M,N)=(127,17,261,107)$ and $(224,31,477,238)$. When $1\le m<K$, (2) costs at most 153 for P4. For D4 split the components as evenly as possible into two parts. Each has at most 15 copies, and (2) costs at most 238 for each part of size up to 17. If $4m+4<K$, a single application of (2) costs at most $N$. For $K\le m<T$ use (4) at cost $2m\le M$.

Now write $m=qT+r$ with $0\le r<T$ and $q\ge1$. If $q=1$ take $g=m$ in the single rotation. Otherwise set $g=T+\lfloor r/q\rfloor$ and $s=r\bmod q$. The decomposition
$$
 m=(q-s)g+s(g+1)
$$
costs at most $2g+1\le3T$. This finishes P2, P3, D2 and D3. For P4 and D4 it also suffices when $r<4q$, since $2T+7\le M$.

Suppose $r\ge4q$. If $r<K$ reserve $s$ copies and use the rotation on $qg$. Since $4s+4\le4q<K$, the cost is at most $T+\lfloor(K-1)/2\rfloor+N\le M$. If $r\ge K$ use
$$
 g'=T+\lfloor (r-K)/q\rfloor,\qquad s'=K+((r-K)\bmod q).
$$
The $qg'$ copies and $s'$ copies together cost at most $g'+2s'$. For $q=2$ this is at most $T+\lfloor(T-1-K)/2\rfloor+2(K+1)$. For $q\ge3$ use $g'\le T+\lfloor(T-1-K)/3\rfloor$ and $s'\le K+\lfloor(T-1)/4\rfloor-1$. Both bounds are at most $M$.

Finally $3+21+69+261+24+69+477=924$, as required. [Lean theorem](../formal/Frankl/TwelvePoints.lean) · [A separate computation using only 851 entries](verification.md#triple-extensions)

## 5. Any finite list of non-FC components

The same idea gives a constant number of new points whenever the components must come from a fixed finite list of non-FC systems of any ranks. For each type take tests containing the closure and integers $d_i\ge0$ with $\sum_i d_i b_{ij}\le-1$ for every $j$. These exist by the [single-face alternative](README.md) and [nonnegative inverse argument](witness.md#1-from-a-failed-test-to-small-integer-multiplicities), using the vector of ones in place of the target there.

Set $c_i=d_i h_i$. Then $R_j(c)\le-1$ and $Z(c)\ge a^T$ since $h_i\ge a$. This proves the rotation estimate directly with no denominator. For $m\ge T$ the decomposition above costs at most $3T$. For $m<T$ use a separate list of $(a+1)d_i$ tests of each kind per copy and concatenate. There are finitely many types, so the sum of these uniform budgets fits on some middle level of a fixed set of new points. This generalization is a written argument.
