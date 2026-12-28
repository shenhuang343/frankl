# Deleting any two columns from a minimal sixteen-column counterexample costs at least seventeen rows

**AI research draft without independent human peer review.** [中文证明](double-zh.md) · [Rank tails](boolean.md) · [One projection](orders.md) · [Reproduction](verification.md#two-deleted-columns) · [Integer transcript](double.txt)

A strict counterexample is a finite union-closed family with nonempty union in which every degree is strictly below half the family size. Minimize the number of rows globally, then the number of columns, and keep the empty row. Call the resulting family $\mathcal F$. On deleting a column we identify equal rows. A group of $k$ equal images costs $k-1$ rows.

**Theorem.** If $\mathcal F$ has sixteen columns, deleting any two of them costs at least **17 rows**. If the first deletion costs 5, 6 or 7 rows, every second deletion costs at least **12, 11 or 11 rows**, respectively.

The proof starts from the [701-member bound without a fifteen-point exclusion](ten.md). It imposes no upper bound on the number of rows. Its two orders of bases come from different families. The family after the first deletion may already satisfy Frankl's conjecture.

## 1. Squares and the finite target

Write $m=|\mathcal F|=2D+1\ge701$. Delete $i$, then $j$, obtaining $G$, then $H$. Denote the respective losses by $r,t$ and their sum by $h$. As in [the directional argument (Chinese)](directions-zh.md), let
$$
 Q=\{A\in\mathcal F:i\notin A\},\qquad
 P=\{A\in Q:A\cup\{i\}\in\mathcal F\}.
$$
Use $Q',P'$ for the corresponding families in $G$ at $j$. Thus $r=|P|,\ t=|P'|$. Let $e_j$ count the original complete edges at $j$.

Each original $j$-edge projects to a $j$-edge. At most two edges have the same image, and two do precisely when all four bit patterns on $i,j$ occur over the same other coordinates. If there are $u$ such squares, then
$$
 e_j\le2t,\qquad e_j\le t+u,\qquad u\le|\{A\in P:j\in A\}|\le r-u. \tag{1}
$$
For the last inequalities each square contributes a distinct pair in $P$, with one row through $j$. We have $r,e_j\ge5$ by minimality.

| $r$ | excluded $t$ | extra hypothesis | least lower bound for $8T$ below |
|---:|:---:|:---|---:|
| 5 | 3–11 | none | 5643 |
| 6 | 3–10 | none | 5643 |
| 7 | 3–10 | none | 5638 |
| 8 | 4–8 | $e_j\ge r$ | 5675 |
| 9 | 5–7 | $e_j\ge r$ | 5643 |
| 10 | 5–6 | $e_j\ge r$ | 5595 |

The first three lines give the asserted second losses. For the total loss take the direction with fewer original edges first. Then $t\ge\lceil r/2\rceil$ and $r\ge11$ suffices immediately. The table excludes every smaller $r$ with $h\le16$. We now work only with the 35 pairs in the table, so $h\le17$. In particular $u\ge4$ in its last line.

## 2. Combining the projected degree bounds

For $z\ne i$ put
$$
 d_z=|\{A\in P:z\in A\}|,\qquad
 \alpha_z=D-\deg_{\mathcal F}(z)+d_z=D-\deg_G(z).
$$
From [projection and deletion (Chinese)](directions-zh.md), $\min\alpha_z\ge2$, every minimizer satisfies $d_z\ge2$, and $2\min\alpha_z\le r-1$. In particular
$$
 |Q|\ge(m+1)/2,\qquad |Q'|\ge(m+1)/2-r+2. \tag{2}
$$
For each of the fourteen remaining columns put $d'_z=|\{A\in P':z\in A\}|$. Then
$$
 b_z=|H|-2\deg_H(z)=1-r-t+2(\alpha_z+d'_z).
$$

On $M=\bigcup Q$ assign the first price $p_z=1-r+2d_z$, replacing $d_z=1$ by 3 in this formula. On $M'=\bigcup Q'$ assign the second price $p'_z=-t+2d'_z$. Both $P$ and $P'$ are nonempty. Union of a base with any missing row is a base, so $M\in P,\ M'\in P'$. Outside the respective union assign the cheapest price among columns nonconstant on the corresponding bases. These outside columns are identically zero on the corresponding missing rows and require no encoding bits.

We claim
$$
 p_z+p'_z\le b_z . \tag{3}
$$
The first price satisfies $p_z\le1-r+2\alpha_z$. Indeed $\alpha_z\ge r$ if $z\notin M$, and $d_z=1$ prevents $z$ from minimizing $\alpha$ so that $\alpha_z\ge3$. This proves (3) if $z\in M'$.

If $z\notin M'$, every occurrence of $z$ in $G$ requires $j$, but all $t$ upper endpoints at $j$ omit $z$. Thus $\alpha_z\ge\alpha_j+t$. Also $d_z\le d_j$. It follows that $p_z\le1-r+2(\alpha_j+1)$, allowing for the adjustment at $d_z=1$. At $d_z=0$ this follows from the minimum price, at most $1-r+2\min\alpha$. Since $P'$ has at least three distinct members, some column is nonconstant there, giving $p'_z\le t-2$. Adding proves (3) without imposing any minimality assumption on $G$.

## 3. Two capacities for the same exterior

Order $H$ by the [smallest shadow rule](fourteen.md). At a stop place the remaining set $S$ of $s$ columns last. Use the [signed score](orders.md)
$$
 8T=8(m-h)+8\sum_z b_z-8b_1-\tfrac52(b_2+b_3).
$$
At a stop put $K=\{X\in H:X\subseteq S\}$. Group $H$ by its trace $Z$ outside $S$, writing $R_Z=\{X\cap S:X\in H,\ X\setminus S=Z\}$. Count only nonempty groups and let $L$ be their number. Put
$$
 c(R)=\sum_{X\in R}(2|X|-s),\qquad N=|K|.
$$
Each group is union-closed, stable under union with $K$ and contains $S$. The [rank theorem](boolean.md) gives
$$
 0\le c(K)\le \sum_Z c(R_Z)=-\sum_{z\in S}b_z .
$$

Use $S\cup\{j\}$ as the interior for the first order and $S$ for the second. The **same exterior** is fixed in both. Associate triples $(x,v,l)$ and $(y,u',k)$ to the two orders. Here $x,y$ are lower bounds for the sums of the respective prices on $S$. The terms $v,u'$ bound the two contributions to $8T$ from below, including the constants $-8r,-8t$, respectively. Finally $l,k$ bound the numbers of rows of $Q,Q'$ available over any one exterior. In counting $Q$ we still allow $j$ to vary. We have
$$
 C=-x-y\ge\sum_Z c(R_Z),\quad 8T\ge8m+v+u',\qquad
 \frac{m+1}{2}\le lL,\quad \frac{m+1}{2}-r+2\le kL,\quad L\le2^{14-s}. \tag{4}
$$

Here is the construction. Use the [intersection orders and masks](orders.md) separately. Complement the bases in their union. The result is a meet semilattice with a bottom. Each nonzero node with a greatest proper predecessor requires a representative column. The complement of a missing row specifies a mask whose intersection with each principal ideal is principal. The values on the representatives determine the mask, hence all columns nonconstant on the bases. Use the actual prices of representatives and the minimum price for the other nonconstant columns. A representative attains this minimum even after adjusting $d_z=1$, since a reducible nonzero node has at least three proper predecessors.

Allow arbitrary bits on columns identically one on the bases. Their prices are $r+1,t$, respectively. If $a$ arbitrary bits lie in the interior and at most $w$ masks agree on fixed exterior representatives, take $2^a w$ for the capacity. The total number of masks times the number of assignments of all arbitrary bits must reach 351 or 343 respectively, by (2) with $m\ge701,r\le10$. At fixed interior representatives and $a$ we need only the smallest total number of arbitrary bits satisfying this test and at least $a$. Removing an extra bit replaces an exterior price by the minimum and leaves the capacity bound unchanged. The second enumeration tries every total.

Remove $j$ from the first interior sum by subtracting its largest price. In the $r=10$ case $4\le d_j\le6$, so $p_j\le3$ and we subtract at most 3. For $4\le s\le11$ assign the three discounts in decreasing order to the three most expensive exterior positions in each price list. Each list gives a lower bound even if its discount positions differ from those for the other list. For a complete ordering or short stop ignore the interior constraint, discard the globally largest first price and apply the discounts separately. This gives the global minima in Section 1.

Discard $x+y>0$ or a capacity too small even with every exterior. Within each list retain triples undominated in the direction of smaller price sum, smaller score and larger capacity. No pair survives for $s\ge12$. A list can also omit any interior sum already too high to be offset. The other price is at least $2-t$ or $5-r$ per column, minimized over its possible partners in Section 1.

## 4. The internal family

If $H$ has a singleton $\{a\}$, its preimage must be $\{i,j,a\}$, since $\mathcal F$ has neither singletons nor pairs. By union, at least half the rows of $H$ contain $a$ and each row containing it has a lift containing both $i,j$. If there were two singletons, use the first, then the second among rows avoiding the first. At least three quarters of $H$ would contain one or both. This implies $D\ge3(m-h)/4$, impossible with $m\ge701$ and $h\le17$.

A complete ordering gives $8T\le5149$. For a stop with $s\le11$ the [prefix bounds](orders.md) give
$$
 8m+v+u'\le P_s+(107-8s)N-8c(K). \tag{5}
$$
In order $s=1,\ldots,11$ use
$$
 5042,\ 5042,\ 4983,\ 4881,\ 4666,\ 4316,\ 3740,\ 2980,\ 2273,\ 1698,\ 2122.
$$
For $s=1$ no new row is contributed by the selection at two remaining positions. Any witness for the selected point would fill at least half its face and prevent its selection. For $s\le3$ use the global minima with $N\le2^s-s+1$ to obtain a contradiction. Only $4\le s\le11$ remain.

If $a_1$ counts singletons of $K$, apply [the rank theorem (3)](boolean.md) at rank two to get
$$
 s(s-1)(N-1-a_1)\le(2^s-1-s)\{c(K)+s+(s-2)a_1\},
 \qquad c(K)\equiv sN\pmod2. \tag{6}
$$
We use three cases. Call a group good if it contains the empty trace and bad otherwise.

### 4.1 No singleton in the internal family

Each pair $A\in K$ has a lift in $\mathcal F$ containing at least one of $i,j$. If no lift contains $i$ then $A\cup\{j\}$ is a triple of $\mathcal F$. List these exceptions for $i$ and form the other list by exchanging $i,j$. The lists are disjoint. By the [triple restrictions](../free/README.md) each has at most two entries and each point occurs at most twice across the lists.

If there are four entries and each point used occurs twice, every point in the union of the four triples lies in two triples. On the face through any such point the union of their upward closures has relative size at least $1/4+1/4-1/8=3/8$. Hence the [stop condition](boolean.md) holds on their union. Use all original rows internal to this union and apply the nonnegative charge inequality to each group over an exterior. The sum of degrees on the union would be at least half the product of its size and $m$, a contradiction.

If $X\in K$ contains a pair outside one exception list, then $X$ has a lift containing the corresponding deleted coordinate, by union. Call this a forced occurrence, meaning that such a lift exists. The [small enumeration](double_small.py) and [direct replay](paired_small.cpp) give the following facts.

* At $s=4$ and $N\ge11$, one coordinate has at least $N-2$ forced occurrences in $K$.
* At $s=5$, $N\ge16$ and $c(K)\le13$, one coordinate has at least $N-4$ forced occurrences in $K$.
* At $s=6$ and $N\ge23$ we have $c(K)>10$.

For the first two facts fix by relabelling the rows missing one point, then consider the other rows in decreasing size. All unions of each new row with earlier rows must be present. For each list count the internal rows containing no pair outside the list. Take the smaller count, then maximize over both lists and all families. The direct replay assigns forced coordinates to the pairs individually. On four and five columns the two enumerations retain 7 and 386 families and find maxima 2 and 4, respectively.

On six columns write $a,b,d,p$ for the counts at sizes one through four in the complement family. The original $K$ has the empty row, the top and no singleton. Thus
$$
 a+b+d+p\ge21,\qquad c(K)=4a+2b-2p,\qquad 2p\le c(K)+6.
$$
For the last inequality apply the [boundary estimate](boolean.md) to $K$ without the empty set, making every pair minimal. If $c(K)\le10$ then $p\le8$ and $b+2a\le13$. Fix the singletons and enumerate the pairs. Candidate triples and four-sets must have their intersections with known sets present. Join two candidates in a graph when their intersection is known or is a candidate triple. Enumerate cliques subject to the size restrictions. Once they are large enough test all intersections and the stop condition, continuing to larger cliques. None of the 18,151 intersection-closed candidates stops. The direct replay instead builds the original family by decreasing size with the same bound on $p$ and tests the upward closures directly.

### 4.2 A singleton and a row avoiding it with a nonzero lift

Suppose $\{a\}\in K$. If some $Y\in K$ avoids $a$ and has a lift containing $i$ or $j$, fix one such deleted coordinate. Each group with any row avoiding $a$ has a row avoiding $a$ with a lift through that coordinate, by adjoining the lift of $Y$. All rows of $H$ containing $a$ also have such a lift. Hence at most
$$
 D-\lceil(m-h)/2\rceil=\lfloor(h-1)/2\rfloor=:d
$$
groups have a row avoiding $a$. This bounds the number of good groups. At most $h$ rows of $Q$ have projections containing $a$. Each such projection has another lift through $i$, so all preimages missing $i$ can be charged to the loss. The same reasoning in $G$ bounds the corresponding number for $Q'$ by $t\le h$. By (2) and the two capacities,
$$
 (m+1)/2-r+2\le d\min(l,k)+h . \tag{7}
$$

### 4.3 A singleton and only zero lifts away from it

Split $K$ into $K_1$ containing $a$ and $K_0$ avoiding it. We have $|K_0|\le\lfloor N/2\rfloor$. The family $K_1$ is stable under union with $K$. Each row and all its subrows in $K_1$ contain $a$. Thus $c(K_1)\ge|K_1|$ by the rank theorem (2). All rows of $K_0$ are original rows. The nonempty ones have size at least three, with at most $\lfloor 2(s-1)/3\rfloor$ triples.

A lower bound on $c(K)$ is therefore $N-s-1$ less the following discounts. In increasing order from $j=3$ to $\lfloor s/2\rfloor$ place as many rows as possible at size $j$, discounting $s+1-2j$ per row. Use at most $\lfloor N/2\rfloor-1$ rows in total, with at most $\binom{s-1}{j}$ in each layer and the preceding cap on triples. This starts each nonempty row at charge one and allows the maximum possible shortfall on $K_0$. For $s=4,5,6$ we have $|K_0|\le2,4,10$, respectively. These give lower bounds on $|K_1|$, which is at most $2^{s-1}$.

## 5. The group and degree bounds

Given $N$ and $0\le c\le c(K)$ put
$$
 w=s-2,\qquad A=wN+c,\qquad B=w\lfloor N/2\rfloor+1,\qquad b=\lfloor(C-c)/2\rfloor.
$$
Here $N\ge2$ by (5) so $A\ge B$.

* A good group $R$ contains all of $K$, so $w|R|+c(R)\ge A$. Each extra nonempty row contributes $2|X|-2\ge0$.
* A bad group satisfies $c(R)\ge2$. If it has a singleton, adjoining it to all rows of $K$ identifies at most two at a time. Thus $w|R|+c(R)\ge B$. Count one unit for this group.
* A bad group without a singleton has $c(R)\ge4$. Two minimal rows contribute at least two each in the rank theorem (2). A unique minimal row is contained in every row and all its subrows. If the top is the only row, it contributes $s\ge4$. Count two units for this group, which satisfies $w|R|+c(R)\ge2B-A$ since $2B-A\le2$.

The empty exterior already costs at least $c$, leaving at most $b$ units in all. Therefore
$$
 A L\le w(m-h)+C+(A-B)b . \tag{8}
$$
At least $\max(0,L-b)$ groups are good. In Section 4.2 also require $L\le d+b$.

If Section 4.1 forces $f>0$ occurrences of a coordinate, each good group has at least that many. Take the corresponding internal lifts and join them with any lift of its empty trace. Each bad group has at least one, since its top can absorb every internal row. For a fixed coordinate distinct projections require distinct lifts. Section 4.3 gives the same conclusion with coordinate $a$ and $f\le|K_1|$. Thus
$$
 L+(f-1)\max(0,L-b)\le D . \tag{9}
$$

## 6. Finite tests and scope

For each pair of triples use (5) with $m\ge701$ to bound $N$ below and (6) with $c(K)\le C$ to bound it above. Select $c$ according to the three cases of Section 4. For the five-column case of Section 4.1 with $N\ge16$ test actual costs at most 13 and at least 14 separately. Use $f=N-4$ only for the former. At six columns and $N\ge23$ raise the bound to at least 11. Round all lower bounds on $c(K)$ up to the parity of $sN$.

At fixed $N$, (5) bounds $m$ above, then (8) bounds the number of groups. Fixing that number reduces (4), (5) and (7)–(9) to linear constraints on $m$. Test that the interval contains no odd integer at least 701. The other program starts at $m=701$ and enumerates odd values until even $N=2^s$ fails (5). It then tries $N$ and the actual cost, testing (8) and (9) at the least group count required by (4). The left sides are nondecreasing in the group count.

The [principal ideal](double.cpp) and [representative subset](paired.cpp) enumerations use the [two labellings for the fifteen-column argument](orders.md). Each retains at least one labelling of each possible order. Their 3,430 triples and 15 headers agree byte for byte. Of 31,756 pairs the [first integer check](double.py) has 86 branches left for the final group tests. The [other check](paired_check.cpp) tests 2,469,405 combinations including row count after initial screening. Both exclude all 35 loss pairs, as required.

[DoubleProjection](../formal/Frankl/DoubleProjection.lean), [SingletonLift](../formal/Frankl/SingletonLift.lean) and [DoubleBudget](../formal/Frankl/DoubleBudget.lean) cover square collisions, singleton uniqueness, summations for (8) and (9) and implications given the exclusion table. The [boundary input](../formal/Frankl/StopRanks.lean) follows from the shadow tests. The order enumerations, section prices and full chain of implications still involve steps outside Lean. See [verification](verification.md#two-deleted-columns).
