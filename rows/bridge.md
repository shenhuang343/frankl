# From 653 to 701 using one interval on fifteen columns

**AI research draft without independent human peer review.** [中文证明](bridge-zh.md) · [Rank tails](boolean.md) · [Order method](orders.md) · [Two deletions](double.md) · [Verification](verification.md#one-interval-on-fifteen-columns)

We shorten the [proof of the 701-member bound](ten.md). For the fifteen-column case we need only the [five-edge lemma](directions-zh.md), two checks of fewer than 10,100 order labellings each, and a single entropy calculation on 24 odd sizes. The separate six-edge classification and seven-edge degree estimate can both be omitted.

**Theorem.** A strict counterexample to Frankl's union-closed sets conjecture has at least **701 members**, with at least three distinct nonzero incidence columns each of degree at least **350**.

## 1. Starting at 653

Assume strict failure. Minimize the number of rows $m$ globally, then the number of columns $n$, keeping the empty row. Use the [653-member result](https://hexagonmath.org/2612.10096v1) and its [fourteen-point input](fourteen.md). Then $m=2D+1\ge653$ and $15\le n\le D$. Throughout this section suppose $n=15$.

Fix a direction $i$. Retain the notation of [the intersection-order calculation](orders.md). In brief, $Q$ consists of the rows omitting $i$, the $e$ bases are the rows in $Q$ to which $i$ can be added, and $G$ is the projection after deleting $i$. The directional proof gives $e\ge5$. We exclude $5\le e\le9$ by the same signed score and the order of the complements of the bases, with three changes.

* Use $m_0=653$ for the score lower bound $v$ and $|Q|\ge327$ for the capacity. The pointwise prices apply at every $e\ge5$. The proof uses only the projection and deletion arguments through the [five-edge bound](directions-zh.md). The complete score and the prefix upper bounds are unchanged.
* A complete order gives $8T\le5149$. No singleton survives in $G$. For stops at $s=2,3$ the bounds are $5042+91\cdot2=5224$ and $4983+83\cdot4=5315$. All are below the smallest $v$ in the table below. Use the [internal charge and size bounds](orders.md#3-how-many-fibres-fit) starting at $s=4$. The rank-three inequality applies there since every pair contributes exactly zero to $c(K)$. Its constants are $A=12,B=5,u=4,q=75$, with $qB-8A>0$.
* Improve the count of groups lacking the empty trace as follows.

## 2. What a group must contain

Write $K$ for the internal family on the last $s$ positions and $R$ for one nonempty group of traces at a fixed exterior. Put $c(R)=\sum_{X\in R}(2|X|-s)$. Use the bounds $|K|\ge g\ge2$, $c(K)\ge c_0\ge0$, $\sum_R c(R)\le C$ and let $t$ be the number of groups. Set
$$
 w=s-2,\qquad h=wg+c_0,\qquad v'=w\lceil g/2\rceil+2,\qquad b=\lfloor(C-c_0)/2\rfloor.
$$
As $s\ge4$ we have $h\ge v'$ and $2v'-h\le w+4$.

Assign zero units to a group containing the empty trace. Then $w|R|+c(R)\ge h$, since the group contains $K$ and each extra row contributes $2|X|-2\ge0$. If the empty trace is absent, the [exit bound](boolean.md) gives $c(R)\ge2$.

* If a singleton is present, adjoining it to every member of $K$ gives at least $\lceil g/2\rceil$ distinct rows in $R$. Assign one unit. Then $w|R|+c(R)\ge v'$.
* If no singleton is present, $c(R)\ge4$. Two minimal rows suffice. A unique minimal row has size at least two and lies inside all rows and their subrows, so the exit bound suffices again if there are at least two rows. A group of size one consists of the top alone. Assign two units. Then $w|R|+c(R)\ge w+4\ge2v'-h$.

The internal group costs at least $c_0$ and is assigned zero units. Each unit elsewhere costs at least two. The total is at most $b$. Thus
$$
 ht\le w(m-e)+C+(h-v')b . \tag{1}
$$

Let $L$ bound the number of members of $Q$ per exterior as in [the order proof](orders.md#4-the-intersection-order-of-the-bases). Discard $L2^{14-s}<327$. On every case remaining, check
$$
 2Lw\le h,\qquad L\{w(653-e)+C+(h-v')b\}<327h . \tag{2}
$$
These conditions contradict $(m+1)/2\le |Q|\le Lt$ by (1) for every $m\ge653$. The first condition compares the slopes and the second compares values at 653.

| $e$ | [Lower sets](orders-early.txt) | [Representative subsets](ideals-early.txt) | Minimum $v$ | Largest possible $s$ by prices | Largest floor in (2) |
|---:|---:|---:|---:|---:|---:|
| 5 | 15 | 15 | 5442 | 6 | – |
| 6 | 56 | 56 | 5405 | 8 | – |
| 7 | 253 | 253 | 5416 | 8 | 216 |
| 8 | 1,351 | 1,344 | 5395 | 9 | 221 |
| 9 | 8,349 | 8,214 | 5358 | 9 | 326 |

The last column is the floor after dividing the second left-hand side in (2) by $h$. A dash indicates elimination before (2). The counts are retained labellings, including possible repetitions. Both traversals prove **at least ten edges in every direction** using 653 as their only size input. The [fifteen-edge conclusion](orders.md) is a later consequence once 685 is available.

## 3. Finishing the size bound

Assume $m\le700$. Then $m\le699$ by parity.

* For $n=15$ use the [ten-edge calculation](ten.md#2-a-single-seven-position-suffix) with $m_0=653$, $M=699$. The [seven free positions among twelve](../free/pairs.md) are valid up to 750 rows. Recompute both the row estimates and the total entropy tests on the entire interval. The coefficients, split and thresholds remain unchanged. Of 1,816 boxes, 532 close directly and 1,284 need the suffix. Of 10,272 low-count cases, 1,605 close by the initial entropy test. Two methods for affine minima give the [same record](bridge-suffix.txt).
* For $n\ge16$ use the [653–683 calculation](eighth.md) and [685–699 calculation](lift.md). In these two applications the lower bound on $n$ follows by case distinction. Both use the five-edge lemma. Neither calculation on this branch uses an exclusion of fifteen points.

No size remains. The [third-degree deletion argument](proof-zh.md#7-结论与度数) gives the stated degree conclusion. The general conjecture remains open.

[EarlyProjection](../formal/Frankl/EarlyProjection.lean) verifies the alternative group bound, its summation, (2) as a sufficient criterion, the short stops and the final case split assuming the indicated inputs. The [boundary argument](../formal/Frankl/StopRanks.lean) is now checked from the shadow condition. The section certificates, order search and entropy checks require further verification outside these statements. See the [reproduction commands](verification.md#one-interval-on-fifteen-columns).
