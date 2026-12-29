# Triple counts, a linear inequality and its equality cases

**AI research draft without independent human peer review.** [中文证明](triples-zh.md) · [Lean count](../formal/Frankl/TripleLimit.lean) · [Lean equality criterion](../formal/Frankl/TripleSlack.lean) · [Enumeration](check_quarter.py)

Let $P$ be a finite family with $m$ distinct rows, total size $w$ and support $S=\bigcup P$ of size $s$. Assume that on every nonempty finite $V$ some $i\in V$ satisfies
$$
 6|\{Y\subseteq V:\exists X\in P,\ i\in X\subseteq Y\}|<2^{|V|}. \tag{1}
$$
Every strict counterexample to Frankl's conjecture satisfies this [internal condition](truncation.md#1-internal-rows).

**Theorem.** On any $v\ge2$ points there are at most $v-2$ triples of $P$. If $P$ is union-closed then
$$
 w\ge4m-6.
$$
For $m\ge5$ equality is equivalent to $s=5$, $\varnothing\in P$ and exactly three triples. Consequently $w\ge4m-5$ from ten rows on. These statements have [formal proofs](../formal/Frankl/TripleSlack.lean) independent of the local certificates in [the mean size criterion](quarter.md).

## 1. Counting triples

No nonempty row has size below three by applying (1) to it. On any nonempty ground $V$ choose $i$ by (1). It lies in at most one triple contained in $V$. Indeed, two such triples have upper families of density $1/8$ each with intersection of density at most $1/16$. The union has density at least $3/16>1/6$. Removing $i$ and repeating down to two points proves the count.

Assume union closure, so $S$ itself is a row when $m>0$. Write $t$ for the number of triples. If $s\ge4$, counting each row relative to size four gives the identity
$$
 w+6-4m=(s-2-t)+4\mathbf1_{\varnothing\notin P}+
   \sum_{X\in P,\ X\ne S} (|X|-4)_+ . \tag{2}
$$
All terms are nonnegative. If $s\le3$, only the empty row and possibly one triple occur, which gives the same inequality.

Suppose equality holds with $m\ge5$. Then $s\ge5$, since on four points there can be at most two triples and only one quadruple. By (2) we have $t=s-2$, the empty row is present, and every proper row has size at most four.

If $s\ge6$, take three distinct triples. Color the three pairs by whether their union is the whole support or a proper row. Two pairs of the same color share a triple $X$. Two unions equal to $S$ would force both partners to be $S\setminus X$, since $|S\setminus X|\ge3$. Two proper unions would each have size four and contain $X$, so their union would have size at most five. It is a proper row, hence has size at most four, contradicting the triple count on this row. This proves $s=5$. Conversely at $s=5$ every proper row has size at most four. Thus the stated conditions suffice.

## 2. All equality cases

Work on $\{1,2,3,4,5\}$. Encode each triple by its complementary edge, giving a three-edge graph $E$. Encode the quadruples by their missing vertices, a set $D$. Always include the empty and full rows. The count is $5+|D|$.

* A vertex of degree at least three would put three triples on four points. Every vertex of degree two must lie in $D$ since two triples force their union. These requirements give the full union-closure test subject to the degree bound.
* At least one vertex $i$ has degree two. A point passing (1) on the full support must have degree two, since it belongs to at most one triple. Let $e$ be the unique edge avoiding $i$. The shadow at $i$ consists of one triple, the full row and quadruples whose missing vertices form $(D\setminus\{i\})\cup e$. Thus the test is that for at least one such $i$ this union has size at most three.
* On any four points choose a point in at most one of their at most two triples. Its shadow has size at most two. Smaller grounds pass as well. A witness remains valid when unused points are added to the ground by doubling the shadow and the cube size. Thus the tests suffice for all grounds.

The table gives one representative of each type up to permutation and its number of distinct labelled copies. Strings list vertices. The [check](check_quarter.py) tests all $\binom{10}3\,2^5=3840$ encodings both by the description and by direct closure and (1) on every nonempty subset. It takes the least encoding among the 120 permutations. The counts sum to 810, in 13 types. The single six-row type agrees with the [independent six-row classification](sharp.md#6-identifying-the-minimizer).

| $m$ | $E$ | $D$ | Copies |
|---:|---|---|---:|
| 6 | 12 13 45 | 1 | 30 |
| 7 | 12 13 24 | 12 | 60 |
| 7 | 12 13 45 | 12 | 60 |
| 7 | 12 13 45 | 14 | 60 |
| 8 | 12 13 23 | 123 | 10 |
| 8 | 12 13 24 | 123 | 120 |
| 8 | 12 13 24 | 125 | 60 |
| 8 | 12 13 45 | 124 | 120 |
| 8 | 12 13 45 | 145 | 30 |
| 9 | 12 13 23 | 1234 | 20 |
| 9 | 12 13 24 | 1234 | 60 |
| 9 | 12 13 24 | 1235 | 120 |
| 9 | 12 13 45 | 1245 | 60 |

## 3. Minimum mean gaps

Let $G=w/m-\tfrac12\log_2 m$. As a consequence of (2) and the [strict bound from ten rows](quarter.md), the least possible $G$ under union closure and (1), over all finite supports, is as follows.

| Constraint | Minimum | Equality needs |
|---|---:|---|
| $m\ge5$ or $m\ge6$ | $3-\tfrac12\log_2 6$ | $m=6,\ w=18$ |
| $m\ge7$ | $22/7-\tfrac12\log_2 7$ | $m=7,\ w=22$ |
| $m\ge8$ or $m\ge9$ | $10/3-\log_2 3$ | $m=9,\ w=30$ |

The first line also follows from the [five-certificate proof](sharp.md). At eight rows the exact minimum total size is 26, giving $G=7/4$. The strict comparisons between the last two displayed minima and $7/4$ follow from $\log_2 7\ge14/5$, $19/6<\log_2 9\le317/100$. The last two minima use [the 24 local estimates](quarter.md#2-the-split-and-the-certificates) to exclude all larger sizes. [Lean minima and witnesses](../formal/Frankl/QuarterMinima.lean). These examples all have abundant elements.
