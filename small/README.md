# The first column and the last few sections

[中文证明](proof-zh.md) · [Density argument](../paired/README.md) · [First.lean](../formal/Frankl/First.lean)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

We give bounds of $1,6,19$ in dimensions $7,8,9$ respectively, **before dividing by the size of the cube**. These are bounds for a weighted score under the complete-order hypothesis below. They do not bound the size of every union-closed family in these dimensions.

## Notation and claim

Use the [ordering in the density proof](../paired/README.md). In particular $\mathcal D$ is the intersection-closed family of complements on $[n]$, its weights decrease under inclusion and $W(\varnothing)=1$. Write $\alpha=2^{-n}\sum_X W(X)$ and $t_i=2^{-n}\sum_X W(X)(2\mathbf1_{i\in X}-1)$. Suppose all columns are distinct, the order is complete, and $t_i\ge0$ for all $i$.

In section $s$ the earlier bits are present and bit $s$ is absent. Delete the first $s$ bits and take a weight level $W\ge u$ for $0<u\le1$. This gives an ideal of the section. Its shadow, the family of all subsets of these tails, has size strictly less than $2^d/3$ for $d=n-s$. Every nonempty ideal contains the empty tail. Count with unit weights and no normalization. Write

$$
  S(a)=\sum_X(a+2|X|-d)
$$

on the tails of this ideal. The quantity to be bounded is

$$
  2^n(\alpha+\sum_{i=2}^n t_i).
$$

At each level the first section contributes $S(1)$, each section $s\ge2$ contributes $S(s-2)$ and the top $[n]$, when present, contributes $n$. We prove the claimed caps at every level and integrate. Sections $n-1,n$ are empty.

## 1. A singleton in the second section

The first column occurs, since its bias is nonnegative and the empty row has positive weight. Suppose every row containing 1 contains $j$. The zero face of the shadow for $j$, viewed as sets missing $j$, is contained in that for 1. In fact every witness missing $j$ also misses 1. Both faces have the same ambient size, so the minimizing choice of 1 forces equality. A row missing 1 and containing $j$ would put $\{j\}$ only in the first column's shadow. Thus the columns coincide. Intersecting all rows containing 1 now gives $\{1\}\in\mathcal D$. See [First.lean](../formal/Frankl/First.lean).

In particular at every level containing the top, the second section is nonempty. The row $\{1\}$ gives its empty tail.

## 2. The first section on eight tail bits

For six and seven bits we use the bounds $-3,-2$ for $S(1)$ in the [paired proof](../paired/README.md), respectively. On eight bits the bound is $1$.

Here are the details of the new finite test. Sort the generator class sizes of the ideal into a list $1=j_1\le\cdots\le j_v$ of sum $k\le85$. The empty row has one generator. If there are other rows then every minimal nonempty row is a singleton. Its intersection with any row of $\mathcal D$ is empty or itself, and the columns are distinct. Such a singleton also has one generator. With a unique singleton, every other nonempty row contains it. Toggling it pairs the generators of those other rows. See [Atoms.lean](../formal/Frankl/Atoms.lean). Thus there are only three cases.

* The single entry $1$.
* Two ones followed by a list of even parts, possibly empty.
* Three ones followed by an arbitrary nondecreasing list of positive parts.

Use the [integer version of the two-cutoff bound](../layers/README.md), section 6, in dimension $d=8$. Set $f(k)=\sum_{0\le i<k}\mathrm{popcount}(i)$, $P(i)=8i-2f(i)$, $P_m(i)=P(i)-2(m-1)(i-64)_+$ and $c=\min(1,\min_{1\le i\le256-k}P(i)/i)$. For $1\le\ell\le16$, $q\in\{\ell,2\ell-1\}$ and $m\in\{1,2\}$ the contribution to an upper bound for $S(1)$ from an entry $j$ following entries of sum $h$ is

$$
 1+\left(1-c\mathbf1_{j\le q}\min(1,2-j/\ell)\right)\frac{2f(j)}j
 -mj\min(1/q,(1/j-1/\ell)_+)
 -\frac{P_m(h+j)-P_m(h)}{\max(j,\ell)} .
$$

As the sign sum is even, it suffices for some bound to give a total strictly below $2+(v\bmod 2)$. Both programs verify this on all **161,994,113** lists.

* [verify.py](verify.py) uses the cube of $\operatorname{lcm}(1,\ldots,256)$ as a common denominator. For fixed $k$, maintain an upper bound for every rule on every possible suffix of given parity. One can skip the least permitted next part or take it, flipping parity and adding its contribution. Each rule takes its own maximum over those options. If for each possible parity any one rule bounds the prefix plus every such completion, the branch is complete. Otherwise branch on the next part. A second recurrence counts the completions. This gives [65,874 terminal branches](verify.txt).
* [direct.cpp](direct.cpp) visits each list. It rounds upward the terms added and downward the amounts deducted at scale $10^7$. In particular $c$, the factor multiplying it, and their product are rounded down. All products fit in signed 64-bit integers. For example the sum of the nonnegative factors multiplying $c$ before scaling is at most $\sum_j(j-1)\le85$ over list entries, so their scaled product is at most $85\cdot10^{14}$. See [output](direct.txt).

## 3. Seven and eight points

The [previous small-dimension argument](../paired/README.md) gives at most $1$ or $4$ in total after the second section, excluding the top. For $n=7$ the second section has five bits and at most one triple and no larger row. This follows from its shadow cap of ten. Its sign sum is at most $-5+1=-4$ if nonempty. For $n=8$ the second section has six bits. With at least three rows use the [six-bit bound](../layers/README.md) $S(4/3)\le0$. With one or two rows use the empty row and the size cap of four. Either way $S(0)\le-4$ if nonempty. Counting the top with this penalty, or neither if the top is absent, gives upper bounds $-3+1+7-4=1$ and $-2+4+8-4=6$.

## 4. Nine points

The third section has $S(1)\le0$ from the same six-bit bound. Sections four through seven have individual caps $2,5,4,3$. To see the first, the five-bit shadow has at most ten points. Without a triple there are at most five pairs, since six pairs need at least four singleton subsets. Including the empty row, this gives at most $-3+5=2$. With a triple, its eight subsets leave room for at most one pair outside it. The triple cancels the empty row. Three internal pairs force three singleton rows by intersection. Two internal pairs force at least one. Thus in all cases the number of pairs minus singleton rows is at most two. The next section has shadow size at most five, allowing at most one pair, and with a pair at most three singletons. Its cap is $-1+3+3=5$. The last two caps follow from shadow sizes at most two and one.

The first two sections and the four caps cannot all be maximal at the same level. When that level contains the top, consider the seven-bit second section with $v$ rows. If its only row is empty the sign sum is $-7$. Otherwise choose a smallest nonempty row $X$ of size $m$. Its sign sum, meaning that of the whole section, satisfies

| $m$ | $1$ | $2$ | $\ge3$ |
|---|---:|---:|---:|
| $S(0)$ at most | $-5$ | $-4$ | $-3$ |

Indeed $S(1/2)\le0$ by the [seven-bit test](../paired/README.md), so $S(0)\le-v/2$. No row exceeds size five and at most one reaches five, since the shadow size is at most 42. For $m=1$, if $v\ge9$ we are done. For $3\le v\le8$ the largest possible sum is at most $-7-5+3+(v-3)$. Equality at $v=8$ requires five four-sets meeting pairwise in the same singleton, which cannot fit on seven points. For $m=2$ only $v\le6$ needs checking and $-7-3+3+(v-3)\le-4$ for $3\le v\le6$. For $m\ge3$ only $v\le4$ matters. The only way to exceed $-3$ at $v=4$ would require sizes $0,4,4,5$, impossible because the two four-sets have a nonempty proper intersection. At $v=3$ use $-7+3+1=-3$. For $v=2$ the estimates follow immediately from $-7+2m-7$.

All coordinates in $X$ have the same column among rows containing 1. Intersect such a row with $\{1\}\cup X$. The result lies in the second-section ideal and, after deleting 1, is either empty or $X$ by minimality. This saves at least $\min(2,m-1)$ from the four caps when $m\ge2$.

* Put $a=\min X$. If any $j\in X\setminus\{a\}$ is at most seven then section $j$ is empty. It requires $a$ and misses $j$.
* Otherwise all those $j$ are eight or nine. If $a\le5$, a nonempty sixth section would contain the empty tail, missing $j$ despite containing $a$.
* If $a\ge6$, section five has at most $4-m$ singleton rows, because its rows contain either all or none of $X$. Its cap drops to $6-m$.

Thus the second section and the four caps add up to at most $-5+2+5+4+3$. Adding one for the first and nine for the top gives **19**. At levels without the top the second section is nonpositive even if empty, giving at most **15**. See [the separate tail check](tails.py) and [output](tails.txt). This proves all three bounds.

## Reproduction

Run from the repository root.

```sh
python3 -IBS paired/verify.py
python3 -IBS small/verify.py
python3 -IBS small/tails.py
g++ -O3 -std=c++20 small/direct.cpp -o /tmp/frankl-lists
/tmp/frankl-lists
```
