# A free five among seven and a free six among eleven

**AI research draft without independent human peer review.** [中文证明](seven-zh.md) · [Transcript](seven.txt) · [Reproduction](verification.md#seven-and-eleven-points) · [Formal checks](../formal/README.md)

Let $\mathcal F$ be a finite union-closed family with nonempty union. Suppose every element occurs in strictly fewer than half the members. A set of columns is **free** if it contains no nonempty member of $\mathcal F$. This condition tests whole rows.

**Theorem.** Every seven columns contain a free five. Every eleven columns contain a free six. The size of the family is unrestricted. Neither minimality nor the presence of the empty set is required.

The first assertion uses a finite integer certificate. The implication from the first to the second is [proved in Lean](../formal/Frankl/Eleven.lean) and below. Both assertions constrain possible counterexamples. The general conjecture remains open.

## 1. Charges and a missing point

Choose columns $S$ and a list $P$ of required members contained in $S$. Group all rows by the part outside $S$. The restrictions to $S$ in any nonempty group form a union-closed family $H$ such that $X\cup A\in H$ for all $X\in H$ and $A\in P$.

Give the columns nonnegative weights with total $W>0$ and put $c(X)=2\sum_{i\in X} w_i-W$. It suffices to find one choice of weights for $P$ making $\sum_{X\in H}c(X)\ge0$ for every group. Summing over the groups contradicts $\sum_{i\in S} w_i(2\deg(i)-|\mathcal F|)<0$. Since the whole cube has charge zero, we may equivalently show that the missing sets have nonpositive total charge.

If $Y\notin H$, either every subset of $Y$ is missing, or the union of the members of $H$ contained in $Y$ is a proper subset of $Y$ and contains all required rows in $Y$. In the latter case some point

$$
 j\in Z_Y=Y\setminus\bigcup\{A\in P:A\subseteq Y\}
$$

is absent from all those members. All subsets of $Y$ containing $j$ are then missing. If $Z_Y$ is empty only the first case is possible.

## 2. Patterns on seven columns

Use the [local restrictions](README.md) checked in [local.py](local.py) and [stars.py](stars.py). There are no singleton or pair rows. The nonempty rows contained in any five-set have a common point whenever they exist. Each point belongs to at most two triples.

Suppose $|S|=7$ and no five-set is free. Every six-set is a row. Otherwise some point would be unused inside it and could join a free four on the remaining five points. The top is a row as well.

Take an inclusion-minimal list of nonempty rows such that every five-set contains one of them. Each chosen row must have a private five-set, one containing no other chosen row. Once the triples and quadruples are chosen, the remaining rows on the list are exactly the uncovered five-sets. Take the list together with all six-sets and the top as $P$.

[One enumeration](seven.py) starts with the empty partial list, adds one triple or quadruple at a time and checks the private sets, triple degrees and common points. It orders vertices by the two degrees and tries all permutations within each tie class. All tests are inherited by sublists, so extension up to relabelling is exhaustive.

[Another enumeration](seven.cpp) works with complementary blocks covering all pairs. It orders the possible blocks of sizes four and three and retains lexicographically least index lists under all $7!$ permutations. Each prefix of a least list is least. A permutation improving the prefix would improve the full list, since sorting the remaining images into it can only decrease its initial segment. Finally append the uncovered pairs.

Each program obtains **18,922** representatives. The numbers at depths 0 through 12, counting triples and quadruples, are

$$
 1,\ 2,\ 9,\ 41,\ 209,\ 884,\ 2755,\ 5273,\ 5626,\ 3118,\ 876,\ 122,\ 6.
$$

## 3. The seven-point certificate

The [integer table](weights/seven.txt.xz) gives weights for every pattern. We check $c(X)\le0$ through rank three and $c(X)\ge0$ above. Write $I=\bigcap H$. The top belongs to $H$. For any $i\notin I$, joining a member missing $i$ with the required $S\setminus\{i\}$ gives this six-set in $H$.

**Empty intersection.** Only missing four- and five-sets $Y$ need to be paid for. The table specifies nonnegative integers $\lambda_{Y,X}$ for $X\subseteq Y$, $|X|\le3$, with all omitted entries zero. Check

$$
 \sum_Y\lambda_{Y,X}\le-c(X),\qquad
 \sum_X\lambda_{Y,X}\ge c(Y),\qquad
 \sum_{X\ni j}\lambda_{Y,X}\ge c(Y)\quad(j\in Z_Y).
$$

For every missing $Y$, Section 1 guarantees one of the lower bounds uses only missing $X$. Sum these bounds and use the first inequality to respect the budget of each small set. The table contains 3,152,401 positive payments.

**A single common point $i$.** Start with all the six-sets containing $i$, the top and every possible nonpositive term containing $i$. The baseline is

$$
 (5W+2w_i)-(10W-32w_i)=34w_i-5W.
$$

For each five-set $Y$ containing $i$, earn $c(Y)$ if present. If missing, there is some $j\in Y\setminus\{i\}$ such that the pair $\{i,j\}$ and all three triples through it in $Y$ are missing. If every subset is missing we may take any such $j$. A pair is in ten five-sets and a triple in six. Thus each $Y$ contributes at least

$$
 \min\left\{c(Y),\
  \min_{j\in Y\setminus\{i\}}\left[
  -\frac{c(\{i,j\})}{10}
  -\frac16\sum_{k\in Y\setminus\{i,j\}}c(\{i,j,k\})\right]\right\}
$$

beyond the baseline. For each $i$ check that the baseline plus these fifteen gains is nonnegative after multiplying by 30.

**At least two common points.** For exactly two, check the sum on all five mandatory six-sets, the top and all possible nonpositive terms. With at least three common points the top pays for the at most one negative term.

This gives a nonnegative charge in every group and proves the seven-point assertion.

## 4. From seven to eleven

Suppose eleven columns $S$ contain no free six. Use all internal rows as $P$ and unit weights. Every set of size at least eight belongs to $P$. Otherwise a point unused within it would extend a free five among seven other points.

Fix $H$. For an eight-set $V\subset S$, let $d_i$ be the fraction of the $i$-sets in $V$ missing from $H$. We prove

$$
 11d_0+99d_1+385d_2+825d_3+990d_4+462d_5
 \ \ge\ 462d_6+990d_7+1320d_8. \tag{1}
$$

If $V$ is missing, all of its subsets are missing since $V\in P$, giving equality. Otherwise write $p=8d_7$, $q=28d_6$. Every missing seven-set has at least six missing six-subsets. Each six-set is counted at most twice, so $q\ge3p$. Within each missing six-set at least a fraction $i/6$ of the $i$-sets are missing. Uniform nested sampling gives $d_i\ge(i/6)d_6$. Hence the left side of (1) minus the right side is at least

$$
 \frac{6842q-20790p}{168}.
$$

For $q\ge3p+1$ the numerator is at least $6842-264p>0$. The case $p=q=0$ is immediate.

Suppose $q=3p>0$. Draw an edge between the two omitted points of each missing six-set. Equality forces each missing seven-set to have exactly six missing six-subsets and both endpoints $i$ of every edge to have $V\setminus\{i\}$ missing. The graph on these $p$ vertices is six-regular, so $p=7$ or $8$.

* For $p=7$ let $j$ be the only point with $V\setminus\{j\}$ present. Every $V\setminus\{i,j\}$ with $i\ne j$ is present. Choose a free five $T$ in $V\setminus\{j\}$. Some internal nonempty row lies in $T\cup\{j\}$ and contains $j$. Choose $i$ outside $T\cup\{j\}$ in $V$. Joining the row with $V\setminus\{i,j\}$ gives the missing $V\setminus\{i\}$.
* For $p=8$ each $i$ has a partner $j$ with $V\setminus\{i,j\}$ present. If $\{i\}$ were present so would be $V\setminus\{j\}$. Thus $d_1=1$. The previous estimate used only $d_1\ge1/7$, and adding $99(1-1/7)$ suffices.

Average (1) over $V$. The average of $d_i$ is the fraction of missing $i$-sets on $S$. Ranks eight through eleven consist of required rows, so their missing fractions are bounded by the missing fraction at rank eight. Their total positive coefficient is $825+385+99+11=1320$. Hence the sum of charges on all missing sets is nonpositive. This holds for every group and proves the eleven-point assertion.

The [integer replay](eleven.py) checks the 153 pairs of counts and the borderline cases. The [formal proof](../formal/Frankl/Eleven.lean) starts from the seven-point hypothesis and treats the rank counts, equality case, averaging and passage to column frequencies. The seven-point enumeration and the numerical tables are checked outside Lean.
