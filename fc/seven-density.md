# The exact maximum for seven marked columns

**AI research draft without independent human peer review.** [中文](seven-density-zh.md) · [C++ checker](check_seven_density.cpp) · [Integer certificates](seven_density.weights) · [Output](check_seven_density.txt) · [Scope](verification.md#seven-column-maximum)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-seven-marks.html) · [Hexagon 2612.12142v1](https://hexagonmath.org/2612.12142v1) · [PDF](../docs/fc-seven-marks-v1.pdf)

Let $M_n$ be the largest size of a family $B\subseteq 2^V$ on $n$ marks that is **not Frankl-complete** (FC). Failure means that a finite union-closed extension exists in which every mark occurs strictly less than half the time. Any number of additional columns is allowed.

**Theorem 1 (computer-assisted).** $M_7=28$, with exactly one maximizer up to permutations. Number the columns $0,\ldots,6$ and encode a row $X$ by $\sum_{i\in X}2^i$. The maximizing family is
$$
  \boxed{\quad \{0\}\cup\{101,102,\ldots,127\}.\quad} \tag{1}
$$
Thus every nonempty row contains the two high bits, and the other five bits encode an integer at least 5.

For a prescription $P$ that can also use outside columns, form $B=\langle P\rangle\cap2^V$, counting all unions including the empty one. If $|B|\ge28$ and $B$ is not a copy of (1), every finite union-closed $H\supseteq P$ has some $i\in V$ with
$$
  2|\{X\in H:i\in X\}|\ \ge\ |H\cup\{\varnothing\}|.
$$
Indeed apply completeness of $B$ to this augmented extension. For internal prescriptions there is an equivalence, since adjoining unions and the empty set preserves failure. If $P$ has outside rows, these could impose further constraints.

Together with the [smaller enumerations](check_density.txt) this gives the table below. Only rows internal to the indicated marks count.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|
| $M_n$ | 1 | 2 | 4 | 7 | 14 | 28 |
| Maximizers up to permutations | 1 | 1 | 1 | 3 | 2 | 1 |

## 1. A witness and the test used for the upper bound

The [single-face criterion](README.md#1-the-criterion) tests weights $q_i\ge0$, not all zero. For each $i$, let $R_i$ consist of all supersets, within the remaining cube, of $X\setminus\{i\}$ for $i\in X\in B$. A test uses the whole face avoiding $i$ and an increasing family $D\supseteq R_i$ on the other face, with $i$ suppressed. Write $h=|D|$ and $d_j=2|\{X\in D:j\in X\}|-h$ for $j\ne i$. These $d_j$ are nonnegative by inclusion of the lower section in the upper one. The score is
$$
  q_i(h-2^{n-1})+\sum_{j\ne i}q_jd_j. \tag{2}
$$
One vector passing **all** these tests, with score at least zero, proves FC. Failure of FC is equivalent to one vector admitting a strictly negative test in **each** direction. See the [formal alternative](../formal/Frankl/FaceAlternative.lean) and [equivalence](../formal/Frankl/CompleteTest.lean).

Family (1) is closed under bitwise OR. With $q=(66,66,69,69,69,103,103)$, simply take $D=R_i$. The seven scores in order are
$$
  -2,\ -2,\ -21,\ -16,\ -16,\ -1,\ -1.
$$
This proves the lower bound. The same [Lean obstruction](../formal/Frankl/SevenObstruction.lean) is numbered from 1, with the empty row added by `zero_insert`. The proof of the upper bound below uses a separate exhaustive program.

## 2. Why the enumeration covers every case

Adjoin all unions and the empty row to a putative failure of size at least 28. This keeps the failure since one can do the same to an extension witnessing it. Thus assume $B$ is union-closed and contains the empty set. No singleton or pair can occur. Restriction to the rows **contained in** a smaller ground must still fail FC on that ground. The [quarter bound](quarter.md) and its [inclusive endpoint](endpoint.md) therefore give the following caps on the number of rows, including the empty one.

| Ground size | 3 | 4 | 5 | 6 |
|---|---|---|---|---|
| Cap used initially | 2 | 4 | 7 | 15 |

**Six columns.** The program generates every union-closed lower section with 6 to 14 nonempty rows under these caps. For every possible next row $x$ of size at least three it tries the rows in decreasing numerical order. The union of $x$ with a different earlier nonempty row has larger mask than $x$. It must already be present. The caps for one and two deletions are tested at insertion. The three-column cap follows from the size restriction. Recording only families with nondecreasing column counts loses no class. This gives 15,247 classes. Verified weights eliminate 14,236, including every class with 14 nonempty rows. The other 1,011 are retained with all their labellings. This step avoids assuming the value $M_6$ in the table.

**An upper section is small.** Take the vector for the negative tests above. All weights are positive, since (2) could not be negative at a zero weight. Choose $i$ of least weight and one of its negative tests. Now $n=7$ and
$$
  h+\sum_{j\ne i} d_j <64. \tag{3}
$$
The rows of $B$ missing $i$ number at most 14 by the six-column check, so the other section $U$ has at least 14 rows. Since $U\subseteq D$, $h\ge14$. All 7,828,354 increasing families on six columns can be generated as pairs of nested increasing families on five columns. Exactly 85,476 satisfy the size floor and (3). The checker verifies that each has at most 21 rows and lacks the empty row. The lower section therefore has at least $28-21=7$ rows, which explains the starting size for six columns.

**Subfamilies of $D$.** To list every union-closed $U\subseteq D$ of size at least 14, delete rows in increasing order of omitted masks. A current row $x$ can be deleted precisely when all its remaining proper subrows together have union different from $x$. Indeed a union of proper subrows equal to $x$ would also be obtained by a pair of remaining proper subrows, by taking a minimal such union and using current closure. To reach a specified $U$, all proper subrows still present when deleting $x$ belong to $U$ by the order of deletion. Hence they cannot generate the omitted row. Every admissible target is reached. The numbers of upper classes for sizes 14 through 21 are
$$
 1803,\ 1179,\ 587,\ 259,\ 92,\ 30,\ 7,\ 1.
$$

**Combining the sections.** Keep one labelling of each $U$ and try all labellings of each retained lower section $A$ with $|A|+|U|\ge28$. Test closure under unions of one row from each section. For every one-point deletion leaving at least seven rows, check that the result belongs to the six-column list retained above. Smaller deletions need no test. The search permits extra candidates. Every possible failure has a labelling among the candidates. To identify isomorphic copies, sort columns by degree, minimizing the integer $\sum_{x\in B}2^x$ over permutations within ties.

| Rows | 28 | 29 | 30 | 31 | 32 | 33 |
|---|---|---|---|---|---|---|
| Candidates | 3,505,442 | 874,466 | 162,391 | 22,789 | 2,216 | 114 |

## 3. Exact verification of positive certificates

For a given direction, deleting an allowed downset $E\subseteq2^{V\setminus\{i\}}\setminus R_i$ from the upper face leaves an admissible $D$. Conversely every admissible $D$ arises this way. Since the full cube has score zero, the test passes exactly when
$$
 \sum_{X\in E} b(X)\le0,\qquad
 b(X)=q_i+\sum_{j\ne i}q_j(2\mathbf{1}_{j\in X}-1).
$$
On the free vertices outside $R_i$, send each positive value to subsets, respecting the capacities $-b(X)$ at negative vertices. Every downset containing a source also contains its destinations, proving the inequality for every $E$ at once. The checker first tries direct allocation and on failure starts afresh with integral flow on downward edges. No floating-point arithmetic or optimization package is needed.

The default choice
$$
  q_i=\min(48,\max(32,|\{X\in B:i\in X\}|+|R_i|))
$$
passes for 4,561,673 of the 4,567,418 candidates. The [weight file](seven_density.weights) supplies the other 5,744 positive certificates and the earlier six-column certificates. Each line records the dimension, a hexadecimal family mask and decimal weights in the corresponding labelling. The checker verifies each vector before identifying its class. It rejects duplicates, unused certificates and uncovered classes other than (1). The bound $10^{13}$ per weight keeps the total flow at most $64\cdot7\cdot10^{13}<2^{63}$.

This leaves exactly (1). No larger union closure is possible in a failure, so the original family of size at least 28 must already equal this closure. This proves Theorem 1.

```sh
set -eo pipefail
g++ -std=c++20 -O3 -Wall -Wextra -Werror fc/check_seven_density.cpp -o /tmp/seven
/tmp/seven fc/seven_density.weights | diff -u fc/check_seven_density.txt -
```

## 4. The gap for strict majorities and seven equality cases

**Theorem 2.** Let $H$ be finite and union-closed, with no mark in more than half the rows. Write $P=H\cap2^V$. If $|V|=7$, then
$$
 |P|\le28\quad\text{or}\quad |P|\in\{32,64,128\}.
$$
At 28 there are **seven** possible internal families up to permutations. Here is the full list. In each line take the product with the full cube on the remaining marks. An interval of integers denotes every row mask in the interval.

| Marks before the product | Internal rows before the product | Choices |
|---|---|---|
| 5 | $0,x,27,\ldots,31$ | $x=19,23,26$ |
| 6 | $0,x,52,\ldots,63$ | $x=47,51$ |
| 6 | $\{0,13,14,15\}\times 2^{\{4,5\}}$ with masks 16 and 32 deleted | one |
| 7 | (1) | one |

Here the statements concern the **actual internal rows** of $H$. The exceptional six-mark pattern has a pair at masks combined as $16+32=48$. Its endpoints must both tie. Only the last line allows all seven marks to be strictly below half.

In fact the corresponding density bound holds for any number of marks provided at most seven marks are left outside the internal singleton and pair rows. The possible densities above $7/32$ are then $1/4,1/2,1$. The equality list at $7/32$ is the same with the free factor adjusted to the number of marks.

**Proof.** By the [strict-majority criterion](atoms.md) the singleton marks form a free factor. Remove them. The remaining pairs form $t$ disjoint blocks. Deleting any of the pairs preserves membership. The $w$ marks in no block carry a non-FC restriction $P_0$. All these claims apply with the empty row absent as well.

If $P_0$ has no nonempty row, then $P$ is empty or a product of the free cube and the binary choices on the blocks. This gives a power of two as the density in the nonempty case. Otherwise $w\ge3$. The fibre over the empty row after suppressing the free factor has at most $2^t$ rows, since pairs cannot split there. Each nonempty row of $P_0$ can have at most $4^t$ lifts. If the empty row is missing, it can still be adjoined to $P_0$ without making it FC. Therefore
$$
 \frac{|P|}{2^{|V|}}\le \frac{M_w-1+2^{-t}}{2^w}. \tag{4}
$$
At equality the empty row is present, $|P_0|=M_w$ and each nonempty fibre is full.

For $5\le w\le7$, (4) is at most $7/32$ and equality needs $t=0$. The table for $M_w$ gives the first two and last lines. For $w=3,4$ and $t=0$ the density is a multiple of $1/16$ at most $1/4$. For $w=3$ and $t\ge1$ the bound is at most $3/16$. For $w=4$ and $t\ge1$ it is at most $7/32$, with equality only at $t=1$. The unique four-mark maximizer and full nonempty fibres give the exceptional line.

**Realization.** Each maximizer has an extension in which the original marks have negative biases $2d_i-|H|$. Its internal rows cannot grow by maximality. For the exceptional pattern take such an extension on four marks, multiply by a full cube on the new pair and remove the two new singleton rows. Closure is preserved since a singleton is never a union of other rows. Both new marks tie. Each old bias becomes four times its former value plus two, still negative. Adding any free factor preserves the required signs.

The [independent construction](check_seven_traces.py) expands all seven examples. For each base $B$ it uses labelled copies of the tests with $D=R_i$ and one fully labelled cube. Give direction $i$ a disjoint group of labels. For $c_i$ copies, omit the nonempty masks $1,\ldots,c_i$ within this group, using all other labels. Intersections of omitted masks in one group are empty or still on the list. Between groups they are empty. Every test contains $B$ and is union-closed, which proves closure of the construction. The script checks all within-test unions, expands the actual rows, counts their biases and compares all relabellings. For example (1) uses
$$
  (c_0,\ldots,c_6)=(31,31,91,155,155,722,722)
$$
and gives **168,385 rows**, with biases $(-15,-15,-1,-1,-1,-1,-1)$. These are example sizes. No minimization is needed.

```sh
python3 -IBS fc/check_seven_traces.py | diff -u fc/check_seven_traces.txt -
```

The upper enumeration and the equality table are outside Lean. The unrestricted Frankl conjecture and the value of $M_n$ for arbitrary larger $n$ are left open by this argument.
