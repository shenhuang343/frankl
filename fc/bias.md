# Prescribing every marked count relative to half

**AI research draft without independent human peer review.** [中文证明](bias-zh.md) · [Ordinary FC](README.md) · [Strict majority](atoms.md) · [Lean equivalence](../formal/Frankl/ExactBias.lean) · [Finite bound](../formal/Frankl/NearColumns.lean) · [Checks](verification.md#exact-marked-biases)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-frequencies.html) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1) · [PDF](../docs/fc-frequencies-v1.pdf)

Fix a finite union-closed family $P\subseteq 2^V$, with $n=|V|\ge1$. A finite union-closed family $H$ of finite sets may use extra columns. Its **internal** rows are $H\cap2^V$. We will require these to equal $P$ exactly. Let
$$
 r_i(H)=|\{X\in H:i\in X\}|,\qquad b_i(H)=2r_i(H)-|H|\quad(i\in V).
$$
The integer $b_i$ is the number of rows containing the column minus the number missing it. These integers necessarily have the same parity, since they all agree with $|H|$ modulo two.

**Theorem 1.** The following conditions are equivalent.

1. $P$ is not Frankl-complete on $V$, so some finite union-closed family containing $P$ has every marked column strictly below half.
2. For **every** integer vector $z$ whose coordinates have the same parity there is an $H$ with $H\cap 2^V=P$ and $b(H)=z$.
3. There is an $H$ with $H\cap 2^V=P$ in which **each** marked column occurs exactly $(|H|-1)/2$ times.

The size of $H$ can depend on $z$. This prescribes the differences of the two counts in each column, with no prescription on the total number of rows. An extension can have many new columns above half. Only the columns in $V$ are controlled.

**Theorem 2.** In condition 3 the total number of columns, **including the original $n$**, can be bounded by
$$
 \boxed{\quad n^2+1\quad(n\ge13),\qquad n^2+6\quad(1\le n\le12).\quad}
$$
A more precise bound also works for condition 2. Put $K=2^{n-1}$, take integers $m,a,\ell,s,u$ with
$$
 m\ge1,\quad m^2\ge n,\quad a\ge0,\quad \ell\ge0,\quad
 2^\ell\ge n(a+1)m,\quad 1\le u\le s,\quad \binom{s}{u}\ge 2n+1 .
$$
For any $z$ as in condition 2 with $|z_i|\le aK$, it suffices to add
$$
 (n-1)^2+\ell+s \tag{1}
$$
new columns. The same bound works for condition 3 with $a=0$. The extra labels can be given in advance. We give two proofs of the realization, the second controlling its size.

## 1. Arbitrary increments of the right parity

A **stable test** is a union-closed family $B\subseteq2^V$ such that $X\cup Y\in B$ for every $X\in B,Y\in P$. Let $M$ be the set of all sums of finitely many vectors $b(B)$ from such tests, including the empty sum. Tests may be repeated.

The set of realizable vectors for exact internal family $P$ is
$$
 b(P)+M.\tag{2}
$$
Indeed, the rows of an extension with a fixed trace outside $V$ give a stable test on $V$. The empty outside trace contributes $b(P)$. For the converse keep $P$ and give every summand its own fresh column. Attach that column to all rows of the test. For every choice of at least two fresh columns include the whole marked cube. The resulting family is union-closed, since the test is stable under the base, and all the full cubes have zero bias. This construction uses sets with no multiplicities. [Lean addition and decomposition](../formal/Frankl/BiasAddition.lean)

Suppose $P$ is not FC. Then $M$ has a vector $y$ strictly negative in every coordinate, by decomposing any extension witnessing failure, including its entire internal part as a test. For each $i$, the family of all subsets of $V$ containing $i$ is a stable test with bias $K e_i$. Consequently
$$
 2^n z\in M\qquad(z\in\mathbb Z^V).
$$
Indeed choose an integer $t\ge0$ with $ty_i\le z_i$ for all $i$. Start with $2^nty$ and fill the remaining nonnegative multiples of $2^n$ using the indicated tests. For $x\in M$ we can now realize
$$
 -x=(2^n-1)x+2^n(-x)\in M .
$$
Thus $M$ is a group. [Lean](../formal/Frankl/BiasDirections.lean)

There is no singleton in $P$. Otherwise adding that singleton would prove completeness. The following stable tests are available.
$$
\begin{array}{c|c}
 \text{test}&\text{bias}\\ \hline
 2^V\setminus\{\varnothing\}&\mathbf1\\
 2^V\setminus\{\{i\}\}&\mathbf1-2e_i
\end{array}
$$
For the second test a union that equals $\{i\}$ would have to use $\{i\}$ as one of its inputs. Neither input can be that set. By subtraction $M$ contains $2e_i$ for every $i$, as well as $\mathbf1$. These generate all integer vectors of common parity. Since $b(P)$ has common parity, (2) realizes all of them. Taking $z=-\mathbf1$ proves condition 3, which in turn witnesses failure of FC. [Parity argument](../formal/Frankl/ParitySteps.lean) · [Equivalence](../formal/Frankl/ExactBias.lean)

## 2. One uniform negative step

We now control the number of copies. Use the [single-face alternative](README.md#4-a-common-certificate-or-one-obstruction-per-point) for failure of FC. It gives a test $T_i$ for every $i$, containing $P$ and the whole face missing $i$. The matrix
$$
 B_{ij}=-b_j(T_i)
$$
has nonpositive off-diagonal entries and $Bq>0$ for some $q>0$. Thus $B^{-1}$ exists and is entrywise nonnegative by the [minimum ratio argument](witness.md#1-from-a-failed-test-to-small-integer-multiplicities).

Put $R=2^{(n-1)^2}=K^{n-1}$. There are integers $D,c_i$ with
$$
 \boxed{\quad 1\le D\le R,\qquad 0\le Kc_i\le mR,\qquad
             \sum_i c_i b(T_i)=-D\mathbf1 .\quad}\tag{3}
$$
To see the equality, let $B_i$ replace row $i$ of $B$ by $\mathbf1^\top$. Set $D=|\det B|/K$, $c_i=|\det B_i|/K$. These are integers by subtracting the first column from every other column, since each row has common parity. The solution to $B^\top x=\mathbf1$ is nonnegative. Hence Cramer's rule gives $x_i=c_i/D$.

Every original row has Euclidean norm at most $K$, by [Bessel's inequality on the cube](witness.md#1-from-a-failed-test-to-small-integer-multiplicities). Thus $D\le R$ by Hadamard's inequality. Multiply the replacement row by $K/m$. Its norm is now at most $K$ since $m^2\ge n$. This yields $(K/m)|\det B_i|\le K^n$ and proves (3). [Lean proof](../formal/Frankl/CommonDrop.lean)

## 3. Matching the target

Write
$$
 z_i=w-2u_i,\quad -1\le w\le aK,\quad 0\le u_i\le aK,\quad w,u_i\in\mathbb Z .
$$
One can take $w=aK$ or $aK-1$ according to parity for $|z_i|\le aK$. For the target $-\mathbf1$ choose $a=0,w=-1,u_i=0$.

We have $|P|\le K$. For $n\ge2$ this follows from the [density bound](density.md) and for $n=1$ from the absence of a singleton. Put $p_i=r_i(P)+u_i$. Use $p_i$ copies of the cube missing the row $\{i\}$ for each $i$, together with the base $P$. At column $j$ their total bias is
$$
 2r_j(P)-|P|+\sum_i p_i-2p_j=\sum_i p_i-|P|-2u_j.
$$
The remaining adjustment is the **same integer** $U=w+|P|-\sum_i p_i$ at each column. Its absolute value is at most $E=n(a+1)K$. Indeed $p_i\le(a+1)K$, $w+|P|\le(a+1)K$ and $w+|P|\ge0$ unless $P$ is empty and $w=-1$. In that case $\sum_i p_i\le naK$.

Choose the least $h\ge0$ with $v=U+hD\ge0$. Then $h\le E$ and $v\le\max(E,D)$. Add $h c_i$ copies of each $T_i$ and $v$ copies of the cube missing the empty row. Their vector is $U\mathbf1$ as required. Since $K\le R$ and (3) holds, every multiplicity is at most
$$
 n(a+1)mR.
$$
In particular $h c_i\le E c_i\le n(a+1)mR$. [Lean counts](../formal/Frankl/BiasBudget.lean)


## 4. Using few new columns

Use $(n-1)^2+\ell$ copy bits and $s$ labels. The $2n+1$ test types receive distinct $u$-subsets of the labels. For multiplicity $p$, take the last $p$ bit masks in numerical order. Form every union of a test row, one of its selected masks and its label set. Retain $P$ with no new columns. Label sets of size greater than $u$ receive the full cube on the remaining columns.

This is the [finite witness construction](witness.md#2-turning-counts-into-distinct-rows) with the stability condition $X\cup Y\in T$ for $X\in T,Y\in P$. It works even for tests that omit some prescribed row. Within a label set the selected masks are closed under union. The union of two different labels of size $u$ has size greater than $u$. The full cubes add zero marked bias, and all added rows have nonempty labels. This proves (1). [Stable layers](../formal/Frankl/StableCopies.lean) · [Two lists](../formal/Frankl/TwoLists.lean) · [Exact counts](../formal/Frankl/ExactCounts.lean)

For $a=0$ and $n\ge13$, write $k=\lfloor(n-13)/2\rfloor$ and use
$$
 m=4+k,\qquad \ell=6+k,\qquad s=7+k,\qquad u=3 .
$$
The larger endpoint $14+2k$ is at most $(4+k)^2$ and satisfies
$$
 (14+2k)(4+k)\le 2^{6+k},\qquad 2(14+2k)+1\le\binom{7+k}{3}.
$$
These hold at $k=0$. The product grows by a factor of at most two at each step, and the binomial coefficient increases by at least 21. Since $\ell+s\le n$, the total number of columns is at most $n^2+1$. For $1\le n\le12$, take $m=\lceil\sqrt n\rceil$, $\ell=\lceil\log_2(nm)\rceil$ and the least $s$ with $\binom{s}{\lceil s/2\rceil}\ge2n+1$. In order of increasing $n$, the total bounds are
$$
 4,\ 9,\ 15,\ 21,\ 31,\ 42,\ 54,\ 68,\ 84,\ 104,\ 124,\ 146 .
$$
Each is at most $n^2+6$. [Lean arithmetic and final theorem](../formal/Frankl/NearColumns.lean)

## 5. Two examples with ten new columns

Here are two ways to achieve a bias of $-1$ simultaneously on seven marks. For each input let $P$ consist of all unions of the displayed rows, including the empty union. A digit string stands for a set.

| Generators | Internal rows | Total rows | Count on each mark |
|---|---:|---:|---:|
| [Pulaj](https://arxiv.org/pdf/1702.05947v2#page=19) · $23467,1234,1346,567,347$ | 14 | 44,403 | 22,201 |
| [Six quadruples](uniform.md) · $1245,1356,2356,3456,1237,1247$ | 16 | 43,371 | 21,685 |

For the six quadruples the [earlier construction](seventeen.py) also had 17 columns but added the internal row $356$. Both examples here keep the exact internal family. They use five label columns with $u=3$ and five copy bits. The improvement over the general bound uses a chain of nested tests for each direction. The counts are
$$
 (21,2,61,61,17,22,44),\qquad(31,31,47,17,47,36,15).
$$
Divide each chain into successive chunks of at most 32, taking a shorter first chunk if necessary. Both lists need exactly ten chunks. Each gets a different three-element label. Inside a chunk, use the tests in increasing order on the last masks in numerical order. If two masks are united, the resulting mask is at least as large as either, so the new test contains both old tests and hence the union of their rows.

The [construction and checker](signed_seven.py) specify the chains by adding a few rows at the ends of the tests from the [first](examples/pulaj.blocks.json) and [second](examples/six.blocks.json) certificates. All tests and all rows of both extensions are reconstructed and their closure checked. Each of the ten new columns occurs strictly more than half the time. [Full counts](signed_seven.txt)

## 6. Reproducing a prescribed vector

[Constructor](bias.py) · [Independent count check](check_bias.py) · [Small cases](bias_cases.txt) · [Scope and commands](verification.md#exact-marked-biases)

From the repository root, with Python 3.10 or later and only its standard library, one can generate a different odd target as follows.

```sh
set -e
f=fc/examples/pulaj
out=$(mktemp)
python3 -IBS fc/bias.py "$f.json" "$f.blocks.json" --target -3 1 5 -7 3 -5 7 > "$out"
python3 -IBS fc/check_bias.py "$f.json" "$f.blocks.json" "$out"
```

With no `--target` option the program takes all entries to be $-1$. The default base is the closure of the input under unions including the empty union. Use `--omit-empty` for nonempty unions if the input omits the empty row. With `--direct` the construction uses Sections 2 and 3, reducing the integer solution of (3) by its common divisor. By default the constructor also tries rounded rational solutions before the uniform correction. Every trial gets an exact integer check. The returned plan specifies the copies of the $n$ face tests, then the $n$ singleton deletions, then the empty-row deletion. A large plan is checked by counts. Use `--expand` on the checker only when the whole family fits in memory.
