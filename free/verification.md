# Calculation and scope

Research draft without independent human peer review. [Proof](README.md) · [中文](proof-zh.md)

Run these commands in the repository root with Python 3.10 or later. They use only the standard library and the files in this directory.

```sh
set -eo pipefail
python3 -IBS free/check.py | diff -u free/checked.txt -
python3 -IBS free/recount.py | diff -u free/recounted.txt -
python3 -IBS free/tests.py | diff -u free/tests.txt -
```

## Small exclusions

[local.py](local.py) tests the orbit lists by permuting all five labels. In the recursion for a negative mask $X$, add all unions of $X$ with any subcollection of the required rows. Include $X$ itself. Also add all $X\cup Y$ for old rows $Y$. This suffices because the old family is stable under the required unions. Branches may skip a mask already in the family. For any chosen initial collection of negative masks, following them in order with these skips still generates its closure. All-negative and all-positive statements here concern the sign of the row weight.

[stars.py](stars.py) uses a Boolean variable $x_A$ per mask. The upper bounds used in a leaf are

$$
 x_A+x_B-x_{A\cup B}\le1,\qquad x_A-x_{A\cup S}\le0
$$

for unordered incomparable pairs and required sets $S$, respectively. Trivial inequalities are omitted. A branch node is a list of a mask and its two children, absence first. If $x_R=1$, or $R$ is required, $x_A\le x_{A\cup R}$ holds. Propagate this both forward from present rows and backward from absent rows. In particular a required set need not itself occur in the layer. A leaf contains a list of index and multiplier pairs. The objective is multiplied by $10^6$ and each multiplier times the left side minus the right side is added. Taking each unfixed variable independently in $[0,1]$ gives a lower bound. A result strictly above $-10^6$ excludes a negative integer score. The two trees have 63 bounded leaves in total.

## Nested pairs

[system.py](system.py) generates the inequalities in proof order within each node, with both orientations for an equality. In each `weights/n-in.json` and `weights/n-out.json` a pair $[i,w]$ gives the zero-based position of a row and its nonnegative integer multiplier. A row means its left side minus its right side, with upper bound zero. Multiply the integer objective by $10^{10}$, add the weighted rows and combine coefficients. The key `()` denotes the constant one. Bound the result below by the constant term plus the sum of all negative variable coefficients. Each variable is a probability. Thus the total divided by $10^{10}$ is a lower bound on the objective. Round up only for the integer internal objective. The external checks give nonnegative combined coefficients.

For instance the internal 16-point objective is at least $38409134398170/10^{10}$ and hence at least $3841$. The empty member costs at most three. The full 16-set is forced by the preceding 15-point conclusion if the hitting number is at least eight. Consequently $3838+3m\le16\lfloor(m-1)/2\rfloor$ would be necessary. This fails for all $m\le770$ and is closest at 769.

The [recount](recount.py) uses the same saved multipliers and the same mathematical reductions. It builds separate linear forms in expected pair counts. A nested event of ranks $a,b$ on $s$ points now has upper bound $\binom sb\binom ba$. The deletion step retains fraction $(s-b)/s$. A single count of rank $b$ in a full child equals the count of parent pairs of ranks $b,s-1$ divided by $s$. For the extension terms the count of pairs at ranks $a,a+i$ already includes all choices of the extra $i$ positions. Each line used for singleton extensions is retested against every integer singleton count. External checks count the ways to choose the original and additional positions producing each extension. All divisions use rational arithmetic. The [outputs](recounted.txt) agree exactly before any ceiling is taken.

The [controls](tests.py) test 202 stable layers made from upper levels of Boolean lattices, with optional extra points at the top. They test four mutations of the local star certificates and twenty controls for the nested-pair bounds. The tests do not require an actual counterexample. The rank recount shares the multipliers, does not check the star trees, and does not replace the proof that the inequalities follow from the family assumptions. There is no Lean verification of this entire calculation. No solver is needed to verify the certificate.

## Seven and eleven points

Read the [seven-point argument and eleven-point deduction](seven.md). Both results apply regardless of the number of rows. Reproduce [the log](seven.txt) from the repository root with Bash, Python 3.10+, a C++17 compiler and XZ Utils.

~~~sh
set -eo pipefail
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -pedantic free/seven.cpp -o "$work/seven"
(
    python3 -IBS free/check.py | diff -u free/checked.txt -
    echo 'Original local and deletion checks passed'
    python3 -IBS free/seven.py
    xz -dc free/weights/seven.txt.xz | "$work/seven"
    python3 -IBS free/eleven.py
) | diff -u free/seven.txt -
~~~

[seven.py](seven.py) uses the Python standard library, including `lzma`. Each line of the decompressed [table](weights/seven.txt.xz) contains a row count, that many masks, seven weights in increasing bit order, a payment count, then that many triples `Y X amount`. Integers are separated by whitespace. Bit zero represents the first column. Six-sets and the top are implicit in each pattern. The largest column weight is 29. The linear programs used to find solutions imposed the three displayed payment constraints, sign conditions, weight bounds and a normalization, then maximized a common margin for rounding. Validation uses only integer arithmetic. Any other table satisfying the checks would suffice.

The Python program computes all levels from scratch under permutations respecting the degree classes. It compares sets of representatives, verifies payments and checks mutations. The [C++ replay](seven.cpp) works on complementary blocks. It applies all 5,040 permutations to test initial lists and checks every record of the same table in traversal order. It uses the closed form of the one-point baseline and enumerates all larger intersections. The two programs share the mathematical argument and the certificate data. They do not import one another or an optimization library.

The [eleven-point check](eleven.py) verifies the scale, coefficients and integer rounding. Five pairs fail the elementary rounding test. They have $q=3p$ and $4\le p\le8$. The first three lack enough pairs on $p$ vertices. For $p=7$ the program checks the possible locations of the extra point. For $p=8$ the four complementary edges form one of 105 perfect matchings. The argument that these are the only possibilities is in the text. The [Lean proof](../formal/Frankl/Eleven.lean) uses the seven-point statement as a hypothesis and proves the implication directly without importing these scores or matchings.

## Free sets through 2084 rows

Read the [proof](balance.md) and run the preceding seven- and eleven-point checks, including `free/check.py`. Reproduce the [new log](balance.txt) with the Python standard library.

~~~sh
set -eo pipefail
(
    python3 -IBS free/quad.py
    python3 -IBS free/balance.py
    python3 -IBS free/rebalance.py
    python3 -IBS free/balance_tests.py
) | diff -u free/balance.txt -
~~~

[quad.py](quad.py) uses the two six-point checkers in the sibling [rows directory](../rows/). A labelled list of seven four-sets on six points corresponds to seven edges by taking complements. All five edges incident to a vertex would give an empty common intersection on the other five points. This gives a separate check of the lists passing to the charge test.

[balance.py](balance.py) builds inequalities in probability coordinates. The [multiplier files](weights/) named `n-balance-in.json` and `n-balance-out.json` contain pairs of a zero-based constraint index and a positive integer weight. A missing index has weight zero. Equality constraints occupy two consecutive positions, one for each sign. The scale is $10^{10}$. To search for such multipliers one can minimize the indicated integer objective under all the inequalities with each nonconstant variable in $[0,1]$. We used SciPy's HiGHS interface, negated the inequality marginals, scaled and rounded. The resulting lower bound is recomputed entirely with integers. Neither an optimal solution nor a particular version of the solver is necessary for verification.

[rebalance.py](rebalance.py) extends the [earlier recount](recount.py) using exact fractions. It counts choices of the row $A$, then pairs $(A,K)$, then triples $(A,K,U)$ with $U$ a $g$-subset of the selected witnesses. The corresponding upper bounds are $\binom na$, $\binom na\binom rk$ and $\binom na\binom rk\binom hg$. The expected number of extensions of rank $i$ within $K$ comes from counting the $\binom{r-i}{k-i}$ choices of $K$ containing each extension. The exterior recount uses the expected number of sets of each rank at a state or transition. It applies survival fraction $(s-i)/s$ and keeps the parent size on the incoming counts. The two programs check the same multipliers with different coordinates.

[balance_tests.py](balance_tests.py) constructs witness chains on actual extension families, including all eligible families with bottom and top on four positions. It checks the exterior system by explicit deletion on 97 layers, with branches that lose more than one point and branches that stop. It tests malformed and empty certificates for all ten objectives. These controls supplement the proof. The [Lean files](../formal/README.md) cover the large-order argument and the combinatorial construction of the chains. They leave the LP construction, the numerical data and the complete small-order assertions to the written and executable checks.

## Trace polynomials and residues

Read the [trace theorem](polynomial.md) and [internal row application](residues.md). For the local inputs and the shared recount routines, first run the preceding free-set checks. The extra checks require Python 3.10+ with the standard library and a C++17 compiler.

~~~sh
set -eo pipefail
work=$(mktemp -d)
c++ -std=c++17 -O3 -Wall -Wextra -pedantic free/polynomial.cpp -o "$work/polynomial"
"$work/polynomial" | diff -u free/polynomial.txt -
(
    python3 -IBS free/residues.py
    python3 -IBS free/recount_mod.py
) | diff -u free/residues.txt -
~~~

The [C++ program](polynomial.cpp) visits labelled families on up to five points. It groups the recursively computed weights by trace. For an absence monomial on $S$, summing these masses over traces contained in $U$ must give the indicator that $S\cup(T\setminus U)$ is a transversal. The program verifies this for every $S$ and every $U\subseteq T$, including the vanishing beyond degree $|S|$. It also checks the common intersection description, rank transform and parity lift for every trace. The [counts](polynomial.txt) include checks for nonempty forbidden residue sets in the three prime fields of orders two, three and five whenever the number of forbidden residues is smaller than the transversal number.

[residues.py](residues.py) uses the same index and multiplier format as the balance check. Files named `n-mod6.json` and `n-mod7.json` correspond to transversal lower bounds six and seven. The shared rank caps use only minimum support sizes for deletion targets below the initial one. The script checks those sizes against the list obtained without a size-dependent free set assumption. The calculation also removes the extra inequalities from the three strengthened certificates to check that the remaining multipliers alone fall short. [recount_mod.py](recount_mod.py) reconstructs the counts in rationals. In a path on $s$ columns with a base row of size $a$, a nested count of ranks $a,a+i$ divided by $\binom sa$ counts extensions per choice of base, including zero contributions from absent bases. The residue comparisons use masks of forbidden nonzero residues. The [four scaled results](residues.txt) agree before rounding.

The Lean files prove the general algebraic statements. The finite enumeration and the specific linear combinations for the internal counts run separately.

## Nested pairs in exterior fibres

Read the [proof](pairs.md) and run the preceding local, balance and polynomial checks first. The additional commands use only the Python standard library.

```sh
set -eo pipefail
(
    python3 -IBS free/pairs.py
    python3 -IBS free/recount_pairs.py
    python3 -IBS free/pair_tests.py
) | diff -u free/pairs.txt -
```

The first program prints the number of constraints, number of positive multipliers and scaled lower bound for each certificate. The second rebuilds the same bounds in expected counts with rational arithmetic. Compare the last number on each certificate line in the two parts of [the log](pairs.txt). The 14 results must agree before rounding. For a machine comparison after reproducing the log, use

```sh
awk '$2 ~ /^(pair-|balance-out)/ { key=$1 FS $2
  if (NF==5) { first[key]=$5; next }
  if (NF!=3 || !(key in first) || ("x" first[key])!=("x" $3)) exit 1
  delete first[key]; n++
} END { if (n!=14 || length(first)) exit 1 }' free/pairs.txt
```

[Pair certificates](weights/) ending in `-pair-in.json` cover the four internal systems. For the twelve-column exterior calculation, `-pair-empty` means that the empty trace occurs, while a numerical suffix gives the lower endpoint of the singleton count interval with the empty trace absent. Thirteen and fourteen columns use `-pair-out`. Sixteen columns reuse `16-balance-out.json`.

[Direct tests](pair_tests.py) construct 70 stable fibres on 8 to 12 columns, 65 of which omit at least one internal row. They evaluate the exterior inequalities at the true rational probabilities. All seven twelve-column branches occur. The test examples have smaller transversal numbers than the certificates. The program also tests duplicate, negative, out-of-range and nonintegral entries and verifies that empty payments are insufficient. These tests supplement the written counting proof.

## Six among ten

**AI research draft without independent human peer review.** Use Bash and Python 3.10 or later from the repository root. The second command checks the [internal counts for the nine-column alternative](../rows/band.md#counting-internal-rows).

~~~sh
set -eo pipefail
python3 -IBS free/six_in_ten.py | diff -u free/six_in_ten.txt -
python3 -IBS free/nine.py | diff -u free/nine.txt -
~~~

For [six among ten](six_in_ten.md), both systems use the smaller-ground bounds of [pairs.py](pairs.py) and [recount_pairs.py](recount_pairs.py). The main calculation uses integer coefficients for probabilities. The recount uses exact fractions for expected counts. Both recalculate the same lower bounds before taking the ceiling. Removing all payments must fail in both ten-column systems. For [the other two tables](nine.txt), the score of a nonempty internal row is one and no exterior system is used.
