# Parameters, directed bounds and scope

**Research draft without independent human peer review.** [Theorem](README.md) · [Detailed proof in Chinese](proof-zh.md) · [Checker](check.cjs)

The [six-column proof](fourteen.md#reproduction) supplies an alternative through fourteen points. It uses the row and entropy estimates with separately checked dimensions and sizes.

For the route that proves the 601-member starting size before applying the fifteen-point argument, see the [four ranges](range.md), [upstream replay](upstream.md) and [binary inequality](golden.md). This page also records the earlier two incremental checks.

## Reproduction

With Node.js 18 or newer, from the repository root run

~~~sh
node rows/check.cjs
~~~

The full run uses local data only. Compare to [checked.txt](checked.txt). A short test and a range test are available.

~~~sh
node rows/check.cjs --test
node rows/check.cjs 1200 1350
~~~

The endpoints of such a range are zero-based original indices, the right endpoint excluded. Both shortcuts omit the scalar subdivision. The short test includes the six original boxes requiring special treatment after changing index 1744 to pair mode, and that index itself. They give thirteen final boxes. The negative controls reject intersecting interiors, an invalid Gram extension, a mismatched quadratic coefficient and a comparison applied beyond its domain. They also try an excessive target and require failure.

To compare the file of parameters to the pinned upstream data, use either command

~~~sh
node rows/rebuild.cjs
node rows/rebuild.cjs /path/to/frankl-union-closed-sets
~~~

The first reads public files. The second uses `git show` on the two commits in an existing local clone. Both check 18 file digests from upstream manifests, reconstruct the numbers and compare the resulting file byte for byte. They do not run downloaded Python. For text checkouts with automatic CRLF conversion, keep `rows/inputs.json` in LF form for this byte comparison.

## External inputs

The [Long manuscript, version 10](https://hexagonmath.org/pdf/2612.01184v10) is used for the two starting bounds, the small-edge structure and the comparison of triples. The [directional argument](directions-zh.md) and the [triple argument](triples-zh.md) are derived here with the needed minimality and domain checks. The primary data come from Christopher Long's verification packages.

* [finite521](https://github.com/long-mathematics/frankl-union-closed-sets/tree/18258f3fbf294ec1a6cb84071dc7559620c16998/research/finite521) supplies the initial partition, 47 tests, 164 base comparisons, their signed extensions and `tables.txt`.
* [finite551](https://github.com/long-mathematics/frankl-union-closed-sets/tree/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite551) and [finite601](https://github.com/long-mathematics/frankl-union-closed-sets/tree/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601) supply successively finer partitions and more comparisons. The partition sizes after dropping 49 infeasible boxes are 1090, 1153, 1302, 1795 and 1797. We reuse the numerical parameters from the last partition, including parameters designed for the fifteen-column case.

The first 15 comparison rows use the small-support comparison, the next 89 the weighted one and the next 60 the signed Gram version. For a signed extension from endpoint $j_1$ to $v$, the new integer $b'$ obeys
$$
 b'(200000+t'v)\le b(200000+t'j_1).
$$
These extensions occupy indices 164 to 526. Then come four additions from `finite551/verify.py`, ten from `frontier`, nine from `dense` and two from `finite601`. [The reconstruction](rebuild.cjs) matches parent coefficients to entries of `tables.txt`, `run.txt` and the three `replay.txt` files. There are 104 referenced parents after removing duplicates, 83 of them in the first 164. Their indices appear at the end of [inputs.json](inputs.json). Row indices and modes differ by two. Bounds on $p$ and on $p-W$ for restricted rows are checked on the full closed box, also when moving a parameter vector to a new box.

This file documents an **incremental certificate**. Comparing the coefficients to upstream output does not reprove the triple inequalities. The upstream arguments about the sizes through 600 and the fifteen-point case are inputs as well. The separate [free-set calculation](../free/verification.md) establishes the particular local property used in the suffix. No result from the density or mixture calculations in other directories is used. The Lean checks in [TriangleBits](../formal/Frankl/TriangleBits.lean) and its imports verify the implication from pointwise comparison tests to a distance-moment bound. See below for the parts checked by separate programs.

## Partition and scaling

`cover` verifies the volume and pairwise disjoint interiors of 1,797 original boxes together with 49 discarded boxes. All bounds are in thousandths of $p,h,W$, in that order. The enclosing product is $[0,500]\times[70,1000]\times[0,500]$. Volume equality gives coverage since finitely many closed boxes have a relatively open complement if they miss anything. Each discard contradicts $p^2\le W\le p$ strictly.

The coefficients $(c,A,B,t,z,u,v,r_0,\beta_1,\ldots)$ are in units of $10^{-8}$. Missing trailing coefficients vanish. The plans in `check.cjs` make the following changes, with cuts shared by the two closed children. Each cut assigns a parameter vector to the lower part, then continues with the upper part.

| Original index | Successive lower parts and their parameter indices | Final upper part |
|---|---|---|
| 368 | $h\le214$ uses 368, $W\le183$ uses 368, $p\le392$ uses 368, $p\le394$ uses 478 | 584 |
| 1206 | $p\le389$ uses 1206, $W\le188$ uses 309 | 1206 |
| 1744 | keep the coefficients, use mode 1 | whole box |

The default suffix parameters are 100 score intervals, $\eta=1/10$ and $\theta=.018$. On indices 1137, 1301, 1305 and 1631 use $(200,1/8,.020)$. On the first part of index 1206 use $(400,1/7,.017)$. In each case the threshold is fixed before any choice of order. Use $\kappa=\min(.750,2t/r)$ rounded down when $r>0$.

For pair mode the range of $p$ is contained in $[.330,.482]$. On $0\le D\le.230$ take zero pair gain. Above .230 interpolate the gain on a grid of step .001 up to .482, replacing $-x\log x$ in the input by its upper tangent at .020 for $x<.020$. This extends the bound to artificial corners with $D>p$. On the grid rectangle $q-D\ge .036$, each output cell is at least .001296 and the absolute magnitude of each pure second derivative of a cell is at most two. The positive part of either pure second derivative of the output entropy is at most $4\cdot2\cdot6$. The input reciprocal terms contribute at most $1.1(1/.036+2/.230+50)$, and differentiating the multiplier costs at most $2\phi\cdot4$. Their sum is less than 200. The tangent joins with matching first derivative. The two-variable chord allowance is therefore $2\cdot200(.001)^2/8=.00005$.

For fixed $m$ the expression being bounded is concave in $h$ and affine in $W$ before taking the minimum over the indicated modes or distances. After accounting for the pair bound, the remaining $p$ quadratic has coefficient $-A-B-\phi(1.78)$. Subtract its positive part times the squared mesh width divided by four. The other products of $p,W,D$ are affine in each variable separately. Mode 0 takes $0\le D\le p_+$. Modes other than zero use a $p$ mesh of step .001. The size minimum is evaluated at all nine odd sizes for each corner. Rounding $\phi$ down in the multiplier uses positivity of $\log(mh)+1.78p+3.27W$, also at the artificial corners.

For a power test the base cost uses $n=15$. Add the cost for one more column, using $h_+^2$, and charge 16 marked rows initially. Each additional column through $\lfloor617/2\rfloor$ gains at least $(c_0-c_2)/617$ and costs at most the same per-column power correction. Use the lesser of zero and this net gain for each of them. The program uses $c_0\ge c_2$ by construction. The empty-output allowance uses all nonnegative multiples of .05 through 6 as candidate supporting lines.

## Interpolation in the row score

For the envelope grid $N=4000$. Write $Y=e^P$ and let $E$ bound all its mesh values. Since $P''\ge-2B$, the global upper bound $E'=E\exp(B/(4N^2))$ suffices. Set $b_i$ to the nonnegative coefficients in the expansion of $2\sum_j\beta_j H_j$ in exponentials and powers, with slope or order $k_i$. Rounding these coefficients down gives an upper comparison function for $J$. Use $|F'|\le9$, $|F''|\le80$, and the nonnegative square in $Y''=Y(P''+(P')^2)$. The second derivative of this upper comparison function is bounded below by $-C$, where
$$
 C=2BE'+2|v|+18(|u|+2|v|)+80(|z|+|u|+|v|)
   +\sum_i b_i(80+18k_i+k_i^2).
$$
The same lower curvature bound holds after subtracting a linear function. Add $C/(8N^2)$ to the two mesh maxima. For the local row credits one subtracts an upper estimate with the same padding, so the common padding cancels. Mark credits use the joint expression $J(1-w)-r_0w$ at the mesh points.

Lower bounds on $Y$ are needed too. Here $P''\le \sum_j \beta_j b_j^2$, using the first tabulated parameter $b_j$ including the sign for powers. Multiply the minimum of the lower endpoint estimates on the fine mesh by $\exp(-\sum_j\beta_j b_j^2/(8N^2))$. The lower bound on $F$ uses the right endpoint. For one score interval and one weight interval, their sum ranges over two intervals, clipped at one. A marked upper endpoint always has score one. In particular `cells` never assumes monotonicity of $Y$.

The homogeneous binary entropy and the norm drop are concave, homogeneous and nondecreasing on nonnegative inputs. For $a\ge b$ use $a$ times the lower chord at $b/a$ on a mesh of step .001. The norm uses exponent $T/(T-1)$, where $\eta=1/T$. Norm and entropy values at knots are rounded down. The discount is the lower arithmetic mean of the first $r$ powers of a lower bound on $2^{-1/T}$.

## Scalar and suffix checks

Let $a(x)=h_2(x)/x$. For $x\le .618$ all corrections $c-ka(x)$ are nonpositive. For $x\ge .9999$ put $L_0=-\log(1-x)\ge\log 10000>9.2$. Elementary bounds on $-\log x$ give
$$
 \frac{h_2(x^2)}{x h_2(x)}
 \ge \frac{1+x}{x}\frac{L_0-\log 2+x^2}{L_0+1}
 \ge 2(1-.695/10.2)>\phi+.240 .
$$
On the remaining interval `scalar` subdivides until either every correction is nonpositive or
$$
 a(h^2)\ge a(l)\left(\phi+\max_{c,k}(c-ka(h))\right)
$$
for the endpoints $l,h$. This is sufficient since $a$ is decreasing. In subsequent calculations `choice` can return any of the certified lines. Its comparison of products merely selects a line. The magnitude and direction of the inequality are evaluated separately with directed integer arithmetic.

* Input entropy intervals for `high` have width .00025. Those in `witnessGain` have width .0005. At a left endpoint $x$ use $x$ as the factor for a positive coefficient, but the right endpoint for the entropy losses. `high` is valid on every interval.
* `trial` uses at most seven slope updates. A trial that does not reach its proposed target still gives the lower bound returned. `lowest` keeps certified values while trying intermediate targets until the search interval is at most .002. For each selected position, its lower bound is the minimum over weight intervals. In `many` a cap on the trial value only limits how much can be certified at that position. The final comparison checks the sum.
* On a cube boundary, slice by one coordinate to bound internal edges. For at least nine nonempty exterior patterns the first eight recursion steps count exactly the indicated number of patterns. At step nine the array also admits another part from an earlier entry of that same array, permitting all larger counts. The condition follows from the distinct exterior columns and closure. With $e=0$ use no projection. The remaining cases project off one direction with $e$ edges. The guaranteed omission counts in the full run are $7,3,2,2,1,1,0$ for $e=0,5,6,7,8,9,10$.
* The upper bound on witness mass uses the left score endpoint and the lower bound on the reference uses the entire interval. Each dual line used for the divergence is valid on its own. Stopping early in this search only weakens the estimate. The minimum over scores of the contribution is a nondecreasing concave function of the coefficient of $F/h_+$. Interpolate lower chords at multiples of .01. At most five witnesses are needed without projection and three with projection.

## Integer arithmetic

One unit represents $10^{-11}$. Products and quotients that determine directed bounds use `BigInt`. Integer-valued array entries use the exact integer range of JavaScript numbers. The input entries for prices have absolute value at most $3\cdot10^{10}$ before scaling by $10^3$. All actual returned fixed-point quantities fit below $2^{53}$ in magnitude. The direct quotients by small integers in grid indexing, discounts and budgets have exact integer numerators with magnitude below $2^{53}$ and the floor or ceiling is unambiguous. In general the exact quotient of two such integers is either representable as an integer or at distance at least the reciprocal of the denominator from an integer. The error of correctly rounded division is strictly smaller than that distance. The chord index is also checked by multiplying back. Integer sums of the nonnegative curvature terms are checked for exact range. The few products in the search heuristic `choice` need no rounding guarantee.

For exponentials `smallExp` uses the degree-five Taylor polynomial in units of $10^{-18}$ on $[0,1/1024]$. The tail is less than $3/(720\cdot1024^6)<10^{-18}$. Outward multiplication or division builds the table at multiples of $1/1024$ from $-26$ through $7$. One more residual factor gives the desired value. For arguments below $-26$ use zero and one final unit, with $e^{26}>10^{11}$ checked using $e^{6.5}$.

For logs reduce to $[1,2)$ by exact powers of two. With $t=(x-1)/(x+1)\in[0,1/3]$, sum $2\sum_{j=1,3,\ldots,33} t^j/j$ downwards using Horner evaluation. The omitted tail is below one unit. Rounding $t$ down loses at most one unit in $t$, and computing $t^2$ loses at most two units including the first error. Each remaining Horner expression is bounded by $2/(1-1/9)=9/4$. The propagated error per step is at most $2+2(9/4)$ units plus one ninth of the next error. Even allowing for the final multiplication and 37 powers of two, adding 300 units suffices for the upper bound. The constant for $\log 2$ uses the same series with $t=1/3$ through degree 39, at $10^4$ times the working scale. The tail and the twenty roundings together cost less than 25 of these finer units. The two bounds on $\phi$ follow from the signs of $x^2-x-1$.

## What was run

Two arithmetic implementations used the same extracted parameters and suffix logic. The first used widened bounds on products and a degree-fourteen exponential on reduced arguments. The published integer version uses the separate table calculation above. They agreed on the classification and on the success of every case. The scalar subdivisions differ, with 233,320 terminal intervals in the first calculation and 233,302 in the published calculation. This comparison does not test for a shared mathematical error.

The program reports a lower margin capped by the requested excess, $10^{-4}$ in units scaled by 617. The optimum may be larger. The output lines in [checked.txt](checked.txt) refer to the published checker. The mathematical proofs and the correspondence between proof and code still require independent review.

The full checker was first run with the CommonJS entry point on the files read back from GitHub and then run with Node.js. Both gave [checked.txt](checked.txt) exactly. Both reconstruction commands were run as well. When available on recent Node.js versions, the download wrapper uses the configured HTTPS proxy.

## Testing the underlying comparisons

Recompute all 104 parent comparisons from the eight-cell law with no use of the stored upstream case certificates. From the repository root run

~~~sh
node rows/triples.cjs
node rows/triples.cjs --exact
node rows/triple-tests.cjs
node rows/triple-tests.cjs --exact
~~~

The first two check all the two- and three-column regions. A list of zero-based parent indices can be appended to check just those rows. The default mode [visited 18,112,935 boxes](triples.txt) including intermediate nodes. Using signed BigInt division for all scaled multiply-divides [visited 18,112,341 boxes](triples-exact.txt). Both passed, with greatest bisection depth 40. The counts exclude boxes discarded by the elementary endpoint restrictions before visiting their centers. There are 15 unweighted, 25 weighted and 64 weighted Gram comparisons. The independent program follows the derivation in [the Chinese note](triples-zh.md). Its two rounding modes share code and logic.

The last two commands use 9,984 diagnostic samples per run. They build the output directly from all 64 joins of three-bit patterns, check the given marginals and compare the affine lower estimate to a floating-point evaluation. Each also checks rejection of a small invalid pair price, a bad conditional range, a bad Gram cutoff, an invalid upper mean and an insufficient node budget. Diagnostics do not certify an interval by sampling.

The proof of the small-support comparison here uses deletion at diameter endpoints. In Lean see [TriangleSupport](../formal/Frankl/TriangleSupport.lean) and [TriangleDiameter](../formal/Frankl/TriangleDiameter.lean). The weighted comparison starts at [TriangleBits](../formal/Frankl/TriangleBits.lean) and includes a Gram representation, conditional Cauchy bound, both signs of the split, ordering with ties, averaging and extension of the mean interval. These proofs take the pointwise inequalities as hypotheses. Neither the interval calculations nor the complete row bound are formalized. We retain the two starting theorems from Long v10 as external inputs.

## Extension to 641

For the [second stage](advance.md), keep the first stage's inputs and run

~~~sh
node rows/advance.cjs --exact
~~~

Compare with [advanced.txt](advanced.txt). This tests the original cover, basic arithmetic, additional negative controls, all six revised comparisons, 1,801 boxes and the scalar subdivision. A revised comparison is used only where both endpoints of the mean range qualify. The comparison checker uses BigInt for scaled products with `--exact`. Without the flag it uses the default mode described above. Both versions check the same six inequalities on 783,043 nodes in total. The box and scalar calculations always use the integer code in [check.cjs](check.cjs). The separate range driver also offers an optional split product calculation.

Short tests and ranges can be run separately.

~~~sh
node rows/advance.cjs --test
node rows/advance.cjs --comparisons --exact
node rows/advance.cjs 680 750
~~~

The first command exercises 15 final boxes. The controls include an increasing pair of thresholds, a wrong row number, a comparison failing the mean-range test and an excessive target. The second command runs only the six additional comparison tests. Range indices have the same interpretation as for the first stage. None of these three commands performs a full check.

For each original index, the new checker uses a single region, except index 368 which gives five. The finer mesh doubles the number of intervals for both the column weight and the base score, from 100 to 200. It was needed on 18 indices. Direct exclusions account for 579 boxes. Each of the other 1,222 was tested with 0 through 7 low-entropy bits. This gives 9,776 tests, in addition to the scalar verification on 233,302 subintervals. The smallest certified excess is $10^{-4}$ after multiplication by 639. The search deliberately stops at this cap when possible.

During development a second evaluation split each frequent product with denominator $10^{11}$ into integer parts at $10^5$ and $10^6$, using BigInt elsewhere. Write $a=10^5h+u,\ b=10^6i+v$ with nonnegative remainders. For $hv=10^6p+c,\ iu=10^5q+d$ with nonnegative remainders the floor of $ab/10^{11}$ is
$$
 hi+p+q+\left\lfloor (10^5c+10^6d+uv)/10^{11}\right\rfloor .
$$
This second evaluation and the signed BigInt divisions agreed on the target, chosen mesh and smallest certified excess for every box. They share the mathematical derivation and most of the program. The interval comparison does not rule out a common mistake.

The high-entropy history calculation and the discount for parallel edges are justified in the [written proof](advance-zh.md). This step uses no boundary or unpaired-omission estimates from Section 6 of the first stage. The complete 641-member result remains conditional on the stated starting inputs and has not undergone independent human peer review.

## Extension to 653

The [weighted argument](weighted.md) uses the preceding checks and the new [comparison records](weighted-exact.txt). From the root of the repository run

~~~sh
node rows/weighted.cjs --exact | diff -u rows/weighted-exact.txt -
node rows/weighted.cjs --split | diff -u rows/weighted.txt -
node rows/weighted.cjs --test --split
~~~

The first command uses signed BigInt division in both the triple and row calculations. The second uses the outward bounds for triples described above and the split products for rows. The short test only checks selected boxes and the controls. Neither implementation requires a numerical optimizer.

The first two commands check 15 modified comparisons. Directed arithmetic can stop subdivision at different depths. The [first record](weighted-exact.txt) has 2,348,912 visited nodes, the [second](weighted.txt) has 2,348,976. They give matching counts for the 30,689 scalar intervals, 564 direct exclusions and 1,237 remaining boxes. The latter need 9,896 checks of the number of low positions. The five methods in Section 6 were sufficient in turn for 9,669, 156, 70, 0 and 1 of these. Only index 941 needed the last method. The least certified excess after scaling by 651 is $10^{-4}$, also the target cap.

The controls include rejection of inadequate constants in the capped entropy inequality, an invalid partition of the total weight, and a test that an increased target cannot be paid. The [formalized parts](../formal/README.md) include finite distributions under the pointwise diagonal bound, algebra for the prefix and a separate count of traces outside a base. The written prefix selection, complete-edge accounting, interval arithmetic and derivation from the starting assumptions require independent review. The two checks share their mathematical argument and most of the code.

The [additional trace counts](../free/trace.md) are separate from the 653-member test. They use two evaluations with different choices of variables and common multiplier lists.

## Extension to 685

Use the earlier checks through 653, including the 233,302 scalar subdivisions, and run the [internal counts](../free/trace.md). For the [additional proof](eighth.md) use Node.js and a C++20 compiler with signed 128-bit support. Run the following commands in the repository root in Bash. The intermediate row stream takes about 182 MiB.

~~~sh
set -euo pipefail
work=$(mktemp -d)
python3 -IBS free/trace.py | diff -u free/trace.txt -
node rows/eighth.cjs --test --exact
node rows/eighth.cjs --comparisons --exact | diff -u rows/eighth-exact.txt -
node rows/eighth.cjs --comparisons | diff -u rows/eighth-comparisons.txt -
g++ -std=c++20 -O3 -Wall -Wextra \
    -fsanitize=signed-integer-overflow,integer-divide-by-zero \
    -fno-sanitize-recover=all rows/suffix.cpp -o "$work/suffix"
node rows/eighth.cjs --stream --exact > "$work/boxes"
node rows/eighth.cjs --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
"$work/suffix" < "$work/boxes" | diff -u rows/eighth-suffix.txt -
"$work/suffix" --scan < "$work/boxes" | diff -u rows/eighth-suffix.txt -
node rows/eighth.cjs --legacy --exact > "$work/old"
"$work/suffix" --legacy < "$work/old" | diff -u rows/legacy-suffix.txt -
"$work/suffix" --legacy --scan < "$work/old" | diff -u rows/legacy-suffix.txt -
~~~

The row stream for the new sizes has SHA-256 `19e703939c16f56badc7e744706bf8c0170a9909616d03908e070c0c197cfb40`. The legacy stream has SHA-256 `4dd4a5f221ae9581e9928a69ff4e6c97101d8c83fe8592b7ce976bcb892ce42d`. These digests refer to the streams with LF line endings. A direct pipeline from `node` to the compiled executable also works.

For individual comparisons use e.g. `node rows/eighth.cjs --comparisons 13 631 --exact`. This checks a subset only. The [exact record](eighth-exact.txt) contains 29,714,938 visited nodes, the [outward-rounded record](eighth-comparisons.txt) has 29,715,595. The integer record was collected in batches and sorted after checking the 59 row indices, comparison parameters, entropy reserves, deductions and mode selections against the program. Both algorithms apply the same adjustment to the affine lower bound of a tested triple. Only the first also uses signed BigInt divisions throughout the product bounds. The comparison table does not replace the original checks for unmodified boxes.

`eighth.cjs` verifies the cover, proposed subdivisions, parameters for the selected comparisons, coefficient limits and the two scalar tables used in `suffix.cpp`. It produces the target, the bounds on $p,h,W$, the row parameters needed for slacks, and two arrays on the mesh of denominator 4,000. The suffix program expects the entire stream in order with a final marker. Generate it with the supplied program. Checks for format and ranges cannot validate arbitrary externally supplied row estimates.

The second implementation uses scaled integers with denominator $10^{11}$. Products in directed divisions use signed 128-bit intermediates. The build above makes checked signed overflow or integer division by zero fatal. For a log, reduce to $1\le x\le2$ and use
$$
 \log x=2\sum_{j=1,3,\ldots,37}\frac{w^j}{j}+R,\qquad
 w=(x-1)/(x+1),\quad 0\le R\le\frac{2\cdot3^{-39}}{39(1-1/9)}.
$$
One rounding unit covers the remainder. Powers of two use the same calculation at 2. For $e^x$ first evaluate the degree 14 exponential polynomial at $|x|/128\le1/4$ with denominator $10^{16}$. The remainder is at most $(1/4)^{15}/(15!(1-1/64))$, also covered by one unit at this scale. Take a reciprocal for negative $x$ and square seven times. Square roots in the high-entropy test only suggest integers whose two defining upper bounds are verified by multiplication.

The lower envelope stores prices $a+bx/10^{11}$ on integer arguments from 0 to $10^{11}$. Insert lines in decreasing order of slope and round each crossing up to the first integer where the newer line is no larger. Taking floors commutes with minima. The `--scan` option instead examines all scores directly. The two approaches agree on the [summary for the new range](eighth-suffix.txt) and the [previous 9,896 cases](legacy-suffix.txt). The latter reproduce the counts and method choices of the JavaScript evaluation, which has a different implementation of the suffix estimates. All approaches use the written arguments, the same certificates and the row generator. The checks do not constitute a formal verification of the whole theorem.

Controls include invalid comparison ranges and coefficient counts, an unknown comparison and a small envelope tested by direct evaluation. Additional test runs rejected empty and truncated streams, a wrong index or dimension, the wrong size range and an excessively large target. The [530 all-zero tests](eighth-suffix.txt) have least excess $0.36018862895$ after scaling by $M=683$. Across the direct and remaining tests the smallest recorded excess is $.0001$, the search cap.

## Extension to 701

**Research draft without independent human peer review.** [Derivation](lift.md) · [中文推导](lift-zh.md)

Keep the earlier checks through 685, including the scalar and weighted tables, the internal counts and the triple comparisons. Use the following commands from the repository root with Bash, Node.js 18 or newer, Python 3.10 or newer and g++ supporting C++20.

~~~sh
set -euo pipefail
work=$(mktemp -d)
node rows/lift.cjs --test
node rows/lift.cjs --comparisons --exact | diff -u rows/lift-exact.txt -
node rows/lift.cjs --stream --exact > "$work/boxes"
node rows/lift.cjs --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
node rows/lift.cjs --ledger | python3 -IBS rows/lift.py "$work/boxes" \
    | diff -u rows/lift-audit.txt -
g++ -std=c++20 -O3 -Wall -Wextra -Werror \
    -fsanitize=signed-integer-overflow,integer-divide-by-zero \
    -fno-sanitize-recover=all rows/suffix.cpp -o "$work/suffix"
"$work/suffix" --lift < "$work/boxes" | diff -u rows/lift-suffix.txt -
"$work/suffix" --lift --scan < "$work/boxes" | diff -u rows/lift-suffix.txt -
~~~

The SHA-256 of the LF row stream is `a6b5b2bc443e3eb2eb4644e1f6ff061ef44a80fc32092abeb9fb4556c9c0adc2`. A successful run of `--test` checks the coverage and selected cases. The nine additional comparisons use the same node predicates as the 685-member argument. The exact transcript uses signed integer divisions for product bounds. The earlier 59 comparisons and the earlier unmodified tables remain separate inputs. The two earlier stream formats and summary outputs are unchanged. Internally the C++ program represents $T$ by $100T$ in all three ranges. It fixes the empty-row numerator for each run, with $L=1$ for both earlier ranges and $L=1.46$ for `--lift`.

The ledger records the stream header, the parameter box, its coefficient vector, the old algebraic target before subtracting any empty-row loss and the reference lower bound at zero. This target already includes the extreme-diameter improvement when applicable. `lift.py` uses these inputs and the original term table. It checks all headers against the stream, the reference at zero, the inequality for the corrected target, the entropy floor and the credit per additional column. For an exponential it uses the degree 23 Taylor polynomial at $x/1024$ as a lower bound by the sign of the remainder. It checks positivity before ten downward-rounded squarings. For a logarithm it uses exact fractions in the series in $w=(x-1)/(x+1)$ through exponent 65, bounding the tail by $2w^{67}/(67(1-w^2))$. The 120 nonzero tangent choices for the empty-row loss can then be checked with rational arithmetic. Both signs in the normalization correction occur. The checks reject deliberate changes to a target, an entropy floor and a column credit. They share the box selection and the uncorrected row estimate with the generator. They do not rebuild the entire pair of score arrays.

The suffix check validates the input order and the number of subdivisions. The seven newly divided indices add eleven cells. For negative prices it minimizes the signed linear term at the upper endpoint, and the first pass with such prices must include every position. Changing either rule in a test build triggered the corresponding startup control. The final four method counts in [the transcript](lift-suffix.txt) refer to the four refined exponents. In this range the smallest recorded margin is $0.00007264860$ at scale $M=699$. All checks require strict positivity. A full run of the direct price scan gave the same counts and minimum as the lower-envelope method. Joint merging, combinatorial reductions and the complete implication for a minimum counterexample still rely on written proofs. The [kernel checks](../formal/README.md) cover selected lemmas.

## The fifteen-column interval

**AI research draft without independent human peer review.** [Proof](fifteen.md) · [中文证明](fifteen-zh.md)

Retain the inequality checks described above, including the original and modified triple comparisons, the zero-event calculation, scalar and weighted tables, [local rank bounds](../free/trace.md), [fourteen-point calculation](fourteen.md#reproduction) and stages in the [range check](range.md). The external fifteen-point certificate is unnecessary for this interval. Run from the repository root using the same tools.

~~~sh
set -euo pipefail
work=$(mktemp -d)
node rows/fifteen.cjs --test
node rows/fifteen.cjs --comparisons --exact | diff -u rows/fifteen-exact.txt -
node rows/fifteen.cjs --comparisons --split | diff -u rows/fifteen-split.txt -
node rows/fifteen.cjs --stream --exact > "$work/boxes"
node rows/fifteen.cjs --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
node rows/fifteen.cjs --ledger | python3 -IBS rows/lift.py --fifteen "$work/boxes" \
    | diff -u rows/fifteen-audit.txt -
g++ -std=c++20 -O3 -Wall -Wextra -Werror \
    -fsanitize=signed-integer-overflow,integer-divide-by-zero \
    -fno-sanitize-recover=all rows/suffix.cpp -o "$work/suffix"
"$work/suffix" --fifteen < "$work/boxes" | diff -u rows/fifteen-suffix.txt -
"$work/suffix" --fifteen --scan < "$work/boxes" | diff -u rows/fifteen-suffix.txt -
~~~

The LF row stream has SHA-256 `2eb88d9493f94d24de9724bdd9d23409ee936f9769509a7f9d5c00f36050cb3f`. Both generators produce identical bytes. In triple comparison mode their directed product bounds can trigger subdivisions at different nodes. They certify all eight comparisons on 1,414,608 and 1,414,660 nodes respectively. The four reused comparisons in the table are in the [685](eighth-exact.txt) and [701](lift-exact.txt) records. The `--test` mode checks the cover, scalar tables and twelve revised boxes. Use the full commands to check all rows.

The ledger uses the same rational audit with the size interval 601 to 651 and dimension 15. It verifies a zero credit for additional dimensions. The suffix reader also rejected tests with a changed box number, dimension, size limit or dimension credit. A test build disabling the second total entropy check failed on box 185 at length six with six low positions. All excesses in the fixed-dimension test are certificates of strict positivity. Initial and updated entropy tests return a gap in nats, while payment tests use the objective scaled by $M$. The smallest printed excess is affected by the search cap. A full direct scan returned the same transcript as the lower envelope for all 14,003 cases. The two evaluations share the row functions and suffix inequalities. Their different methods of evaluating affine minima do not verify the written arguments.

## Signed projections and seven edges

**AI research draft without independent human peer review.** [Structure](stopped.md) · [十五列的结构](stopped-zh.md) · [685 members](seventh.md) · [685 行证明](seventh-zh.md)

Retain the preceding checks for the interval through 651 and the larger-column calculation for 653 through 683, including the triple and scalar comparisons. Use the [density certificates](../envelope/README.md), [small dimensions](../small/README.md), [local restrictions](../free/README.md) and [free-set certificates](../free/verification.md#nested-pairs-in-exterior-fibres). The new commands run from the repository root.

~~~sh
set -euo pipefail
work=$(mktemp -d)
python3 -IBS rows/stopped.py | diff -u rows/stopped.txt -
python3 -IBS rows/stopped_graph.py | diff -u rows/stopped-graph.txt -
node rows/seventh.cjs --test
node rows/seventh.cjs --stream --exact > "$work/boxes"
node rows/seventh.cjs --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
node rows/seventh.cjs --ledger | python3 -IBS rows/lift.py --seven-edges "$work/boxes" \
    | diff -u rows/seventh-audit.txt -
g++ -std=c++20 -O3 -Wall -Wextra -Werror \
    -fsanitize=signed-integer-overflow,integer-divide-by-zero \
    -fno-sanitize-recover=all rows/suffix.cpp -o "$work/suffix"
"$work/suffix" --seven-edges < "$work/boxes" | diff -u rows/seventh-suffix.txt -
"$work/suffix" --seven-edges --scan < "$work/boxes" | diff -u rows/seventh-suffix.txt -
~~~

The [section sums](stopped.txt) use two existing sets of pricing routines with different partitions. The forward calculation removes the unused tail from the complete score. The reverse calculation accumulates only selected sections. In the seven-column stop, only a lower witness from the eighth parameter is used. Both runs rely on the existing section inequalities. They do not re-prove those inequalities. The first program also checks the arithmetic consequences of the level counts. The [second program](stopped_graph.py) independently excludes a large seven-column tail by enumerating eligible singleton and pair lists and upper bounding clique sizes in the graph of allowed intersections of four-sets.

The LF stream has SHA-256 `81dc54143678e1bdf8cc6edda9de12f6033ad88144fd5115360f56f3112f462c`. The `--test` option checks selected rows only. The [ledger](seventh-audit.txt) uses the earlier rational audit with the stated interval, no extra dimension fee and no extra prefix credit. The [suffix calculation](seventh-suffix.txt) uses exactly seven free positions. Each direction used for the edge bound has either seven edges or at least eight, with a degree credit available only in the former case. The last method uses grid denominator 1,000 and exponent parameter $T=9$. Removing it in a test build left index 981 unresolved at five low positions. Changing the box number, extra credit, size endpoint, dimension or dimension fee was rejected. The standard lower envelope and the direct scan give identical transcripts for all 10,128 checks, including method counts and least excess. These methods share the other formulas. The least printed excess combines strict tests with different units and is affected by search caps. The [formal verification guide](../formal/README.md) records which combinatorial and arithmetic implications are checked in Lean.

## Rank tails and fifteen edges

**AI research draft without independent human peer review.** [Rank theorem](boolean.md) · [Fifteen edges](orders.md) · [701 members](ten.md) · [分层不等式](boolean-zh.md) · [十五条边](orders-zh.md) · [701 行证明](ten-zh.md)

Retain the preceding checks through 683, the [larger-column part of the calculation through 699](#extension-to-701) and its underlying comparisons. The following commands use Python with the standard library, a C++20 compiler, Node.js and Bash from the repository root.

~~~sh
set -euo pipefail
work=$(mktemp -d)
python3 -IBS rows/prefix.py | diff -u rows/prefix.txt -
for p in orders ideals rank_check suffix; do
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror \
        -fsanitize=signed-integer-overflow,integer-divide-by-zero \
        -fno-sanitize-recover=all "rows/$p.cpp" -o "$work/$p"
done
"$work/rank_check" | diff -u rows/rank-check.txt -
"$work/orders" | diff -u rows/orders.txt -
"$work/ideals" | diff -u rows/ideals.txt -
node rows/seventh.cjs --ten-edges --test
node rows/seventh.cjs --ten-edges --stream --exact > "$work/boxes"
node rows/seventh.cjs --ten-edges --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
node rows/seventh.cjs --ten-edges --ledger | python3 -IBS rows/lift.py --ten-edges "$work/boxes" \
    | diff -u rows/ten-audit.txt -
"$work/suffix" --ten-edges < "$work/boxes" | diff -u rows/ten-suffix.txt -
"$work/suffix" --ten-edges --scan < "$work/boxes" | diff -u rows/ten-suffix.txt -
~~~

To check just the order part required for the size theorem, replace the two full order commands with

~~~sh
"$work/orders" 9
"$work/ideals" 9
~~~

Compare through the sections for nine edges in the [first](orders.txt) and [second](ideals.txt) logs. The first run need only reach 9,953 retained labellings, the second 9,811. The full runs through fourteen edges take longer. All allocations must pass the inequalities. The two traversals use different representations and symmetry reductions. They need not give identical counts. Minimum scores, maximum possible stop sizes and maximum integer parts for each size and edge count agree. The floor is evaluated at $m=685$. The slope comparison is needed for larger $m$. The [prefix calculation](prefix.txt) checks the bounds for seven through eleven remaining columns. The [rank check](rank-check.txt) is a direct small-dimensional test of the written rank inequalities.

For the fifteen-column size interval, the LF stream has SHA-256 `ecc9f0264911234da559ea79f0ed6e4b978779aee6cc81e9af221343b658c793`. The two children at original index 1625 use the same triple comparison as the parent. No other boxes are split in this step. Five separate mutations of the first record, changing the index, prefix credit, upper size, dimension or dimension fee, were rejected by the suffix reader. The [rational audit](ten-audit.txt) retains the uncorrected objective and comparisons as inputs. The two affine minimum methods share the suffix inequalities and return the same [10,272-case transcript](ten-suffix.txt). Strict comparisons in the log involve different units, with search caps on trial values. The smallest printed excess is not a universal lower bound on an entropy gap. The [formal guide](../formal/README.md) describes the additional 48 statements and the remaining assumptions.

## Two deleted columns

**AI research draft without independent human peer review.** The [seventeen-row bound](double.md) assumes the 701-member result above. The following incremental checks use C++20 and Python 3.10 or later. Run from the repository root.

~~~sh
set -euo pipefail
work=$(mktemp -d)
for p in double paired paired_check paired_small; do
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror \
        -fsanitize=signed-integer-overflow,integer-divide-by-zero \
        -fno-sanitize-recover=all "rows/$p.cpp" -o "$work/$p"
done
for p in double paired; do
    "$work/$p" >"$work/$p.txt" 2>"$work/$p.log"
    diff -u "rows/$p-orders.txt" "$work/$p.log"
done
cmp "$work/double.txt" "$work/paired.txt"
sha256sum "$work/double.txt"
python3 -IBS rows/double_small.py | diff -u rows/double-small.txt -
"$work/paired_small" | diff -u rows/paired-small.txt -
python3 -IBS rows/double.py "$work/double.txt" | diff -u rows/double.txt -
"$work/paired_check" < "$work/paired.txt" | diff -u rows/paired-check.txt -
~~~

The two order traversals produce the same 3,430 triples and 15 headers. With LF line endings the file has SHA-256 `fa3ed7166bfbdf9a71e8146fb5dff04ef747d08071527d2eca4d5e80fe15acbe`. Different counts of labellings are expected in the [first](double-orders.txt) and [second](paired-orders.txt) logs. The [small enumeration](double-small.txt) uses a clique search on six columns and the [other traversal](paired-small.txt) adds rows in decreasing size. On four and five columns both recover the same maximum smaller count of unforced rows, respectively 2 and 4.

The [interval calculation](double.txt) checks 31,756 pairs of triples and retains 86 cases for the final tests. The [direct enumeration](paired-check.txt) instead examines 2,469,405 row counts after the first comparisons. Neither leaves a feasible case. The programs use the same necessary conditions from the proof. The [Lean checks](../formal/README.md) cover selected implications, including the combination of the finite exclusions into the stated conclusion. They do not certify the search programs.

## One interval on fifteen columns

**AI research draft without independent human peer review.** For the [shorter proof from 653](bridge.md), use the rank and prefix inputs above and the same adjusted three-column comparisons as in the 685–699 calculation. The two earlier entropy intervals for $n\ge16$ are unchanged. The commands below concern the case $n=15$. They use Node.js 18 or later, Python 3.10 or later and a C++20 compiler.

~~~sh
set -euo pipefail
work=$(mktemp -d)
for p in orders ideals suffix; do
    g++ -std=c++20 -O3 -march=native -Wall -Wextra -Werror \
        -fsanitize=signed-integer-overflow,integer-divide-by-zero \
        -fno-sanitize-recover=all "rows/$p.cpp" -o "$work/$p"
done
for p in orders ideals; do
    "$work/$p" --from-653 | diff -u "rows/$p-early.txt" -
done
node rows/seventh.cjs --from-653 --test
node rows/seventh.cjs --from-653 --stream --exact > "$work/boxes"
node rows/seventh.cjs --from-653 --stream --split | cmp "$work/boxes" -
sha256sum "$work/boxes"
node rows/seventh.cjs --from-653 --ledger | python3 -IBS rows/lift.py --from-653 "$work/boxes" \
    | diff -u rows/bridge-audit.txt -
"$work/suffix" --ten-edges < "$work/boxes" | diff -u rows/bridge-suffix.txt -
"$work/suffix" --ten-edges --scan < "$work/boxes" | diff -u rows/bridge-suffix.txt -
~~~

The [lower-set enumeration](orders-early.txt) and [second enumeration](ideals-early.txt) cover five through nine edges. They use 653 for the minimum size and try stops of size four in the fibre calculation. They agree on all the extrema, including the largest floor 326. The first count includes 10,024 labellings and the second 9,882. Both allow repeated isomorphism types.

The new stream with LF line endings has SHA-256 `deabaf551fd36920a87c6662e75edb40b8fbccaa0e832ca594933ef09bf9badd`. Both the generator and [rational audit](bridge-audit.txt) must use `--from-653`. The [suffix calculation](bridge-suffix.txt) uses `--ten-edges` because its upper size is unchanged and its lower-end data are read from the stream. In the earlier 685–699 calculation 2,506 cases failed the initial total-entropy test. At 653–699 this falls to 1,605, with 21 cases using the updated ceilings to rule out a possible entropy assignment on at least one interval. These are finite inequalities on the inputs to the checker. The geometric and entropy derivations also require the written arguments.

## Labelled matchings

**AI research draft without independent human peer review.** The [matching theorem](matching.md) and [rank inequality with a defect](../formal/Frankl/RankDefect.lean) have Lean proofs for arbitrary finite ground sets. The checks below test the interpretation on small examples. Use C++20, Python 3.10 or later and the repository root.

~~~sh
set -euo pipefail
d=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fsanitize=undefined \
    -fno-sanitize-recover=all rows/matching.cpp -o "$d/matching"
"$d/matching" | diff -u rows/matching.txt -
python3 -IBS rows/matching_check.py | diff -u rows/matching-check.txt -
~~~

Both programs include all labelled union-closed $H$ containing the full set for $1\le s\le5$. In the theorem, if $H$ is nonempty and all coordinates pass the empty-base test, every point is present in a row of $H$ or $P$. Stability and union closure then imply the top row is present. The finite local tests outside the global stop are limited to the top-containing case.

* [matching.cpp](matching.cpp) adds rows in increasing binary order. Unions with earlier rows that are larger than the new row are forced later. The largest stabilising family is $P_{\max}=\{A:\forall X\in H,\ X\cup A\in H\}$. It contains $H$ and every admissible auxiliary family, so using it covers every possible choice of requests. The search reserves the one-step pairs, constructs the rest by augmenting paths and verifies every target against the rows of $H$. For each family outside the global stop and each coordinate, it keeps the inclusion-maximal sets of extra requests arising from one base. It tests every combination across the coordinates. Smaller requests are covered by restriction. In [the record](matching.txt), the weak matching outside the stop omits the requirements on the requested label in the target and the local implication. The last count on each main line concerns families failing even that matching despite $c(H_k)\ge k n_k$ for every $k$.
* [matching_check.py](matching_check.py) splits on the final coordinate. Its upper face contains the top of the smaller cube, and its lower face is an arbitrary union-closed subfamily of the stabiliser of the upper face. Only the upper face is reduced by permutations, with its exact orbit size as multiplicity. For full coverage at label $j$, the largest available base is the intersection of all rows $Y$ omitting $j$ for which $Y\cup\{j\}\notin H$, with empty intersection convention $V\setminus\{j\}$. This is optimal because conditioning additional coordinates to be present can only increase the probability of the increasing shadow event. The program counts full eligibility directly and checks both examples. It does not construct assignments. In [the output](matching-check.txt), the entries of each dimension line are dimension, number of families, global stops, direct and other requests on those stops, additional families admitting full local coverage, and the last count split by number of rows.

At five points the two counts agree on 2,747,402 families, 2,033,230 stops, 51,302,800 direct and 14,360,410 additional requests on those stops and 6,180 further families with full coverage. The C++ run checks another 1,586,217 combinations of local bases up to domination outside the stops.

## Five complete edges

**AI research draft without independent human peer review.** The [eight-point argument](bottom.md) has two routes. The first uses [653 members](fifteen.md), the star restriction on triples, and the six-point cap on quadruples. These local checks need Bash, Python 3.10 or later and the files in the repository. Run from the root.

~~~sh
set -eo pipefail
python3 -IBS free/check.py | diff -u free/checked.txt -
python3 -IBS free/recount.py | diff -u free/recounted.txt -
python3 -IBS free/tests.py | diff -u free/tests.txt -
python3 -IBS free/quad.py | diff -u <(head -5 free/balance.txt) -
~~~

The last command uses two enumerations of candidate lists of seven quadruples on six points. The [first five lines](../free/balance.txt) include 6,435 lists, 6,165 passing the common-point test and 22 representatives. See the [local verification notes](../free/verification.md#small-exclusions). Section 6 of the proof uses just the five-point tests for the local cap on seven points but requires the stronger [701-member bound](bridge.md). The section gives all seven arithmetic checks.

For the general [product inequality](../formal/Frankl/RareBlock.lean), [joint rows](../formal/Frankl/JointRow.lean), [eight-point bound](../formal/Frankl/FiveBottom.lean), [two-mark completion](../formal/Frankl/TwoMarks.lean) and [second high-degree point](../formal/Frankl/SidePair.lean), see the [Lean replay](../formal/README.md#separate-kernel-checks). The inputs to `Diagram`, in particular the [five-base order](directions-zh.md), and the local cap are explicit. The deductions about generators at the end of Section 5 and the second route in Section 6 are outside the current formalization.

## Edge signatures

**AI research draft without independent human peer review.** For the [two theorems](signatures.md), the main verification is in Lean. From [Global](../formal/Frankl/MinimumProjection.lean) the checks include projection size and degree loss, positivity of every edge count, the basic five-edge bound, recovery of a base, double counting with shattered pairs, simultaneous deletion, the bounds on a projected maximum and the three-tight-point application. Run the [formal replay](../formal/README.md#separate-kernel-checks). The written normalization to odd size and the representation of a global minimum by these hypotheses are separate.

The following checks explore small instances. No assertion in the formal proof relies on this code. Use Bash, C++20 and Python 3.10 or later at the repository root.

~~~sh
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fsanitize=undefined -fno-sanitize-recover=all rows/signatures.cpp -o "$d/signatures"
"$d/signatures" | diff -u rows/signatures.txt -
python3 -IBS rows/signatures_check.py | diff -u rows/signatures-check.txt -
~~~

[signatures.cpp](signatures.cpp) constructs every labelled union-closed base family $P$ on one through five points containing the top. At the visit to row $r$, union constraints imposed by earlier rows have already been collected. If $r$ is used, all its unions with earlier rows are at least $r$ in integer order. Thus inclusion and exclusion are exhaustive except for forced inclusions. Take $Q$ to consist of every $X$ with $X\cup P'\in P$ for all $P'\in P$. This is the largest possible $Q$ for testing the structural rules. For each mark $y$ require that the intersection of rows through $y$ in $Q$ is exactly $\{y\}$. Test base recovery, incomparability and unions at positions shattering every pair, the exact base degree identity, disjointness of lists and forced coordinates on every row above any witness in $Q$. The last necessary test uses $s>j+\sum c_B$, with symbols as in Sections 2–4. It does not assume that any enumerated family comes from a counterexample.

The [record](signatures.txt) counts families, marks, eligible marks, signatures, positions shattering all their pairs, total rows in the lists, cases above half the signature cube, cases passing the last necessary test, and the intersection of the last two classes. On five points there are 2,747,402 base families and 11,739,280 eligible marked families.

[signatures_check.py](signatures_check.py) uses arbitrary binary record families with no closure requirement. For every family on at most four positions it checks the exterior count, omission sum, and consequences of the strict inequality. The [second record](signatures-check.txt) gives dimension, number of families, equality count for the nonempty exterior bound, families above half, those passing the strict test and the largest surviving size (zero if none). For three positions the largest such size is 5 and for four it is 10. These are tests of the counting restrictions only.

## Three-mark completion

**AI research draft without independent human peer review.** The [theorem](three-marks.md) with exterior deficit eight, including the cost-seven tie on a smaller ground, has a [Lean proof](../formal/Frankl/ThreeMarks.lean). See the [kernel replay](../formal/README.md#separate-kernel-checks). The following supplementary checks use Bash, C++20 and Python 3.10 or later at the repository root.

~~~sh
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fsanitize=undefined -fno-sanitize-recover=all rows/three_marks.cpp -o "$d/three_marks"
"$d/three_marks" | diff -u rows/three-marks.txt -
python3 -IBS rows/three_marks.py | diff -u rows/three-marks-check.txt -
~~~

[three_marks.cpp](three_marks.cpp) fixes the marks on the first three of five labelled points. It visits all 1,373,701 union-closed families containing the empty row and the top. It decides membership of rows in descending binary order, so every union with a previously chosen row, other than the row itself, has already been decided. This tests all choices of three marks up to permuting the ground.

For every maximal missing bare row the program closes the first addition under unions and tests the old and new generator assertions by taking the union of all proper subrows. It applies each operation, directly recomputes closure, and verifies the three signed degree changes and the remaining allowance. In the second-addition cases it tries every maximal allowable second base. For families with all bases bare it tests joint generator existence whenever a mark is at half without a singleton. See the [record](three-marks.txt). Of 1,462,527 choices of first base, 15,138 use the second step. In 846 cases the base moves strictly upwards and trying to supply all missing traces at the first base would violate closure. The final three counts give the number of zero increments after each tested operation.

[three_marks.py](three_marks.py) independently tests the deficit arithmetic for all 64 masks. Then it enumerates union-closed trace families $K$ with empty trace, nonempty upper ideals $L$ missing the empty trace, and every larger system that can be used for the second addition. The [output](three-marks-check.txt) includes all 294 pairs $(K,L)$ and the thirteen-row example. The entries in `first_second_remaining` give the two addition counts and number of remaining zero increments, followed by the multiplicity. Neither program assumes the frequency hypotheses of the full theorem. The numerical application to families of size at most 692 also uses the [701-member argument](bridge.md).

## Two covering bases

**AI research draft without independent human peer review.** The [theorem](cover.md) uses the same minimality assumptions as the [signature proof](signatures.md). See [TwoBases.lean](../formal/Frankl/TwoBases.lean) and the [kernel replay](../formal/README.md#separate-kernel-checks). The formal parameters for the scores are any finite subset of points other than $i$ and real weights nonnegative on that subset. The proof does not require enumeration.

To repeat the supplementary tests, use Bash, C++20 and Python 3.10 or later from the repository root.

~~~sh
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -Wall -Wextra -Werror -O3 -fsanitize=undefined -fno-sanitize-recover=all rows/cover.cpp -o "$d/cover"
"$d/cover" | diff -u rows/cover.txt -
python3 -IBS rows/cover.py | diff -u rows/cover-check.txt -
diff -u <(sed -n '2,4p' rows/cover.txt) <(head -3 rows/cover-check.txt)
~~~

[cover.cpp](cover.cpp) enumerates labelled union-closed families $P$ containing the top on two through five points in decreasing row order. The marks are fixed to 0 and 1 by symmetry. Require $j_y\ge2$, a base containing $y$ but missing $z$, and try each integer $a\ge j_y$ with $2a<r$. Among deficit labels consistent with the choice of $y$, the smallest possible for $x$ is $\max(0,a+\mathbf 1_{\{j_x<j_y\}}-j_x)$. Require that at $z$ this minimum is at most $r-a-1-j_z$. The largest allowed deficit at $z$ gives the hardest common-row count. The smallest labels give the hardest score bound, checked on each coordinate mass.

The [record](cover.txt) lists dimension, families, eligible pairs $(P,a)$, nested pairs of bases, pairs missing part of the top, missed points attaining the deficit bound, instances attaining the common-row bound, missed points where omitting the tie rule would allow a smaller deficit with $j_x\ge2$, and incomparable pairs missing part of the top. The sixth and eighth columns count individual points with multiplicity across instances.

[cover.py](cover.py) uses subsets of the list of all rows and direct closure checks for every subfamily on at most four points. It checks every eligible pair of lower rows and each allowed deficit at $z$ for the count. Its first three [output lines](cover-check.txt) agree with the C++ run. It also constructs the two examples from Section 5 of the note, checking stability under unions and the available witnesses in $Q\setminus P$. The labels in these tests are local data. They need not come from degrees in a counterexample.

## Extension to 731

**AI research draft without independent human peer review.** The [proof](band.md) starts with the [701-member argument](bridge.md). It uses the preceding comparisons, the [double-deletion result](double.md), the [two covering bases](cover.md) and the [free-set calculations](../free/verification.md#nested-pairs-in-exterior-fibres). Its two additional internal bounds are reproduced below. The [six-in-ten calculation](../free/six_in_ten.md) is separate.

Use Bash with Node.js 18 or later, Python 3.10 or later and a C++20 compiler from the repository root. Allow space for three streams of about 190 MB each. For the earlier signed comparisons and the comparison cases with zero or one pair, see the instructions for the [685-member argument](#extension-to-685) and the [701-member argument](#extension-to-701).

~~~sh
set -euo pipefail
work=$(mktemp -d)
python3 -IBS free/nine.py | diff -u free/nine.txt -
node rows/band.cjs --test --exact
node rows/band.cjs --comparisons --exact | diff -u rows/band-triples.txt -
for n in 15 16 17; do
    node rows/band.cjs --stream "$n" --exact > "$work/s$n"
    node rows/band.cjs --stream "$n" --split | cmp "$work/s$n" -
    node rows/band.cjs --ledger "$n" --split > "$work/l$n"
done
(cd "$work" && sha256sum s15 s16 s17)
python3 -IBS rows/band_audit.py "$work/l15" "$work/s15" \
    "$work/l16" "$work/s16" "$work/l17" "$work/s17" | diff -u rows/band-audit.txt -
for method in grid rational; do
    flags=()
    if [ "$method" = rational ]; then flags+=(-DRATIONAL_HULL); fi
    g++ -std=c++20 -O3 -Wall -Wextra -Werror \
        -fsanitize=signed-integer-overflow,shift,integer-divide-by-zero \
        -fno-sanitize-recover=all "${flags[@]}" rows/band.cpp -o "$work/$method"
    for n in 15 16 17; do
        "$work/$method" "$n" < "$work/s$n"
    done | diff -u rows/band-suffix.txt -
done
~~~

The streams with LF line endings have these SHA-256 values.

~~~text
63c32b5ca0d1e00c9ffb74eaf1369d51c0f35a0926d10483ac7ae4d588fdccf9  s15
67fa854078ca7a9ae9cee6ba7b6124b3ae1354db1a75d8d0b8f3b547f4265744  s16
236b7454b6f70bd1c87159ce9ce16e9b4bd63af5bf63fab8ff1ff6d54a1144bb  s17
~~~

[band.cjs](band.cjs) checks the cover and the applicability of the comparison parameters. Its five new [comparison trees](band-triples.txt) use 4,957,707 nodes in total. The generator uses the earlier fixed-point arithmetic with BigInt products by default. The `--split` mode replaces eligible products by split integer arithmetic. The streams are identical.

[band_audit.py](band_audit.py) checks all 5,481 records against their ledgers. It reconstructs the reference function and row score on 4,001 grid points for each distinct table at each box index. This gives 1,865 tables, or 7,461,865 grid points. The independent evaluation uses 64-digit correctly rounded decimal logarithms and exponentials with adjacent representable numbers as bounds, rational arithmetic and directed integer operations at scale $10^{36}$. For an exponent interval $[a,b]$ it uses $e^{b-a}\le1+2(b-a)$ for $0\le b-a\le1/2$. It also checks the recorded maxima and curvature term. It evaluates the target by taking a direct minimum over all fifteen odd sizes, using the selected comparison as input. It reuses the [earlier audit](lift.py) for the correction at the empty row, entropy lower bound and fee per extra column. Altering the reference, score, target before correction, final target, entropy lower bound or additional-column fee on the first record must fail in each dimension range. See the [audit log](band-audit.txt).

[band.cpp](band.cpp) computes the suffix bounds with fixed-point arithmetic at scale $10^{11}$. The default affine minimization stores the first integer at which the next line is preferred. The second variant uses exact cross products for intersections and a binary search comparing adjacent lines at the requested argument. The [logs](band-suffix.txt) agree. Other parts of the suffix calculation are shared. The reported minima are in fixed-point units and capped at 10,000,000. A method counter records only the first successful method on each case. The thirteen-column and direct internal estimates are separate tests.

[Lifting projected edges](../formal/Frankl/LiftEdges.lean) and [divergence calculations](../formal/Frankl/RetainedLoss.lean) are included in the [Lean replay](../formal/README.md#separate-kernel-checks). The programs and the full implication from the hypotheses of the theorem to the two numerical conclusions have not been verified end to end in Lean.
