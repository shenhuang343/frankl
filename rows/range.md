# Deriving the size input from the fourteen-point theorem

**AI research draft without independent human peer review.** [中文证明](range-zh.md) · [Code](range.cjs) · [Output](ranged.txt) · [Upstream checks](upstream.md)

**Conditional theorem.** For a finite union-closed family of distinct finite sets with nonempty union, if every element belongs to strictly fewer than half of its members, there must be **at least 641 members**. At least three distinct nonzero incidence columns must have degree **at least 320**.

This route no longer assumes the 601-member theorem. The binary entropy inequality now also has a [proof with an explicit remainder](golden.md) and a [Lean theorem](../formal/Frankl/GoldenPair.lean).

A [separate fifteen-column calculation](fifteen.md) combines the four stages here with the weighted estimates to reach 653 members before invoking the fifteen-point theorem.

## Which results are used when

The argument uses two small-ground results. Their historical sources are described in the [replay notes](upstream.md).

1. The theorem on at most fourteen points, including its earlier inputs. This forces every strict counterexample to have at least fifteen distinct nonzero columns.
2. The [fifteen-point exclusion](https://github.com/long-mathematics/frankl-union-closed-sets/tree/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/fifteen), conditional on the 601-member lower bound, the fourteen-point theorem and the stated local inputs. Its [dependency note](https://github.com/long-mathematics/frankl-union-closed-sets/blob/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/fifteen/reductions/README.md) explains that the 601-member bound also supplies all smaller size lower bounds used there.

For the first input one can use the [density and size proof through thirteen](small.md) followed by the [six-column and entropy proof through fourteen](fourteen.md). It checks the row estimates afresh at fourteen points and needs no prior size bound of 601. The conditional exclusion at fifteen and its local inputs require separate review.

Take a strict counterexample of minimum size $m$, breaking ties by the smallest ground size $n$. By the [first reduction](README.md#1-reduction-to-a-residual-gain) we can keep the empty row, all columns are distinct, $m$ is odd and $m\ge2n+1$. Use the [directional proof](directions-zh.md) for a global minimum. We do not need a minimum restricted to families with a large ground to have these properties.

| Stage | Columns | Odd sizes | Free positions | Direct | Suffix | Cases by low count |
|---:|---:|:---|---:|---:|---:|---:|
| 0 | 15 | 31 to 559 | 6 | 682 | 1,119 | 7,833 |
| 1 | 15 | 561 to 599 | 6 | 608 | 1,193 | 8,351 |
| 2 | 16 to 308 | 33 to 617 | 7 | 600 | 1,201 | 9,608 |
| 3 | 16 to 319 | 619 to 639 | 7 | 579 | 1,222 | 9,776 |

Assume first that $m\le600$. The fourteen-point theorem gives $n\ge15$. For $n=15$ apply Stages 0 and 1. For $n\ge16$ use Stage 2. Both lead to a contradiction. Hence **every** strict counterexample has at least 601 members. This already gives the size hypothesis of input 2, including for a minimum taken separately on at most fifteen points.

We can now apply input 2. The global minimum has at least sixteen columns. If $m\le640$, Stages 2 and 3 exclude all remaining odd sizes. The [degree reduction](proof-zh.md#7-结论与度数) gives the third degree bound. Thus the new size calculation precedes the use of the fifteen-point input.

## Changes in the estimates

Use the [tilted law and reference function](README.md), the [recomputed comparisons](triples-zh.md), and the [same-history estimate and parallel-edge discounts](advance.md). These use parameters extracted from Long's packages. Their validity in the required ranges is checked by the underlying inequalities and the box tests. No size bound follows from the provenance of the parameters alone.

Let the column range be $[a,b]$, the odd row range $[l,M]$ and the chosen suffix length $k$. The row cap is
$$
 Q_m=c_0+\frac t2+
 \frac{2[n(c_2-c_0)+J(0)+J(1)+r_0-2c_0]-t}{2m}.
$$
For a power term with exponent $k_j$ put $d_j=\binom{k_j}2(a'_j)^2/14^2$, so $\xi_j(n)=a_j^2+(n-1)d_j$. For the exponential terms let $d_j=0$. The value `cost` bounds $\sum_j\beta_j\xi_j(15)$ from above. The value `fee` bounds $h_+^2\sum_j\beta_jd_j$. Starting with $n=a$, charge $h^2\,\text{cost}+(a-15)\,\text{fee}$ for the moment penalty. Each further column changes the lower estimate by at least $(c_0-c_2)/M-\text{fee}$ since $c_0\ge c_2$. Thus include
$$
 (b-a)\min\{0,(c_0-c_2)/M-\text{fee}\}
$$
in the lower estimate. In `sizeTerm` take the minimum over every odd $m$ in the stage. The lower approximation to the golden ratio is still safe since $mh\ge31\cdot .07>1$ even at auxiliary corners. The empty-row estimate uses $(1-e^{-v})V(0)-v/(lh_-^2)$ for $mR_0$. This is also valid for $MR_0$ since $M\ge m$ and $R_0\ge0$.

After an initial list of up to three positive-weight columns, choose six free positions among twelve for $n=15$, or seven among thirteen for $n\ge16$, by the [free-set theorem](../free/README.md). In either case the zero history throughout the suffix corresponds only to the empty row. Its mass is $1/(mh)$, bounded below by $1/(Mh_+)$. Use the first $k$ entries of the decreasing threshold sequence. If $r$ low bits are selected, apply the high-bit recursion at $k-r$, and keep the $r$-dependent discounts and weight bounds of the [second stage](advance.md). The adjusted mark account contributes $(a-r)L-\lambda_*$ outside the charged positions, where $L\ge0$ is a lower bound for each adjusted mark and the total increase was $\lambda_*$. Check each $r=0,\ldots,k$. These arguments do not use the earlier special treatment of unpaired omissions.

## Reproduction

Run in the repository root with Node.js 18 or newer. Use the [base comparison instructions](verification.md#testing-the-underlying-comparisons) to verify the original comparison tables as well.

~~~sh
node rows/range.cjs --exact --split
node rows/range.cjs --exact
~~~

Either command checks the box cover, six revised comparisons, four complete stages and the scalar subdivision. Compare to [ranged.txt](ranged.txt). The first command uses split products for the common fixed-point denominator. The second uses BigInt products throughout the scaled multiplications. Both use the exact comparison mode of `triples.cjs`. A short diagnostic or a single stage is available separately.

~~~sh
node rows/range.cjs --test
node rows/range.cjs 0
node rows/range.cjs 1
node rows/range.cjs 2
node rows/range.cjs 3
~~~

The last five commands skip the revised comparisons and the scalar subdivision. The diagnostic includes failure checks for an impossible column range, too few rows for the column minimum and requesting too many free positions. It tests both argument orders for signed products near the split thresholds.

### Split arithmetic

The optional fast path uses the [exact product identity](verification.md#extension-to-641) when the denominator is $10^{11}$, $|a|,|b|<4\cdot10^{14}$ and at least one input has magnitude below $10^{12}$. Put $a=10^5h+u,\ b=10^6i+v$ using floors. The absolute values of $h,i$ are at most $4\cdot10^9,4\cdot10^8$. The cross products $hv,iu$ have magnitude at most $4\cdot10^{15},4\cdot10^{13}$. Also $|hi|\le4\cdot10^{15}$ using the smaller input bound. All integer products and sums in the formula have magnitude below $2^{53}$. Before the last division the nonnegative remainder sum is less than $3\cdot10^{11}$.

For divisions by $10^5$ or $10^6$ the magnitude of the quotient is at most $4\cdot10^9$, where the adjacent floating-point spacing is at most $2^{-21}$. Any nonintegral exact quotient is at least $10^{-6}$ from an integer. The last quotient is less than three, with nonintegral values at least $10^{-11}$ from an integer. Thus the computed floors agree with integer floors, including for negative inputs. All other scaled products use signed BigInt division.

The four stages have 7,204 box checks and 35,568 low-count cases. The smallest certified excess in each stage is capped at $10^{-4}$ in units scaled by that stage's $M$. These computations check the finite choices. The complete proof still includes the written reductions and the [external small-ground inputs](upstream.md). It has not been formalized as a whole.
