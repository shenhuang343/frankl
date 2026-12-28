# A density and row-count proof through thirteen points

**AI research draft without independent human peer review.** [中文](small-zh.md) · [Four tables](four.txt) · [Size calculation](small.txt) · [Lean scope](../formal/README.md)

**Theorem.** Suppose a finite union-closed family of finite sets has nonempty union and at most thirteen distinct nonzero incidence columns. Some element occurs in at least half the members.

There is an [earlier computational proof](upstream.md#through-fourteen-points) of the thirteen-point result. The argument here removes the use of the twelve-point theorem, historical lattice enumeration, the thirteen-point case trees and the cited external local completeness tables. The [conditional size proof](range.md) can therefore use this argument through thirteen points. A [further argument](fourteen.md) extends this route through fourteen points. The conditional fifteen-point input still has outside dependencies.

## Reduction and upper bounds

Identify identical nonzero columns. This preserves the row count, closure and the frequencies of the retained points. Choose a strict counterexample among families on at most thirteen points, first minimizing its size $m$, then its ground size $n$. We can [keep the empty set](proof-zh.md#1-选取最小反例), with $m$ odd and $2\deg(i)\le m-1$. Replacing a minimal row by the empty row cannot merge two columns at this stage, since that would allow further reduction. In the [direction argument](directions-zh.md) all projections and subsequent deletions stay within the dimension restriction and have nonempty union. Thus we have five complete edges per direction and the additional inequalities for five or six edges.

Both routes use the [column estimate](../dozen/README.md) $m>1+12n$ once $m\le4096$. Neither route assumes a previous small-ground or small-size exclusion.

**Four-table route.** For $n\le6$, use $m\le2^n\le1+12n$. Otherwise put $2^nt_i=m-2\deg(i)\ge1$ and pass to complements. Strict positivity gives a [complete order](../audit/density-zh.md#4-列方向下界和排序引理-5). Use the first-zero sections and score
$$
 T=\tfrac76 m/2^n+\tfrac56t_2+\sum_{i=3}^n t_i
$$
from [the density proof](../density/README.md). The first section uses the local parameter $4/3$, since reducing the weight of the second sign can add at most $1/6$ per row. Section two has parameter $1/3$, and section $s\ge3$ has parameter $s-2$. Take P, Q, U, B over the full shadow interval, with caps $q=(.0335,.0100,.0237,.0890)$. From section five on use the linear bound on the section score with the integer shadow size. The last two sections are empty and the top contributes $n$. Hence
$$
 \tfrac76m+n-\tfrac76\le 2^nT\le n+\sum_{s=1}^4 2^{n-s}q_s+
 \sum_{s=5}^{n-2}(s-4)\left\lfloor 2^{n-s}/3\right\rfloor .
$$
At $n=7,\ldots,13$ the largest allowed odd numbers are $3,9,23,51,107,227,465$. In particular $m<4096$. Combining with the column estimate leaves 41 sizes for $n=12$, 154 for $n=13$ and none below. The [checker](four.py) verifies 692 leaves and the rational arithmetic.

**Alternative route.** The [two-downset theorem](../envelope/README.md) gives $3200000m<127947\cdot2^n$, since the empty set is present and the frequencies are strictly below half. This implies $m\le327$. The same column estimate and parity now leave 94 pairs, all with $n=12,13$ and $m\ge147$. See [SmallColumns](../formal/Frankl/SmallColumns.lean) for both numerical implications.

## Lower bounds from five final positions

Use the [entropy, score and edge estimates](proof-zh.md) in Sections 2–5, with [the improvements for equal histories and parallel edges](advance.md). In using these inequalities we discard the original size and dimension assumptions of those papers as follows.

* Pick at most three positive-weight columns $I$ attaining the largest prefix gain. At least nine columns remain. In any eight of them there is a free five by [the local argument](../free/proof-zh.md#一局部限制). This uses just the five-point common-element exclusion and the eight-point calculation with all six-sets. Put those five last. The zero history then identifies the empty row.
* The [binary entropy inequality](golden.md), [triple reduction](triples-zh.md) and the 104 base comparisons are independent of the size range. Recheck the six revised comparisons.
* In the [range calculation](range.md) take $a=12,b=13,l=147$, with $M=465$ or $327$. The row price uses the true lower dimension $a$. Each power cost $\xi_j(n)=a_j^2+(n-1)d_j$ is nondecreasing since $d_j\ge0$. Charging the value at dimension 15 therefore suffices, with zero increment $(a-15)_+\operatorname{fee}$ and the existing nonpositive correction across $b-a$ columns. The 14 in the tangent parameter is a choice of scale. [RowPower](../formal/Frankl/RowPower.lean) proves the dimension-dependent tangent inequality directly for missing-bit indicators, including the rank correction.
* Use the first five entropy thresholds, testing each possible low count $0\le r\le5$. Use the previous recurrence for $5-r$ high positions. With a common nonnegative mark bound $L$ after a weight charge, use $(12-r)L-\lambda_*$ for the remaining marks. The parallel-edge discount and the low-position ordering use just $r$. The empty-row price uses the new size interval. We have $lh_->1$ throughout.

| Odd sizes | Boxes | Direct | Using final positions | Cases by low count |
|:---|---:|---:|---:|---:|
| 147 to 327 | 1,801 | 1,771 | 30 | 180 |
| 147 to 465 | 1,801 | 953 | 848 | 5,088 |

The [size check](small.cjs) gives a strict contradiction in either rectangle. This excludes the chosen counterexample.

## Reproduction

From the repository root with Python 3.10 or newer, Node.js 18 or newer and a C++17 compiler, the four-table route runs offline. The C++ program is a second check of the column estimate.

~~~bash
set -eo pipefail
python3 -IBS rows/four.py | diff -u rows/four.txt -
python3 -IBS free/local.py
(
  cd dozen
  d=$(mktemp -d)
  g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv direct.cpp -o "$d/direct"
  {
    sha256sum witnesses.txt
    python3 -IBS edges.py
    python3 -IBS replay.py
    "$d/direct"
    python3 -IBS negative.py "$d/direct"
  } | diff -u checked.txt -
  unlink "$d/direct"
  rmdir "$d"
)
node rows/triples.cjs | diff -u rows/triples.txt -
node rows/triples.cjs --exact | diff -u rows/triples-exact.txt -
node rows/small.cjs | diff -u rows/small.txt -
node rows/small.cjs --split --exact | diff -u rows/small.txt -
~~~

For the alternative density proof, use [the two-downset checks](../envelope/README.md#5-verification) including the separate small-dimension inputs. The size program runs both rectangles and also counts the candidate pairs under the alternative threshold. Neither rectangle needs a successful check of the other. Both use the same column bound and row inequalities.

See [verification](verification.md) for the source of the numerical parameters, interval proofs and rounding modes. The finite checks verify inequalities for those parameters, independently of any upstream claim about family size. The two modes share mathematical logic. The Lean results verify parts of the argument, including the boxed size reductions given the numerical bounds. The complete theorem, the interval programs and their correspondence to the proof still require review. Frankl's conjecture in general remains open.
