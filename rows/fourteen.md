# A proof through fourteen points using the final six columns

**AI research draft without independent human peer review.** [中文证明](fourteen-zh.md) · [Patterns](six.json) · [Size ceilings](dense.txt) · [Lean scope](../formal/README.md)

**Theorem.** Suppose the union of a finite union-closed family of finite sets is nonempty. If the incidence columns have at most fourteen distinct nonzero values, some element occurs in at least half the members.

There is an [earlier computational proof](upstream.md#through-fourteen-points). This route starts with the [alternative proof through thirteen](small.md), caps the size of a minimum on fourteen points at 601 and then excludes every remaining size. It needs no prior lower bound of 601. The general conjecture remains open.

## 1. The last six columns

Consider a strict counterexample with $n\ge14$ columns. Adjoin the empty member if absent, preserving strict failure, and count it in $m$. Use the minimum-shadow order of the [two-downset proof](../envelope/README.md). Complementing the rows gives positive deviations $2^nt_i=m-2\deg(i)$. The [stopping lemma](../audit/density-zh.md) therefore allows a complete order. In the original family, the rule on the remaining set $V$ of $r$ columns is to minimize
$$
 |U_i(V)|,\qquad U_i(V)=\{Y\subseteq V:\ \exists A\in\mathcal F,\quad i\in A\subseteq Y\}.
$$
Removing $i$ and complementing in the other $r-1$ columns recovers the downset from the ordering rule. Thus $3|U_i(V)|<2^{r-1}$. If the minimum is positive, each remaining column occurs in some row contained in $V$. Taking their union gives $V\in\mathcal F$.

Write $P$ for the rows contained in the last six columns, including the empty row. We show
$$
 |P|\le15,\qquad D(P)=\sum_{x\in P}(107-16|x|)\le602,\qquad
 |P|=15\ \Longrightarrow\ D(P)\le597. \tag{1}
$$

Use only the [local restrictions](../free/README.md) here. There are no singletons or pairs. Within any five points the nonempty internal rows, if present, have a common point. Each point belongs to at most two triples. These restrictions apply at all sizes.

Start with the empty row alone on the final two points. Put the preceding point $i$ in front of a family $H$ on $r-1$ points. The new rows $J$ containing $i$ form a union-closed family, possibly empty. If nonempty it contains $V$. Extend this section in increasing mask order, stopping a branch as soon as its upward closure is too large. Require $x\cup y\in J$ for $x\in H,y\in J$. Test the local restrictions and compare $|U_i(V)|$ with every other shadow. The empty section always leaves a valid extension.

The [first program](six.py) identifies families up to permutations after each step. Any relabelling of the old points transports the earlier order and all possible extensions bijectively. Column signatures restrict the permutations tried in computing a representative. The program compares the entire relabelled families. The [second program](six_audit.py) keeps all ordered labels and works in complements. Two nested downsets in one lower dimension give the two faces of every downset. Each nonempty section in complements contains zero and all maximal elements of its downset. Test the remaining choices by intersection closure, the same local conditions and the minimum shadow rule.

| Points | Nonempty sections | Classes | Ordered labelled families |
|---:|---:|---:|---:|
| 3 | 1 | 2 | 2 |
| 4 | 4 | 5 | 7 |
| 5 | 88 | 31 | 107 |
| 6 | 8,572 | 10,607 | 129,002 |

### Local weights

Each of the [120 records](six.json) gives a pattern of rows on six points and a nonzero vector $w$ of nonnegative integers. Sets are masks from 0 to 63 with the low bit corresponding to the first weight. If a pattern is present, take its union closure $C$ including the empty row. For each fixed outside part, the traces of all rows with this part form a union-closed family $B$ on the six points. They are also stable under adjoining a member of $C$. Set
$$
 v(x)=\sum_{i=1}^6 w_i(2\mathbf1_{i\in x}-1).
$$
If $\sum_{x\in B}v(x)\ge0$ for every such family, summation over outside parts gives $\sum_i w_i(2\deg(i)-m)\ge0$, impossible in a strict counterexample.

It suffices to check closures of collections of negative rows. Starting with all negative rows of an actual $B$ generates a subfamily of $B$ with only nonnegative rows left out. Given a stable union-closed family $K$, adjoining one row $x$ generates exactly
$$
 K\cup\{x\cup y:y\in C\cup K\}. \tag{2}
$$
It contains $x$ since $\varnothing\in C$. The family $C\cup K$ is union-closed and $K$ is stable under joins with $C$. Thus the right side already meets both closure conditions. Every row there is forced.

The [first search](six.txt) branches on including a negative row or forbidding it. Branches forcing a forbidden row are inconsistent. If adding the charges of all undecided negative rows still leaves a nonnegative total, every completion passes. The [other search](six-audit.txt) repeatedly intersects complemented rows to stability. It tries negative rows in order of decreasing size of the complement. An intersection involving a newly added row cannot force an earlier distinct row, since equality in size requires equality with the new row. This program also stops a branch if the remaining negative charges cannot suffice.

The two searches visit 413,140 and 254,368 nodes. The first covers all 3,579 high-scoring classes by containment up to permutation. The second constructs 52,062 distinct relabelled patterns. For each candidate it eliminates patterns requiring an absent row. All 42,957 candidates of score above 602 retain at least one pattern. The remaining candidates give (1). No realizability of a remaining candidate is needed.

## 2. Finite size ceilings

Use the same weighted sum of deviations as in [the density proof](../envelope/README.md),
$$
 T=m/2^n+\tfrac{11}{16}(t_2+t_3)+\sum_{i=4}^n t_i.
$$
Every $2^nt_i$ is a positive integer of the same parity as $m$. With $\delta=1$ for odd size and $2$ for even size,
$$
 8\cdot2^nT\ge 8m+(8n-13)\delta. \tag{3}
$$

Partition by first zero in the complements, equivalently first present point in the original family. Work in eighths. For the first eight sections use the same tables, applicability conditions and rounding rules as in Sections 2–4 of the density proof. Use height 1, so all rows are retained. With a sectional bound $q_s$, take $\lfloor8\cdot2^{n-s}q_s\rfloor$. Section 3 can be rounded down to a multiple of 16 for even $n$, or 8 for odd $n$, since its original row score is $1+2|X|-(n-3)$. In sections 6 to 8 take the minimum with $(8s-37)\lfloor 2^{n-s}h_s\rfloor$ where $h_s$ is the upper endpoint for the shadow density. For $9\le s\le n-6$ use just the latter bound at $h_s=1/3$. This gives a subtotal bound $B_n$.

The remaining rows are exactly $P$, including the empty row once. They omit columns 2 and 3 in the original family. Their contribution to the left side of (3) is
$$
 \sum_{x\in P}(8n-5-16|x|)=D(P)+8(n-14)|P|.
$$
By (1), splitting at 14 and 15 rows gives the upper bound $R_n=\max(602+112(n-14),597+120(n-14))$. The [calculation](dense.py) obtains the same $B_n$ with the two partitions of 25,920 and 23,328 boxes in the density proof. Applying $8m+(8n-13)\delta\le B_n+R_n$ gives the following [ceilings](dense.txt).

| $n$ | $B_n$ | $R_n$ | Odd $m$ | Even $m$ |
|---:|---:|---:|---:|---:|
| 14 | 4,316 | 602 | 601 | 590 |
| 15 | 9,370 | 717 | 1,247 | 1,234 |
| 16 | 19,652 | 837 | 2,545 | 2,532 |
| 17 | 40,422 | 957 | 5,157 | 5,140 |

This calculation is for unweighted strict failure. The local counts and weights used to obtain (1) would require a separate argument in a weighted family.

## 3. Closing the fourteen-point case

Identify equal nonzero columns. If there is a strict counterexample on at most fourteen points, minimize its size and then its number of columns within this class. The [small-ground reduction](small.md) gives odd size and allows us to retain the empty row. The alternative proof through thirteen gives $n=14$. Hence $m\le601$. The [finite column inequality](../dozen/README.md) yields $m>1+12\cdot14=169$. There are exactly 216 odd sizes from 171 through 601.

The [directional lemma](directions-zh.md) applies, since the projections and deletions remain on at most fourteen points. Use only the estimates in the following proofs, independently of any lower bounds on size or ground set quoted in their statements.

* Use the [row and suffix argument](README.md), [six revised comparisons and same-history estimate](advance.md), [triple proof](triples-zh.md) and [binary entropy theorem](golden.md). The prefix has at most three distinct columns, leaving at least eleven. The [free-set proof on eleven points](../free/README.md) gives six free final columns since $m\le900$. The all-zero history at each such position comes only from the empty row.
* In the [size calculation](range.md), set $a=b=14$. Pay $\xi_j(14)=a_j^2+13\binom{k_j}2(a'_j/14)^2$ for each power test and use 14 marks. Each interval $m_0\le m\le M$ has $m_0 h_->1$. Use the original distribution on the first two intervals, with thresholds $.026,.025,.024,.022,.020,.019$.
* On the last interval use the [empty numerator and target correction](lift.md) with $L=1.46$. Use zero prefix deduction and zero middle entropy credit. Use the [scalar and edge estimates](weighted.md), selecting eight edges if there are at least eight. Box 891 uses the earlier `alternate` coefficients. Boxes 821, 824 and 826 use original comparison 91, mode 93, in zero-based indexing. They lie in its ranges $.212\le p-W\le.238$ and $.395\le p\le.398$. They share the coefficients
$$
 (-4.1124,\ 10.6555,\ 5.48,\ 5.1331,\ 1.7365,\ -2.096,\ -8.7066,\ 4.5016)
$$
with zero coefficients on the extra tests. The row program checks the domain and quadratic coefficient.

Use thresholds $.038,.037,.036,.035,.032,.027$ in the last interval. With $r=0,\ldots,6$ low-entropy positions, first test the necessary [total entropy inequality](lift.md)
$$
 \log(581h_-)+1.78p_-+3.27W_--\frac{L\log L}{581h_-}
 \le (14-r)h_2(p_+)+\sum_{j\le r}\theta_j .
$$
If it fails strictly, the case is impossible. Otherwise use the seven earlier methods followed as needed by the four methods with feedback in the same proof. There are six final positions, $14-r$ other marks and zero extra columns. This argument needs no choice between two suffix lengths or internal row-count assumption.

| Odd sizes | Boxes | Direct | Suffix boxes | Cases split by $r$ |
|---|---:|---:|---:|---:|
| 171–539 | 1,801 | 703 | 1,098 | 7,686 |
| 541–579 | 1,801 | 619 | 1,182 | 8,274 |
| 581–601 | 1,801 | 600 | 1,201 | 8,407 |

See the [first two intervals](fourteen-early.txt) and the [final interval](fourteen-suffix.txt). Of the 8,407 final cases, total entropy excludes 1,201. Among the other 7,206 cases, 23 use feedback. This rules out the proposed minimum.

## 4. Scope

The [size proof](range.md) can now use this route to obtain the fourteen-point theorem and then prove 601 before invoking the conditional fifteen-point exclusion. That exclusion and its local inputs still require separate verification. [LocalWeights](../formal/Frankl/LocalWeights.lean) proves the summation over fibres, negative-row reduction and (2). [SixTail](../formal/Frankl/SixTail.lean) checks the top-row implication, change of scale, deficit, parity and final intervals. The finite searches, combined sectional estimate, entropy arguments and full translation to the computational inputs are outside these Lean proofs.

## Reproduction

Use the [checks through thirteen](small.md#reproduction), the [local and free-set checks](../free/verification.md) and both [density-table checks](../envelope/README.md#5-verification). In particular the numerical triple comparisons and six revisions are inputs. The [verification guide](verification.md) gives their provenance and describes the two arithmetic modes. The earlier 685- and 701-member **conclusions** are not needed. The following commands check the new certificates from the repository root, using Bash, Python 3.10 or later, Node.js 18 or later and a C++20 compiler.

~~~bash
set -euo pipefail
d=$(mktemp -d)
python3 -IBS rows/six.py | diff -u rows/six.txt -
python3 -IBS rows/six_audit.py | diff -u rows/six-audit.txt -
python3 -IBS rows/dense.py | diff -u rows/dense.txt -
node rows/fourteen.cjs --test
for mode in --split --exact
do
    node rows/fourteen.cjs --early "$mode" | diff -u rows/fourteen-early.txt -
done
node rows/fourteen.cjs --stream --split > "$d/boxes"
node rows/fourteen.cjs --stream --exact | cmp "$d/boxes" -
sha256sum "$d/boxes"
node rows/fourteen.cjs --ledger --exact |
    python3 -IBS rows/lift.py --fourteen "$d/boxes" | diff -u rows/fourteen-audit.txt -
g++ -std=c++20 -Wall -Wextra -Werror -O3 \
    -fsanitize=signed-integer-overflow,integer-divide-by-zero \
    -fno-sanitize-recover=all rows/suffix.cpp -o "$d/suffix"
"$d/suffix" --fourteen < "$d/boxes" | diff -u rows/fourteen-suffix.txt -
"$d/suffix" --fourteen --scan < "$d/boxes" | diff -u rows/fourteen-suffix.txt -
~~~

The LF row stream has SHA-256 `14401670813e6ceae1f1567429023e80ff4d383e74ed6e1e82053c004c00b8df`. Generate it with [fourteen.cjs](fourteen.cjs), which verifies the cover and uses the common arithmetic and scalar checks. The [rational audit](fourteen-audit.txt) checks the header, zero-score reference, correction and entropy floor against the ledger and the stream. It inherits the uncorrected target. See the [arithmetic notes](verification.md#extension-to-701) for the Taylor bounds and coverage. Both suffix runs use the same inputs and give the same summary, with and without the lower envelope of prices. Additional controls rejected changes to the index, size, number of columns, prefix reserve, deduction and column fee, incompatible modes and an empty stream. The eleven method counts omit the separate total entropy exclusions. On rows 581 through 601 the smallest recorded positive excess is $0.00007560686$ at the program's scale.
