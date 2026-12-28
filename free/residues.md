# More internal rows from sizes modulo two and three

**AI research draft without independent human peer review.** [中文证明](residues-zh.md) · [Polynomial lemma](polynomial.md) · [Integer checks](residues.txt) · [Reproduction](verification.md#trace-polynomials-and-residues)

Let $\mathcal F$ be a finite union-closed family containing the empty set with nonempty union, each column occurring in strictly fewer than half its rows. An internal row on a set of columns $V$ is a complete row contained in $V$. Count the empty row once. A free set contains no nonempty row.

**Theorem.** If there is no free set of the indicated size, the number of internal rows satisfies the following bounds, with no restriction on the family size.

| Columns | Excluded free size | [Earlier bound](trace.md) | Here |
|---:|---:|---:|---:|
| 12 | 7 | 186 | **209** |
| 13 | 8 | 126 | **146** |
| 14 | 8 | 364 | **399** |

For example, if at most 145 rows vanish on all columns outside a given thirteen, those thirteen contain a free eight. This is useful for [zero-event entropy estimates](../rows/eighth.md). Further arguments are required to exclude counterexamples of a given size.

## 1. Support and deletion

Write $s$ for the number of columns actually used by the internal rows. Their support itself is a row by union closure. If the transversal number is $\tau$, the maximum free size is $|V|-\tau$. Removing unused columns preserves $\tau$. The [local restrictions](README.md) and [seven- and eleven-point theorem](seven.md) give the following thresholds without a family size condition.

| $a$ | 0 | 1 | 2 | 3 | 4 | 5 to 6 | 7 to 10 | At least 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Guaranteed free size $f(a)$ | 0 | 1 | 2 | 2 | 3 | 4 | 5 | 6 |

Thus $\tau\ge6$ forces $s\ge12$, and $\tau\ge7$ forces $s\ge13$. It suffices to check the following four support cases. Divide the numerator by $10^{10}$ for a lower bound on the number of **nonempty** internal rows. Take its ceiling and add the empty row.

| $s$ | Lower bound on $\tau$ | Numerator | Internal rows at least |
|---:|---:|---:|---:|
| 12 | 6 | 2070766936799 | 209 |
| 13 | 6 | 1440166698712 | 146 |
| 13 | 7 | 5380142855453 | 540 |
| 14 | 7 | 3975292786096 | 399 |

The third line uses only the [deletion equations and initial triple cap](README.md). The other three add the singleton extension inequalities there, the [local caps and inclusions within present and missing sets](balance.md), and the two estimates below. We need no size-dependent free half theorem. When only thirteen of fourteen columns are used, the third line gives more than required.

## 2. Two counts at each path

Fix a deletion path on which the current support has size $b$ and the transversal number is at least $t$. Fix a present row $A$ of size $a$, allowing $A=\varnothing$. An extension on the remaining $r=b-a$ positions is a set $X$ for which $A\cup X$ is present. Let $N_i$ count extensions of size $i$. In particular $N_0=1$.

**Two-point extensions.** Regard them as edges of a graph with degrees $d_v$. Each pair of adjacent edges has union a three-point extension, and each triple accounts for at most three such pairs. For any positive integer $l$,

$$
 2lN_2-r\binom{l+1}2
 \le\sum_v\binom{d_v}2\le3N_3 .
$$

The left inequality sums $\binom{d_v}2\ge l d_v-\binom{l+1}2$. We use this only for $a>0,r\ge3,1\le l<r$.

**Residues.** The extensions form a union-closed family containing the empty set. Their transversal number is at least $u=t-a+f(a)$ since one may complete a transversal by at most $a-f(a)$ points within $A$. Restrict the extensions to any $k$ remaining points. Their transversal number is at least $j=u-r+k$. Take $p=2$ or 3, and a nonempty subset $D$ of the nonzero residues with $|D|<j$. The [polynomial lemma](polynomial.md) gives at least $2^{j-|D|}$ extensions with size avoiding $D$. Remove the empty extension and sum over all $k$-sets to obtain

$$
 \sum_{\substack{1\le i\le k\\ i\bmod p\notin D}}
 \binom{r-i}{k-i}N_i
 \ \ge\ \binom rk\left(2^{j-|D|}-1\right).
$$

We use $k\ge p$. Multiply both types of inequality by the joint indicator of the path and the presence of the specified row. Averaging replaces $N_i$ by $\binom ri Q(a,a+i)$ in the nested probability coordinates of the deletion argument. For $a=0$ the singleton and pair counts vanish.

## 3. Scope

The [main verifier](residues.py) uses probabilities and the [recount](recount_mod.py) uses expected pair counts. They use the same multipliers and give identical numerators before rounding in all four cases. The 6 or 7 in a multiplier filename indicates the transversal lower bound. The moduli used are two and three.

The [rank polynomial file](../formal/Frankl/RankPolynomial.lean) proves the residue avoidance lemma and the [extension file](../formal/Frankl/WitnessChains.lean) proves the hitting estimate. The deletion combinations, graph count and numerical conclusions are checked outside Lean.
