# The extremal projections on twelve to seventeen marks

**AI research draft without independent human peer review.** [中文](pair-second-zh.md) · [General description](pair-models.md) · [Lean classification](../formal/Frankl/PairSecondModel.lean) · [Lean count](../formal/Frankl/PairSecondCount.lean) · [Independent verification](check_pair_second.py)

For $12\le n\le17$ fix $n$ labelled marks including the pair $p,q$. Put $m=n-2$, $d=m-1$, and write $W$ for the remaining $m$ marks. Among prescriptions that fail Frankl-completeness on the marks, the [maximum](pair-optimum.md) of the number of internal unions containing both $p,q$ is $865\cdot2^{n-12}$. A projection $A$ is the family of these unions after deleting the pair. We count each different projection once.

**Theorem.** Choose $i\in W$. In $S=W\setminus\{i\}$ choose four elements $Z$ and then five elements $F$ disjoint from $Z$. Choose a pair $J\subseteq S\setminus Z$ with no restriction on its intersection with $F$. The list of extremal projections, without repetitions, is
$$
 \begin{aligned}
 A_{i0}&=\{X\subseteq S:X\cap J\ne\varnothing\},\\
 A_{i1}&=\{X\subseteq S:X\cap Z\ne\varnothing\ \text{or}\ F\subseteq X\}.
 \end{aligned} \tag{1}
$$
Thus there are $m\binom{m-1}{4}\binom{m-5}{5}\binom{m-5}{2}$ projections. Up to relabelling the only parameter is $t=|F\cap J|$, with $\max(0,14-n)\le t\le2$.

| Marks | Maximum rows | $t=0$ | $t=1$ | $t=2$ | Total |
|---|---|---|---|---|---|
| 12 | 865 | 0 | 0 | 12,600 | 12,600 |
| 13 | 1,730 | 0 | 69,300 | 138,600 | 207,900 |
| 14 | 3,460 | 83,160 | 831,600 | 831,600 | 1,746,360 |
| 15 | 6,920 | 1,081,080 | 5,405,400 | 3,603,600 | 10,090,080 |
| 16 | 13,840 | 7,567,560 | 25,225,200 | 12,612,600 | 45,405,360 |
| 17 | 27,680 | 37,837,800 | 94,594,500 | 37,837,800 | 170,270,100 |

## 1. A gap between possible boundary counts

In the [general description](pair-models.md) the upper section $E$ is increasing and omits $b_d=31\cdot2^{d-9}$ rows. This follows by the binary recursion, or from nesting and the two endpoint computations $b_9=31$, $b_{14}=992$. Fill out the upper cube to dimension 14 by adding $14-d$ freely varying coordinates. Every count scales by $2^{14-d}$ and the new coordinates have imbalance zero. The omitted downset now has size $k=992$. Its edge boundary $B$ is the sum of the directional zero-minus-one imbalances in integer units. The strict test implies $24B<100k$, so $B<4134$. The minimum is $\Phi_{14}(992)=4128$.

Split in any direction. If $l$ of the omitted rows are in the upper half, $0\le2l\le k$ and
$$
 B\ \ge\ k-2l+\Phi_{13}(l)+\Phi_{13}(k-l)
 = \Phi_{14}(k)+2g(k,l),\qquad
 g(k,l)=f(k)-f(l)-f(k-l)-l ,
$$
where $f(k)$ counts one-bits in the integers below $k$. The [binary edge inequality](../formal/Frankl/Profile.lean) gives $g(k,l)\ge0$. The even and odd identities for $f$ give
$$
 g(2k,2l)=2g(k,l),\qquad
 g(2k,2l+1)=g(k,l)+g(k,l+1)+1 .
$$
At $k=62$ the 32 possibilities for $l$ give $g\ge1$ except at $0,30,31$. After doubling once the only exceptions to $g\ge1$ are $0,60,62$. From then on the exceptions are nonadjacent. A lower bound $a\ge1$ away from the exceptions becomes at least $a+1$ away from their doubles, since every odd split has at least one nonexceptional neighbor. Thus at $k=992$ the bound is $g\ge4$ unless $l=0,480,496$. Any other split would force $B\ge4136$.

[Recursion and the 32 checks](../formal/Frankl/PairSplitLoss.lean) · [Scaled counts](../formal/Frankl/PairSplit992.lean) · [Directional values](../formal/Frankl/PairSecondDirections.lean)

## 2. Recovery and converse

Every imbalance $k-2l$ is $992$, $32$ or zero. Let $z,f$ count the first two types. Since $4128\le B<4134$, division by 32 gives $31z+f=129$. The constraint $z+f\le14$ forces $z=4,f=5$. Call their coordinate sets $Z,F$. None is an added coordinate.

Every missing row avoids $Z$. Among the $2^{10}$ rows avoiding $Z$, exactly 32 belong to $E$. In each direction of $F$, the difference between the counts with and without the coordinate in these 32 rows is precisely 32, by taking complements inside the ten-dimensional cube. Thus all 32 contain all of $F$. The number of such rows is exactly $2^{10-5}=32$, giving (1) after dropping any added columns.

If $J=\{j,k'\}$, the strict inequality now reduces to
$$
 D_j+D_{k'}<100\cdot992-24\cdot4128=128.
$$
Here $D$ denotes the scaled imbalance. This excludes either member of $J$ from $Z$, and allows every pair in $S\setminus Z$ since the sum is then at most 64. Conversely the explicitly given $E$ has these same counts, so the strict inequality proves failure by the [general test](pair-models.md). This argument concerns the projection and its pure prescription. Further prescribed rows might force completeness.

The [general uniqueness argument](pair-models.md) recovers $i,J,E$. The singleton rows of $E$ recover $Z$. The unique smallest member of $E$ avoiding $Z$ is $F$. These operations commute with permutations, so relabelling is possible exactly for equal $t$. The number for fixed $t$ is
$$
 \frac{m!}{4!\,t!\,(5-t)!\,(2-t)!\,(n-14+t)!}.
$$
Indeed a permutation fixing the projection fixes $i$ and preserves the parts $Z$, $F\cap J$, $F\setminus J$, $J\setminus F$ and all remaining coordinates. It acts arbitrarily inside each part. Summing gives the count in the theorem.

[Forced sizes](../formal/Frankl/PairSecondParts.lean) · [Upper section](../formal/Frankl/PairSecondUpper.lean) · [Converse](../formal/Frankl/PairSecondWeights.lean) · [Unique labels](../formal/Frankl/PairSecondUnique.lean) · [Counts](../formal/Frankl/PairSecondLabels.lean) · [Verification scope](verification.md#twelve-through-seventeen-marks)
