# A free half on every restriction through 2,084 members

**AI research draft without independent human peer review.** [中文证明](balance-zh.md) · [Integer log](balance.txt) · [Reproduction](verification.md#free-sets-through-2084-rows) · [Formal scope](../formal/README.md)

The [nested pair calculation](pairs.md) gives a free seven among twelve through 750 rows, a free seven among thirteen through 2,478, a free eight among fourteen through 800 and a free nine among sixteen through 1,168.

Let $\mathcal F$ be a union-closed family of $m$ distinct finite sets with nonempty union. Assume each element occurs in strictly fewer than half the members. Call members rows and elements columns. A set of columns is **free** if it contains no complete nonempty row.

**Theorem.** For $m\le2084$, every finite choice $V$ of columns contains a free set of size at least $\lceil|V|/2\rceil$. In addition,

* every 16 columns contain a free nine for $m\le1128$,
* every 18 contain a free ten for $m\le1754$.

For $|V|\ge21$ a free half follows from union closure, minimum nonzero row size three and $m\le2814$ alone. This part has a [direct Lean proof](../formal/Frankl/Transversal.lean). The smaller cases use finite integer certificates. **These bounds describe the structure required of a counterexample.** Excluding counterexamples in these size ranges would require more work. The general conjecture remains open.

The [earlier proof through 900 members](README.md) supplies the local restrictions and deletion equations and describes the link with [Long's counts](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601/count.md). Here we keep track of the sizes of successive unions of witnesses to a minimum transversal. In each exterior layer we also track the size of the remaining support, allowing the layer to disappear. We do not assume minimality or the fifteen-point exclusion.

## 1. Counting twice from a minimum transversal

Consider just the rows contained in $V$. Take a smallest set $T$ meeting all nonempty such rows. Its size $t$ is the transversal number. A largest free subset of $V$ has size $|V|-t$. For each $i\in T$ take a row $W_i$ meeting $T$ in $\{i\}$. Otherwise $i$ could be removed. For each nonempty $U\subseteq T$ the union of the corresponding witnesses meets $T$ in $U$. This gives $2^t-1$ distinct nonempty rows.

If a point $e$ is in at least $k$ witnesses, at least $2^t-2^{t-k}$ of these unions contain $e$. Delete $e$ and all rows containing it. The remaining family has transversal number at least $t-1$, since one can add $e$ to any transversal of the remaining rows. For $t\ge1$ the two disjoint counts give at least

$$
 2^t-2^{t-k}+2^{t-1}-1
$$

nonempty rows. For $|V|\ge21$ and $m\le2814$ we have $t\le11$ since $2^{12}-1=4095$. The sole outstanding case is $|V|=21,t=11$. Each $W_i$ uses at least two points outside $T$, giving at least 22 incidences on ten points. Take $k=3$. The bound gives $2048-256+1024-1=2815$, a contradiction.

## 2. Local bounds on the number of rows

Use the [five-point restrictions and triple degrees](README.md) and the [seven- and eleven-point theorem](seven.md). There are no singleton rows or pairs. The nonempty rows within any five points have a common point if there are any, and include at most two triples. A point belongs to at most two triples. Every seven points have a free five and every eleven have a free six. We need two more bounds.

**At most six quadruples on six points.** The [checker](quad.py) lists the $\binom{15}{7}=6435$ choices of seven quadruples. The common point condition on five points excludes 270. The other 6165 are covered up to relabelling by [22 weight vectors](weights/quad.json). Group rows with the same exterior. Within the six points each resulting layer is closed under unions and under adjoining any of the prescribed rows by union. For each representative the [union](../rows/six.py) and [complementary intersection](../rows/six_audit.py) searches both verify that every layer has nonnegative charge under the rule below. Both the enumeration and the charge test are repeated without a solver.

**At most sixteen five-sets on seven points.** Suppose seventeen are prescribed. Each six-set contains at least two of them, so all six-sets and the top occur. Give every point weight one. In general, with weights $w_i$, charge the restriction $X$ of a row in a layer by $2\sum_{i\in X}w_i-\sum_iw_i$. Nonnegative charge in every layer contradicts the strict frequency bounds by summing over layers.

Take a nonempty layer $H$. If it has common points, use the [common-point calculation in Section 3](seven.md). For one common point the baseline is $-1$, and each of fifteen five-sets containing it contributes at least $3/10+3/6$ above baseline. For two common points the five forced six-sets and the top already pay 32 against at most eight in negative charges. For three or more the top suffices.

With no common point all six-sets and the top are in $H$. Let $c,b$ count missing four- and five-sets respectively and let $t=\max(0,b-4)$. At least $t$ missing five-sets were prescribed, so all of their subsets are missing too. In general a missing nonempty set has a point such that all subsets containing that point are missing, by union closure. Hence $3c\ge4b+t$. For $0\le i\le3$ the numbers $d_i$ of missing $i$-sets satisfy

$$
 \binom{7-i}{4-i}d_i\ge\binom3{i-1}c,\qquad
 \binom{7-i}{5-i}d_i\ge\binom4{i-1}b+\binom4i t .
$$

A negative lower index gives zero. Also $d_i\ge\binom5i$ if $t>0$, $d_i\ge\binom4{i-1}$ if $b>0$ and $d_i\ge1$ if $c>0$ and $i>0$. For the 426 pairs of integers $0\le c\le35,0\le b\le21$ satisfying the incidence constraint on $c,b$, taking the ceiling of the largest lower bound in each rank gives

$$
 7d_0+5d_1+3d_2+d_3\ \ge\ c+3b .
$$

Thus the missing sets have nonpositive total charge. The entire power set has charge zero, proving the required bound.

Let $C_i(b)$ bound the number of $i$-rows on $b$ points. Start with $C_i(i)=1$. At each step take $\lfloor b C_i(b-1)/(b-i)\rfloor$ since each row survives $b-i$ single deletions. Use the smaller bound if any of the following improves it.

| Rank | Bound |
|---|---|
| $i=3$ | $\lfloor2b/3\rfloor$, at most two for $b=4,5$ |
| $i=4$ | $C_4(5)\le4,\ C_4(6)\le6$ |
| $i=5$ | $C_5(7)\le16$ |
| $i=6$ | $C_6(11)\le461$ since a free six exists |

## 3. Order of the finite deductions

On $n$ columns suppose that the transversal number is at least $d$, excluding a free set of size $n-d+1$. Use the table below in order. Write $f(a)$ for the largest guaranteed free size from the applicable thresholds. Start with

$$
 (a,f)=(0,0),(1,1),(2,2),(4,3),(5,4),(7,5),(11,6).
$$

For instance $f(6)=4$. Add the earlier odd orders in the table strictly smaller than $n$. Let $L_t=\min\{a:a-f(a)\ge t\}$. Here $f(n-1)=n-d$ in every case. The top $V$ is therefore a row. Otherwise a point absent from every internal row could be added to a free $n-d$ among the other columns.

Charge each original row $X$ by $q|X\cap V|-p$. The certificate gives a lower bound $B$ on the total of the nonempty internal rows. Section 5 gives nonnegative totals for nonempty exteriors. The empty row costs at most $p$.

| $n$ | $d$ | $p$ | $q$ | $B$ | Maximum $m$ used | Least margin |
|---:|---:|---:|---:|---:|---:|---:|
| 13 | 7 | 1153 | 200 | 306273 | 2084 | 219 |
| 15 | 8 | 65 | 11 | 36940 | 2084 | 505 |
| 17 | 9 | 0 | 1 | 18265 | 2084 | 568 |
| 19 | 10 | 0 | 1 | 29949 | 2084 | 10170 |
| 16 | 8 | 57 | 10 | 25920 | 1128 | 22 |
| 18 | 9 | 59 | 11 | 70085 | 1754 | 5 |

The last column minimizes

$$
 B-p+pm-qn\left\lfloor(m-1)/2\right\rfloor
$$

over all positive integers $m$ in range. Positivity contradicts the frequency bound in each column. The first four lines, Section 1 and the small thresholds give every odd order. An even positive order follows by ignoring one column, and order zero is immediate.

## 4. Internal certificates

Include the empty row for the internal calculation. Use the [deletion equations and singleton extension inequalities](README.md) with the updated $f,L$. Order 19 uses only the deletion equations and the initial triple cap. Order 17 also uses the singleton extension inequalities and probability inclusions. The four cases with $p>0$ use the following additional constraints.

**Inclusions at each deletion path.** At a path ending with $s$ points, let $M$ be the path probability, $R_i$ the expectation of the number of rows of size $i$ times the path indicator, and $P_{i,b}$ the analogous count of nested present pairs of sizes $i,b$. In the [probability coordinates](system.py) these counts are $\binom si Q(0,i)$ and $\binom sb\binom bi Q(i,b)$. For $3\le i<b\le s$,

$$
 P_{i,b}\le C_i(b)R_b,\qquad
 \binom{s-i}{b-i}R_i-P_{i,b}
 \le C_i(b-1)\left(\binom sb M-R_b\right).
$$

The first counts inside present $b$-sets. The second counts inside missing ones, where the union of the internal rows uses at most $b-1$ points.

**Witnesses at the root.** Fix a present $a$-row $A$, $3\le a<n$. An extension on the remaining $r=n-a$ points is a set $X$ for which $A\cup X$ occurs. These extensions form a union-closed family including the empty set, of transversal number at least $u=d-a+f(a)$. Indeed, one can hit the nonempty rows within $A$ using at most $a-f(a)$ points. Every other row gives a nonempty extension by union with $A$. We use only $0<u<r$.

Take a uniform $k$-set $K$ of the remaining points with $r-u<k\le r$. The extensions within $K$ have transversal number at least $j=u-r+k$. Let $L$ be the set of singleton extensions there, $\ell=|L|$. Every subset of $L$ is an extension. If $h=j-\ell>0$, discard $L$ and all extensions meeting it. The remaining family has transversal number at least $h$. Take $h$ points from a minimum transversal $T$ and fix their witness rows. Each has size at least two since we removed all singleton extensions.

Order the $h$ selected points uniformly at random. The union of the witnesses for the first $g$ points $U$ meets $T$ in $U$ and uses $e_g$ other points. Thus

$$
 1\le e_1\le\cdots\le e_h\le k-j .
$$

We may further adjoin any $B\subseteq L$ to obtain an extension of size $g+e_g+|B|$. Intersections with $T,L$ recover $U,B$. These extensions are all distinct and distinct from those coming from $L$ alone. The [Lean development](../formal/Frankl/WitnessChains.lean) proves the hitting estimate, recovery, size formula and monotonicity.

Now take $A$ uniformly and include its presence in all the following joint probabilities. Let $D_z$ record $z$ singleton extensions among the $r$ points, $L_\ell$ record $\ell$ within $K$ and $S_{\ell,g,e}$ record the latter event together with $e_g=e$. We suppress $a$ and, for the latter two, $k$. With $x_i=Q(a,a+i)$,

$$
 \sum_z D_z=x_0,\quad \sum_z zD_z=rx_1,\quad
 \binom rk L_\ell=\sum_z\binom z\ell\binom{r-z}{k-\ell}D_z .
$$

For every applicable $\ell,g$, $\sum_e S_{\ell,g,e}=L_\ell$, and $\sum_{e\le z}S_{\ell,g,e}$ is nonincreasing in $g$. Each $g$-subset of the selected witnesses is equally likely to come first. Counting extensions of size $2\le i\le k$ gives

$$
 \binom ki x_i\ \ge\
 \sum_\ell\binom\ell i L_\ell+
 \sum_{\ell<j}\sum_{g=1}^{j-\ell}\sum_{e=1}^{k-j}
 \binom{j-\ell}g\binom\ell{i-g-e}S_{\ell,g,e} .
$$

## 5. Exterior certificates and arithmetic

Each nonempty layer $H$ with a fixed nonempty exterior is union-closed and stable under adjoining internal rows. It contains the top. Delete one uniformly chosen point of the current support and all rows containing it. Stop if the layer disappears. Otherwise shrink the ground to the union of its remaining rows. Keep the internal rows contained in the new ground. Deleting one point loses at most one in the internal transversal number and shrinking costs nothing more. Every internal row avoiding the deleted point lies in the new support by union with any surviving layer row.

Use the state $(s,t)$ after $d-t$ deletions on reaching support size $s$, with internal transversal number at least $t$. Let $x_{s,t,i}$ be the expected fraction of $i$-sets in the layer times the state indicator. Under uniform relabelling this is the joint probability of the state and a specified $i$-set being present. Thus $x_{s,t,s}$ is the state probability. Write $p_{s,t,h,i}$ for the joint probability of a transition from $(s,t)$ to $(h,t-1)$ and the presence of a specified $i$-set there. Incoming probabilities sum to the corresponding $x$ and $x_{n,d,n}=1$. Suppressing the current $s,t$, we have $L_{t-1}\le h<s$ and

$$
 \sum_h p_{h,h}\le x_s,\qquad
 \sum_{h\ge i}\binom hi p_{h,i}=\binom{s-1}i x_i\quad(0\le i<s).
$$

The equality counts surviving $i$-sets. Full support $h=s-1$ is equivalent to presence of the entire complement of the deleted point. Choosing that point and then a uniform $i$-set avoiding it shows that $p_{s-1,i}$ is the joint probability of the two rows. Thus

$$
 x_i+x_{s-1}-x_s\le p_{s-1,i}\le x_i.
$$

Also $x_i\le x_s$ and $p_{h,i}\le p_{h,h}$. These bounds suffice for nonnegative total charge in each such layer.

The [verifier](balance.py) adds nonnegative integer multiples of constraints written with nonpositive left sides to the objective scaled by $10^{10}$. Since each nonconstant variable belongs to $[0,1]$, the constant plus the sum of negative coefficients gives a lower bound. The internal score is integral, so we take its ceiling at the end. The [recount](rebalance.py) works directly in expected counts with rational arithmetic. The two calculations agree on all ten results before rounding. They share the mathematical argument and [multipliers](weights/). The full enumerations and numerical combinations remain outside Lean.
