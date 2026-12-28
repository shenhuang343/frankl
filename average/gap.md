# A one-fifth gap above Reimer's bound in any counterexample

**AI research draft without independent human peer review.** [中文](gap-zh.md) · [Lean proof](../formal/Frankl/NearAverage.lean) · [Verification](verification.md#one-fifth-gap)

A [later proof](cone.md) increases the gap to more than one. The argument below also gives an estimate under internal sparsity alone.

Let $P$ be a finite union-closed family of distinct finite sets with at least one nonempty member. Put $m=|P|$ and $w(P)=\sum_{X\in P}|X|$. All logarithms are binary.

**Theorem 1.** If
$$
 \frac{w(P)}m < \frac12\log m+\frac15 ,
$$
some point occurs in at least half the members of $P$.

The inequality in the hypothesis is strict. There is no restriction on the number of points or sets. In particular, the result applies even if the empty set is missing. It leaves Frankl's conjecture open for larger averages.

Reimer's theorem supplies the lower bound $\tfrac12\log m$ for all these families. Our proof uses a stability estimate for the downset obtained from his rising map. When this downset is close to a cube, many of the original sets must be inside the same set of coordinates or many rising intervals must be short. The following formulation separates the two parts of the proof.

**Theorem 2.** Suppose $m\ge5$ and $P$ is union-closed. If
$$
 3|P\cap 2^S|\le 2^{|S|} \qquad\text{for every } S \text{ with } |S|\ge2, \tag{1}
$$
then $w(P)/m\ge\tfrac12\log m+\tfrac15$. Here $P\cap2^S$ counts whole members contained in $S$. Traces from rows extending outside $S$ do not enter (1).

## 1. Internal density in a strict counterexample

Suppose every degree is strictly below $m/2$. If $m\le4$ then every degree is at most one. Each nonempty member agrees with its union with any other member, so all nonempty members coincide. Then $m\le2$ and any point of that member occurs at least half the time. Thus $m\ge5$.

For nonempty $S$ put $K=P\cap2^S$ and
$$
 U_i=\{Y\subseteq S:\exists X\in K,\ i\in X\subseteq Y\}.
$$
There is an $i\in S$ with $6|U_i|<2^{|S|}$. Indeed if all inequalities failed, the [local rank inequality](../rows/boolean.md#1-keeping-the-exits) would give
$$
 \sum_{A\in R}(2|A|-|S|)\ge0
$$
for every family $R$ of traces in $S$ at a fixed exterior part. Each such $R$ is union-closed and stable under unions with $K$. We may adjoin $\varnothing$ to $K$ without changing any $U_i$ or this stability. Summing over the exterior parts gives $\sum_{i\in S}(2\deg_P(i)-m)\ge0$, impossible. The [formal version](../formal/Frankl/StopRanks.lean) of the local rank inequality does not require $\varnothing\in K$.

Erase this $i$ from $S$. At most $|U_i|$ whole members of $K$ are lost. For $|S|=1,2$ the loss is zero. Starting with at most one member inside the empty ground gives (1) for two points. For $s=|S|\ge3$ use induction and $2^{s-1}/3+2^s/6=2^s/3$. This proves the reduction to Theorem 2. See [InsideDensity](../formal/Frankl/InsideDensity.lean).

## 2. A cube with an asymmetric error bound

Let $H$ be any nonempty downset in $2^V$. Write $m=|H|$ here. Define
$$
 E(H)=m\log m-2w(H),\qquad
 D(H,S)=2|H\setminus2^S|+|2^S\setminus H|.
$$
We use $0\log0=0$. Some $S\subseteq V$ satisfies
$$
 E(H)\ \ge\ \tfrac7{15}D(H,S). \tag{2}
$$

To see why the weights differ, split at a coordinate into a lower face $A$ and an upper face $B\subseteq A$ with that coordinate erased. Set $a=|A|$, $b=|B|$. For each downset write $D_*$ for the minimum cost over its subcubes of the displayed form. The lower-face cube alone costs $D_*(A)+2b$. Alternatively, duplicate either face's best cube on both faces. The costs are at most $2D_*(A)+(a-b)$ and $2D_*(B)+2(a-b)$, respectively. On passing from $A$ to $B$ each lost row increases the cost by at most one. On passing from $B$ to $A$ each new row increases it by at most two. Averaging the last two bounds gives
$$
 D_*(H)\le D_*(A)+D_*(B)+\min\{2b,\,3(a-b)/2\}. \tag{3}
$$
Here we take $b>0$. A coordinate with $b=0$ can just be discarded.

The increase $E(H)-E(A)-E(B)$ is $m(h_2(p)-2p)$ with $p=b/m$, where $h_2$ is binary entropy. At $p=3/10$ the bound $h_2(p)\ge22/25$ follows from
$$
 2^{44}3^{15}7^{35}<10^{50}.
$$
Concavity on $[0,3/10]$ and $[3/10,1/2]$, using the values 0 and 1 at the two outer endpoints, gives
$$
 h_2(p)-2p\ \ge\ \tfrac7{30}\min\{4p,\,3(1-2p)\}.
$$
Thus the increase pays for the last term of (3) at rate $7/15$. The singleton downset $\{\varnothing\}$ on the empty ground costs zero. Induction proves (2). See [AsymmetricGap](../formal/Frankl/AsymmetricGap.lean) and [CubeApprox](../formal/Frankl/CubeApprox.lean).

## 3. Counting short intervals

Return to $P\subseteq2^V$ and fix a [rising map](README.md#2-rising-intervals) $f$ on $P$. The intervals $[X,f(X)]$ are disjoint, and $H=\{V\setminus f(X):X\in P\}$ is a downset of size $m$. Fix $S$ as in (2). Write
$$
 r=|S|,\quad t=|V|-r,\quad N=2^r,\quad B=|H\setminus2^S|,\quad L=|2^S\setminus H|.
$$
Then $N+B=m+L$. Write $\ell_X=|f(X)\setminus X|$ and let $u$ be the number of rows with $\ell_X<t$. We claim
$$
 m\le B+|P\cap 2^S|+L+u. \tag{4}
$$

Exactly $B$ rows have $Y_X=V\setminus f(X)$ outside $2^S$. For each remaining row, $V\setminus S\subseteq f(X)$ and $Y_X\subseteq S\setminus X$. If $Y_X\ne S\setminus X$, map the row to $S\setminus X$. This is a missing member of $H$. Indeed $X\cup(V\setminus S)$ is in $[X,f(X)]$ and differs from $f(X)$, so it cannot be the top of any interval. Its complement is $S\setminus X$. Disjointness also gives injectivity. This accounts for at most $L$ rows. In the equality case $f(X)=X\cup(V\setminus S)$. Either $X\subseteq S$ or $\ell_X<t$. This proves (4).

If $r\ge2$, substitution of (1) gives $u/2\ge N/3-L$. This is the only use of (1) in the interval argument. See [IntervalLoss](../formal/Frankl/IntervalLoss.lean).

## 4. Two integer bounds

Set
$$
 G=\sum_{X\in P}(t-\ell_X)=w(P)+w(H)-rm .
$$
The disjoint intervals give $\sum_X2^{\ell_X-t}\le N$. Jensen's inequality therefore gives $G+m\log(N/m)\ge0$. We need two further bounds. For every integer $j$,
$$
 2^j\ge 1+j/2,\qquad
 2^j\ge 1+j+\tfrac12\mathbf1_{\{j<0\}}.
$$
At $j=-1$ both hold with equality. For $j\le-2$ the right sides are nonpositive. For $j\ge0$ use $2^j\ge1+j$. Apply these inequalities at $j=\ell_X-t$ and sum to get
$$
 G\ge2(m-N),\qquad G\ge m-N+u/2. \tag{5}
$$
The [integer proof](../formal/Frankl/IntervalBudget.lean) clears the powers of two before summing.

## 5. Finishing with four chords

Put $s=N/m$, $b=B/m$, $c=L/m$. Thus $b=1-s+c$. By (2),
$$
 \frac{w(P)}m-\frac12\log m
 =\frac{E(H)}{2m}+\frac Gm+\log s
 \ \ge\ \frac7{30}(2b+c)+\frac Gm+\log s . \tag{6}
$$
If $s\le1/2$ then $b\ge1/2$. If $s\ge2$ then $c\ge1$. In either case Jensen already gives at least $7/30$.

For $1/2\le s\le 2$ we have $N\ge m/2>2$, so $r\ge2$. By (4) and (5) we may use
$$
 \frac Gm\ \ge\ \max\{2(1-s),\,1-s,\,1-2s/3-c\}. \tag{7}
$$
For fixed $s$ minimize (6) with (7) substituted, subject to $c\ge\max(0,s-1)$. The slope in $c$ is $-3/10$ while the last term in the maximum dominates, then $7/10$. Thus the minimizing $c$ on the four successive intervals below is respectively $0,\,4s/3-1,\,s/3,\,s-1$.

Use the following lower values for $\log s$ and interpolate linearly. They are valid by concavity and $2^{19}<3^{12}$. All remaining terms at the indicated minimum are affine on each interval, so it suffices to check the endpoints.

| $s$ | $b$ | $c$ | Right side of (7) | Logarithm lower bound | Lower bound in (6) |
|---:|---:|---:|---:|---:|---:|
| $1/2$ | $1/2$ | $0$ | $1$ | $-1$ | $7/30$ |
| $3/4$ | $1/4$ | $0$ | $1/2$ | $-5/12$ | $1/5$ |
| $1$ | $1/3$ | $1/3$ | $0$ | $0$ | $7/30$ |
| $3/2$ | $0$ | $1/2$ | $-1/2$ | $7/12$ | $1/5$ |
| $2$ | $0$ | $1$ | $-1$ | $1$ | $7/30$ |

This proves Theorem 2 and hence Theorem 1. See [GapLines](../formal/Frankl/GapLines.lean) and [NearAverage](../formal/Frankl/NearAverage.lean).

## 6. Background and proof status

* D. Reimer, *An Average Set Size Theorem*, Combinatorics, Probability and Computing **12** (2003), 89–93. We use his rising construction. A [proof of its properties](README.md#2-rising-intervals) is included here.
* D. Ellis, [*Almost isoperimetric subsets of the discrete cube*](https://arxiv.org/abs/1310.8179), especially Theorems 7–9, studies symmetric difference from a subcube when the edge boundary is nearly minimal. For a downset the excess over the logarithmic edge bound is exactly $E(H)$. We proved the asymmetric estimate (2) directly for all values of this excess.
* K. Lu and A. Raz, [*Note on the union-closed sets conjecture and Reimer's average set size theorem*](https://arxiv.org/abs/2405.10639), Definition 2 and discussion of counterexamples to abundance under Reimer's conditions. Section 1 here uses union closure separately.
* The [local inequality](../rows/boolean.md) in Section 1 uses the generator and entry argument of [Long v2](https://hexagonmath.org/pdf/2612.08301v2) with the exit terms retained. That step has a [Lean proof](../formal/Frankl/StopRanks.lean) in the repository.

Both theorems above have Lean proofs from the finite-family hypotheses. They do not assume the earlier size bounds, entropy estimates or numerical certificates. The [additional enumerations](verification.md#one-fifth-gap) are tests of the formulas and the finite interpretation.
