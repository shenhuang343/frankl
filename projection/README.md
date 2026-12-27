# Projecting generators between sections gives a sufficient density below 1/24

> A [later note](../envelope/README.md) uses two downsets in the later sections to obtain $127947/3200000<1/25$.

[中文证明](proof-zh.md) · [Audit of geometric inputs](../audit/density-zh.md) · [Previous note](../multiple/README.md) · [Fixed parameters](data.py) · [Projection in Lean](../formal/Frankl/Projection.lean)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review or a claim of priority.

## Theorem

Let $\mathcal F$ be a finite union-closed family of distinct sets, $I=\bigcup\mathcal F$ and $n=|I|\ge1$. Suppose

$$
 \frac{|\mathcal F\cup\{\varnothing\}|}{2^n} \ \ge\
 \rho=\frac{33313}{800000}=0.04164125 < \frac1{24}.
$$

Then an element belongs to strictly more than half of the members, with the sole exception of partition algebras. Such an algebra consists of all unions of blocks of a partition of $I$, including the empty union.

For the weighted statement, let the weights $V(X)$ be positive and nondecreasing under inclusion, with $V(I)=1$. If their sum is at least $\rho 2^n$, some element has weight strictly above half the total, except in a partition algebra with constant weights.

**Key step.** If many rows of a late section are generated only by themselves, some generator classes in earlier sections must be small. This lowers the contribution of the early sections to the sum of biases. When the late section has few such rows, its own contribution is smaller instead. We prove the relation between the classes and verify both sides of this tradeoff.

## 1. Sections at a common height

We follow the ordering of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2) as in [Section 1 of the previous note](../multiple/README.md). Complementation gives an intersection-closed family $\mathcal D$ with nonincreasing weights $W$ and $W(\varnothing)=1$. Write $\alpha$ for the total weight divided by $2^n$, and

$$
 t_i=2^{-n}\sum_{X\in\mathcal D}W(X)(2\mathbf1_{i\in X}-1).
$$

In the absence of a strict majority all $t_i\ge0$. By the [stopping and equality argument](../boundary/README.md) and [Sections 4 and 6 of the audit](../audit/density-zh.md), we need only rule out a complete ordering with distinct columns, $n\ge7$ and $\alpha\ge\rho$. The reductions by merging equal columns, deleting one or two coordinates and projecting at a stop preserve or increase density. Section 5 treats dimensions seven to nine.

With prefix $[s-1]$ fixed, consider each remaining $i$. Take rows containing this prefix and omitting $i$, remove the prefix and $i$, and take the shadow of the resulting family, meaning all subsets of its rows. Measure $\mu$ is uniform on the corresponding cube. If the least shadow density is below $1/3$, choose a minimizer as coordinate $s$ and call that density $\kappa_s$. Otherwise stop. Only the original family determines the order.

Fix a common height $0<u\le1$ and keep the rows with $W(X)\ge u$. The section $\mathcal A_s$ consists of the retained rows with first zero at $s$, restricted to coordinates after $s$. It is an intersection-closed relative ideal of the original section. In particular, on restoring the prefix, **intersecting a retained row with any original row containing $[s-1]$ gives another retained row of this section**. Write

$$
 H^s_\infty=\downarrow\mathcal A_s,\qquad
 \tau_s=\mu H^s_\infty\le\kappa_s<1/3.
$$

For $y$ in the shadow, let $X_s(y)$ be the intersection of all section rows containing $y$. Those $y$ with $X_s(y)=X$ form the generator class $G_s(X)$, of size $J_s(X)$. Put

$$
 H^s_j=\{y\in H^s_\infty:J_s(X_s(y))\le j\},\qquad
 z^s_j=\mu H^s_j,\qquad b_s=z^s_1 .
$$

These are downsets. Indeed for rows $X\subseteq Z$ adjoining $Z\setminus X$ injects the generators of $X$ into those of $Z$. All densities are zero in an empty section. Thus $b_s$ counts rows generated only by themselves, divided by $2^{n-s}$.

## 2. Two projection inequalities

Fix $s<r$ and put $V_0=\{s+1,\ldots,r-1\}$ and $d=|V_0|=r-s-1$. For every positive integer $k$,

$$
 \boxed{ z^s_{2^d k}\ \ge\ \tfrac12 \tau_s z^r_k . } \tag{1}
$$

For $k=1$ we also have

$$
 \boxed{ b_s\ \ge\ \tfrac12\tau_s^{d+1}b_r . } \tag{2}
$$

**Proof of (1).** Suppose $y\in H^s_\infty$ omits $r$, and $y'=y\cap\{r+1,\ldots,n\}\in H^r_k$. Write $X=X_s(y)$ and $Z=X_r(y')$. Intersecting the two original rows gives $X\cap(V_0\cup Z)\in\mathcal A_s$. It covers $y$, so the least such row satisfies

$$
 X\subseteq V_0\cup Z .
$$

In particular $r\notin X$. For every generator $w$ of $X$ put $w'=w\setminus V_0$. If a row $T$ of section $r$ contains $w'$, intersecting as above gives $X\subseteq V_0\cup T$, since the intersection contains $w$. Hence $y'\subseteq T$, so $Z\subseteq T$. As $w'\subseteq Z$, this proves that $w'$ generates $Z$. Thus

$$
 w\longmapsto(w\cap V_0,w')
$$

is an injection into $2^{V_0}\times G_r(Z)$, giving $J_s(X)\le 2^d k$. The event $r\notin y,\ y'\in H^r_k$ is a downset of measure $z^r_k/2$ on the earlier cube. Harris–Kleitman applied to it and $H^s_\infty$ proves (1).

**Proof of (2).** For each $i\in V_0$ define the downset on the earlier cube

$$
 L_i=\{y:\exists R\in\mathcal D,\ [s-1]\subseteq R,\ i\notin R,\
                        y\setminus\{i\}\subseteq R\}.
$$

It ignores bit $i$. By minimality in the ordering, the original candidate shadow for $i$ has measure at least $\kappa_s$. Restricting the query to the zero face in direction $s$ can only increase that measure. Thus $\mu L_i\ge\kappa_s\ge\tau_s$. If $y\in L_i$ and $w\subseteq y$ generates $X$ and omits $i$, then $i\notin X$. Indeed the intersection with a witnessing row $R$ remains in the earlier section and covers $w$.

In (1), take $k=1$ and impose all the events $y\in L_i$ for $i\in V_0$. By the projection, $X$ and all its generators agree with $y$ outside $V_0$. Within $V_0$, apply the preceding observation first to $w=y$. It gives $X=y$. Now every generator $w$ is a subset of $y$. Applying the observation again shows that no such $w$ can omit any intervening coordinate of $X$. Thus the entire class consists only of $X$. Repeated application of Harris–Kleitman to the downsets proves (2).

In [Projection.lean](../formal/Frankl/Projection.lean), `Cuts` expresses closure under these intersections and `Protects` is the generator property of $L_i$ proved above. The theorems `projected_mass` and `projected_singletons` give the counting versions of (1) and (2) under those hypotheses.

## 3. Using the restrictions in the score

Retain the functional from the preceding note,

$$
 T^*=\alpha+\tfrac{11}{16}(t_2+t_3)+\sum_{i=4}^n t_i\ge\alpha .
$$

At fixed height let $D=n-s$ and write

$$
 S(a)=2^{-D}\sum_{X\in\mathcal A_s}(a+2|X|-D),\qquad
 M_i=2^{-D}|\{X\in\mathcal A_s:i\in X\}|.
$$

The local scores are $Q_1=S(13/8)-\tfrac58(M_2+M_3)$, $Q_2=S(5/8)-\tfrac58 M_3$, $Q_3=S(1)$ and $Q_s=S(s-21/8)$ thereafter. The multiplier is $2^{-s}$ in $T^*$. The last two sections are empty. The top row contributes at most $(n-5/8)/2^n$.

Use the estimates in [Sections 2 and 3 of the previous note](../multiple/README.md). We spell out how the heights enter those estimates. With $\tau_s\in[l,h]$ we have $0\le z^s_j\le h$ for the boundary and tail bounds, and $\kappa_s\ge l$ for the omission rates. A rate floor after skipping the first $v$ directions is valid if one of $\kappa_{s+1},\ldots,\kappa_{s+v+1}$ is at least the specified floor. Here $\kappa_r\ge \tau_r\ge b_r$, so either of the latter quantities can supply a lower bound. **No upper bound $\kappa_s\le h$ is needed.** A nonempty ideal still has the empty tail. Witnesses from the original family still cut its rows, as required by the rate argument.

We reuse the [local parameters](../multiple/data.py) and all 8,490 leaves of the preceding note. The [21 further estimates](data.py) add bounds on the cumulative coordinates. When $b_r\ge t$, impose both consequences of (1) and (2) on $[l,h]$,

$$
 z^s_{2^d}\ge\lfloor lt/2\rfloor_*,\qquad
 z^s_1\ge\lfloor l^{d+1}t/2\rfloor_*,
 \qquad\lfloor x\rfloor_* = 2^{-17}\lfloor 2^{17}x\rfloor .
$$

Rounding down weakens a lower bound. For an upper bound $b_s\le t$ on the current section, simply impose $z_1^s\le t$. Add the new endpoints to the grid while preserving the graph of every piecewise linear function. On a box between successive grid knots the objective is affine. At a vertex any block of equal coordinates away from the knots could move slightly in both directions, a contradiction. Thus the grid still suffices for the dynamic program.

### Bounds using a lower bound on a later $b_r$

Each pair $(v,c)$ in the last column requires $\max_{s<j\le s+v+1}\kappa_j\ge c$. For example, U64 uses the additional floor $.27$ on either the fifth or the sixth shadow, as $b_6\ge7/32$ alone would be insufficient. All terminating decimals are exact.

| Table | $s$ | Condition | Bound on $Q_s$ | Rate floors |
|---|---:|---|---:|---|
| U5 | 3 | $b_5\ge5/32$ | .00150 | $(1,5/32)$ |
| Q61 | 2 | $b_6\ge3/32$ | .00831 | $(3,3/32),(4,.27)$ |
| Q64 | 2 | $b_6\ge7/32$ | .00656 | $(3,7/32)$ |
| U62 | 3 | $b_6\ge1/8$ | .01271 | $(2,1/8)$ |
| U63 | 3 | $b_6\ge3/16$ | .00950 | $(2,3/16),(3,.27)$ |
| U64 | 3 | $b_6\ge7/32$ | .00752 | $(2,.27)$ |
| B62 | 4 | $b_6\ge1/8$ | .01731 | $(1,1/8)$ |
| B64 | 4 | $b_6\ge7/32$ | .01028 | $(1,7/32)$ |

### Bounds using an upper bound on this section's $b_s$

When $b_5\le5/32$, the four intervals of $\tau_5$ with endpoints $0,.27,.30,.32,1/3$ use F0 to F3. They bound $Q_5$ by $.09025,.10260,.11680,.12770$, respectively. For $Q_6$ use the following table, taking the first available entry to the right in a blank cell.

| $\tau_6$ | $b_6\le3/32$ | $b_6\le1/8$ | $b_6\le3/16$ | $b_6\le7/32$ |
|---|---:|---:|---:|---:|
| $[0,.27]$ | G01 .24985 | G02 .26670 | G03 .27852 | G04 .29998 |
| $[.27,.30]$ | — | G12 .30335 | G13 .31510 | G14 .33660 |
| $[.30,1/3]$ | — | — | G23 .36860 | G24 .39010 |

## 4. Summation

Split $[0,1/3]$ at these internal points. Include both endpoints of every interval.

| Variable | Internal points |
|---|---|
| $\tau_1$ | $.30$ |
| $\tau_5$ | $.27,.30,.32$ |
| $\tau_6$ | $.27,.30$ |
| $\tau_7$ | $.27$ |
| $b_5$ | $5/32$ |
| $b_6$ | $3/32,1/8,3/16,7/32$ |

There are $2\cdot4\cdot3\cdot2\cdot2\cdot5=480$ boxes. For each section select the smallest available bound throughout the box. For sections six and seven also allow $Q_s\le(s-37/8)\tau_s$ by the [large-parameter lemma](../density/README.md). From section eight onwards use $\tau_s\le1/3$. The infinite tail is

$$
 \sum_{s\ge8}\frac{s-37/8}{3\cdot2^s}=\frac{35}{3072}.
$$

After multiplying the first seven terms by $2^{-s}$ and adding this tail, the maxima grouped by $b_5,b_6$ are as follows.

| $b_5$ | $[0,3/32]$ | $[3/32,1/8]$ | $[1/8,3/16]$ | $[3/16,7/32]$ | $[7/32,1/3]$ |
|---|---:|---:|---:|---:|---:|
| $\le5/32$ | $266343/6400000$ | $33313/800000$ | $26607/640000$ | $49883/1200000$ | $199873/4800000$ |
| $\ge5/32$ | $130483/3200000$ | $130483/3200000$ | $26021/640000$ | $6559/160000$ | $399557/9600000$ |

The maximum occurs for $\tau_1\le.30$, $\tau_5,\tau_6\le.27$, $\tau_7\ge.27$, $b_5\le5/32$ and $3/32\le b_6\le1/8$. Using M, Q61, U7, R7, F0, G02 and the large-parameter lemma gives

$$
 \frac{.02415}2+\frac{.00831}4+\frac{.01351}8+\frac{.01975}{16}
 +\frac{.09025}{32}+\frac{.26670}{64}+\frac{19}{24\cdot128}
 +\frac{35}{3072}=\frac{33313}{800000}.
$$

For $n\ge11$, add the top row, subtract the unused tail starting at $s=n-1$ and round shadow sizes down from section eight, as in [Section 4 of the previous note](../multiple/README.md). This gives a uniform bound at every height. Integrating in $u$ yields

$$
 2^n T^*\le 2^n\rho+
 \frac{133-8n-\sum_{s=8}^{n-2}(8s-37)(2^{n-s}\bmod3)}{24}<2^n\rho .
$$

Check the sign directly for $11\le n\le16$. For $n\ge17$ even $133-8n$ is negative. The choice of box may change with the height. Integration uses the same functional $T^*$ without assuming that the biases at each height are nonnegative.

## 5. Small dimensions and sixteen points

For $n=7,8,9$, the [small-dimension supplement](../small/README.md) bounds $2^n(\alpha+\sum_{i=2}^n t_i)$ by $1,6,19$, respectively. Each is below $2^n\rho$.

For $n=10$, round each $2^{10-s}Q_s$ down to a multiple of $1/8$ before integration, as in [Section 5 of the previous note](../multiple/README.md). The unnormalized third and fourth scores are at most zero and $1/8$ from the seven-bit and six-bit lists. For $s\ge6$ also use $(s-37/8)\lfloor 2^{10-s}h_s\rfloor$, where $h_s$ bounds $\tau_s$ in the box. Including the top row gives a maximum of $41<1024\rho$. This contradicts $\alpha\ge\rho$ and completes the weighted induction. In the unweighted case, adding a missing empty set would push all frequencies strictly below one half in a family without strict majority, ruling out the exception.

At $n=16$, round similarly, taking an even integer for section three since its tail has thirteen bits. This gives $2^{16}T^*\le21643/8$. Suppose every element is strictly below half, and let $N=|\mathcal F\cup\{\varnothing\}|$. The positive biases force a complete ordering even without merging duplicate columns. Each $2^{16}t_i$ is at least one for $N$ odd and two for $N$ even. The sum of coefficients is $115/8$. Deducting the biases and rounding for parity gives **at most 2,691 for odd $N$ and 2,676 for even $N$**. Smaller counterexamples remain possible.

## 6. Reproduction

From the repository root use Python 3.10 or newer, standard library only. The first two commands also replay the earlier tables. The [supplement](../small/README.md) gives the additional checks for seven to nine points.

```sh
python3 -IBS projection/verify.py
python3 -IBS projection/exact.py
python3 -IBS projection/challenge.py
g++ -std=c++20 -O3 projection/exhaustive.cpp -o /tmp/verify-projection
/tmp/verify-projection
```

The [forward verifier](verify.py) interpolates on the old grid, rounds upwards and selects profiles by explicit cases. The [reverse verifier](exact.py) evaluates the functions directly at the new knots, works backwards with exact rationals, derives the splits from the claims and optimizes over applicable bounds. Each reuses its corresponding earlier local checker. They share the certificates and parameters. The [forward](verify.txt) and [reverse](exact.txt) runs cover 1,444 new leaves, 9,934 leaves in total, 262,605 small lists and 480 boxes. The [negative controls](challenge.txt) also compare the two meshes.

The [enumerator](exhaustive.cpp) checks every pair of nonempty sections of every nonempty intersection-closed family through dimension five in fixed coordinate order. Enumerating all labelled families covers all permutations. In dimension five the [counts](exhaustive.txt) include 2,771,103 families, 46,633,656 generator projections and 9,043,686 additional product tests. This is a finite check. Section 2 proves the inequalities in arbitrary dimension. See the [formalization scope](../formal/README.md) for the Lean results. The full density theorem still uses written arguments and program certificates outside Lean.
