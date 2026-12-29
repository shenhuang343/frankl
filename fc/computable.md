# Computing the average degree threshold at every uniformity

[Preprint · Hexagon 2612.10849v1](https://hexagonmath.org/2612.10849v1). The [sharper grid estimate](relative.md) and [second bounding program](bracket.md) are outside the scope of v1.

**AI research draft without independent human peer review.** [中文](computable-zh.md) · [Lean error bound](../formal/Frankl/MeanInterval.lean) · [Generate an LP](weight_program.py) · [Verification scope](verification.md#computing-the-threshold)

## 1. A uniform algorithm

A linear system of $k$-sets is a finite nonempty collection of distinct edges, any two meeting in at most one point. Write $n$ for the size of their union and $m$ for their number. The system is Frankl-complete (FC) if every finite union-closed family containing all its edges has a point of the original union occurring in at least half its members. Such a family may use additional points. A non-FC system gives no counterexample to the union-closed sets conjecture.

Let $\tau_k$ be the supremum of $km/n$ for non-FC linear systems. We prove that **$\tau_k$ is computable uniformly in $k\ge3$**. Given $k$ and any positive rational error tolerance, one can construct a finite rational linear program bounding the threshold on both sides to within that tolerance. The size bound makes the result mainly theoretical. [Explicit intervals](quad.md) are much smaller computations for $k=4,5,6,8$. [A separate formula](central.md) is exact for a divisibility class starting at $k=7$.

Put $r=k-1$, $D_j=2^j-1$, $D=D_r$, $U=D/r$ and $Q=\operatorname{lcm}(D_1,\ldots,D_r)$. For integers $a\ge2$, $t\ge1$ with $2^t\ge a$ define
$$
 s=at,\qquad H=D^{ka},\qquad C=(3Q)^s D^{s+1},\qquad B=C(s+1)H.
$$

**Theorem 1.** The optimum $L_k(B)$ of the program in Section 2 satisfies
$$
 \boxed{\quad L_k(B)\le \tau_k\le L_k(B)+\frac{U+2k}{a}.\quad} \tag{1}
$$
Thus $a$ can be chosen directly from the tolerance, and we may take $t=\lceil\log_2 a\rceil$. At fixed $k$, the size of the program is $\exp(O_k(a\log a))$. Neither the number of points in a putative extremizer nor any bound on its degree is needed as input.

The starting facts are the local criterion of [C. D. Long, Theorem 1](https://hexagonmath.org/pdf/2612.01186v1) and his bound $U$ in Theorem 2. The strict form we need is the following. A linear system fails FC if and only if there are $b_i>0$ and choices $\emptyset\ne W_{Xi}\subseteq X\setminus\{i\}$ for all incidences with
$$
 \sum_{X\ni i}\frac{\sum_{j\in W_{Xi}} b_j}{D_{|W_{Xi}|}}<b_i
 \quad\text{for all }i. \tag{2}
$$
Existence follows by taking minimizing sets in the [strict potential lemma](threshold.md#2-a-quadratic-test). Conversely, FC supplies a nonnegative nonzero $f$ for which each $f_i$ is at most the same sum with $f$ in place of $b$. At a maximum of $f_i/b_i$ this contradicts (2). The last direction does not require linearity. [Forward proof](../formal/Frankl/PetalDeficit.lean) · [Reverse proof](../formal/Frankl/StrictFailure.lean) · [The bound $U$ from the quadratic criterion](../formal/Frankl/MeanInterval.lean)

## 2. The finite program

Consider a table with $n$ points and $m$ rows of $k$ positions each. A row has between 2 and $k$ **active** positions. Each active position has an owner among the points. Positions are distinct even if their owners coincide. Each point $i$ has a positive integer weight $w_i\le B$. At each active position choose a nonempty set of other active positions on the same row. Charge its owner the sum of their weights divided by $D_j$, where $j$ is the number chosen. Count repeated owners with multiplicity. Require the total charged at each point to be strictly less than its weight. Empty tables and unused points are allowed, with $n>0$.

The value $L_k(B)$ equals the supremum of $km/n$ over these tables. It can be found using the following LP.

* **Rows.** Enumerate the nondecreasing lists of 2 to $k$ active weights in $[1,B]$. For each position of weight $w$ use the least charge multiplied by $Q$, denoted by $c$. For fixed $j$ this takes the $j$ smallest other weights and multiplies their sum by $Q/D_j$. Discard the row if any $c\ge Qw$. Let $m_e\ge0$ be the mass assigned to each remaining row type $e$.
* **Points.** For each $w=1,\ldots,B$ create states $0,\ldots,Qw-1$. Send a mass $p_w\ge0$ into state 0, with $\sum p_w=1$. Flow may stop at any state. For each charge $c$ appearing with $w$, allow a nonnegative arc from $u$ to $u+c$ when $u+c<Qw$. Conserve flow, counting the stopped mass as outflow.
* **Matching.** For each $(w,c)$ the sum of all flows on these arcs equals $\sum_e m_e N_e(w,c)$, using the number $N_e(w,c)$ of positions of this type on row $e$.
* **Objective.** Maximize $k\sum_e m_e$.

Passing from a table to the LP only decreases charges if it changes them at all. List the new charges at each point in any order and follow the corresponding path. Divide all counts by $n$.

Conversely the networks are acyclic. The total arc flow is bounded by $QB$, so the row mass is bounded too. Sending a unit of flow directly to a stop is feasible. The finite rational program has a rational optimum, for example by taking an optimal vertex. Scale a rational optimum to integers and decompose the flows into unit paths. Take a point for each path and a row for each row copy. Match occurrences by arbitrary bijections within the classes $(w,c)$. This gives a table with the optimum ratio. The network uses $O(Q^2B^3)$ arcs, and the number of row types is $O_k(B^k)$.

Equivalently, to certify $L_k(B)\le k/b$ with $b>0$, it suffices to price each tag $(w,c)$ so that any path earns at most one and any feasible row earns at least $b$. Sum the prices in the two ways. This test gives short certificates in Section 7.

## 3. From a table to linear systems

We first prove $L_k(B)\le\tau_k$. Take $N$ disjoint copies of a table with at least one row. Assign one common new point to **all** inactive positions. At each such position choose just one active position of that row. Give the new point more weight than the sum of its charges. The active positions retain all their original choices, so (2) holds on the resulting table when read with multiplicities.

Let $I$ index the individual positions in the expanded table. Take the group $G=(\mathbb Z/3\mathbb Z)^I$ with coordinate vectors $e_j$. Replace each point $v$ and row $X$ by copies indexed by $G$. Position $j$ in row $(X,g)$ uses the point $(v_j,g+e_j)$ where $v_j$ was its owner. Thus each copy of a point receives one incidence from each original position it owned. The strict inequalities are unchanged.

Every row now has distinct points. A shared ordered pair of distinct points forces $e_i-e_j=e_{i'}-e_{j'}$, hence $i=i'$, $j=j'$ and then equality of the rows and group labels. This proves linearity and distinctness. The support size is at most $|G|(Nn+1)$, with $|G|Nm$ edges. By (2) the result is non-FC, giving
$$
 \tau_k\ge \frac{kNm}{Nn+1}.
$$
Let $N$ grow. In particular, discarding positions in an upper bound calculation will cost us nothing in the limiting lower bound. [Padding](../formal/Frankl/PaymentTable.lean) · [Cover](../formal/Frankl/TableLift.lean) · [Charges](../formal/Frankl/TableBudget.lean) · [Limit](../formal/Frankl/TableMean.lean)

## 4. Bounding the spread of the potential

Take any non-FC linear system with the potential in (2). Normalize $\min b_i=1$. Write $D^{h_i}\le b_i<D^{h_i+1}$ with $h_i$ a nonnegative integer. If $j\in W_{Xi}$ then $b_j<Db_i$, so $h_j\le h_i+1$.

Set $\ell=ka$. Pick a shift $u\in\{0,\ldots,\ell-1\}$ and assign $i$ to band $\lfloor(h_i+u)/\ell\rfloor$. Delete every row containing a point with $h_i+u\equiv\ell-1\bmod\ell$. Each point is at a band top for one shift. Summing over shifts counts at most $km$ deleted rows with multiplicity. Thus some shift deletes at most $m/a$ rows.

In each surviving row retain as active all points in its lowest occupied band. Every choice made by an active point stays within these positions. Indeed it cannot cross the upper boundary by the one-step inequality and the deletion, and the row has no lower band. Hence at least two positions are active. Multiply the potentials within band $v$ by $D^{u-\ell v}$. This preserves every active comparison, removes any costs from inactive positions, and puts all potentials in $[1,H]$. Denote this vector by $y$. [Shifts](../formal/Frankl/HeightBands.lean) · [Active positions](../formal/Frankl/CutSlabs.lean)

## 5. Making the strict inequalities quantitative

Let $A$ be the nonnegative matrix obtained by adding up the remaining charges. A position owned by $i$ that chooses $j$ positions adds $1/D_j$ to column $v$ of row $i$ for each chosen owner $v$. Thus $Ay<y$, each positive entry is at least $1/D$, and $QA$ is integral. Write $T_i$ for the points reachable from $i$ in at most $s$ steps along positive entries, including $i$.

**Large reachable sets.** There is a set $Z$ of at most $2n/a$ points meeting all $T_i$ with $|T_i|>s$. Select each point with probability $1/a$, independently, then add $i$ for each such set missed. The expected size is at most
$$
 n/a+n(1-1/a)^s\le2n/a,
$$
because $(1-1/a)^a\le1/2$ by $(1+1/a)^a\ge2$, and $2^t\ge a$. One can fix the selections one at a time by taking the choice with no greater conditional expectation. For every point of $Z$ contributing a nonzero row of $A$, delete one incident table row charging it. This removes at most $2n/a$ further rows. Call the remaining matrix $N$. For $j\in Z$ we now have $y_j-(Ny)_j\ge1/D$, including the case of an initially zero row. [Selection](../formal/Frankl/FewMarks.lean) · [Deletion](../formal/Frankl/DropRows.lean)

**Small reachable sets.** If $|T_i|=d\le s$, the set is closed under all outgoing steps. Otherwise a shortest path to the exterior gives at least $s+1$ different points inside. Restrict to this $d$-point set and let $Y=\operatorname{diag}(y)$, $M=Y^{-1}(I-A)Y$. Then $M$ has positive row sums, nonpositive off-diagonal entries and diagonal at most one. It is strictly diagonally dominant and invertible. Since $Q(I-A)$ is integral and the determinants agree before and after conjugation, $|\det M|\ge Q^{-d}$.

Some row sum is at least $(3Q)^{-d}$. Indeed if all were smaller, replace one column by the vector of row sums multiplied by $(3Q)^d$. By multilinearity the absolute determinant becomes at least $3^d$. Each original row had sum of squares at most two, since the diagonal is at most one and the sum of absolute off-diagonal entries is smaller. After replacement each row has squared norm at most three, hence norm at most two. Hadamard's bound would give at most $2^d$, a contradiction. Thus some $j\in T_i$ satisfies
$$
 y_j-(Ny)_j\ge y_j-(Ay)_j\ge(3Q)^{-d}y_j\ge(3Q)^{-s}.
$$
[Determinant argument](../formal/Frankl/IntegralSlack.lean) · [Closed sets](../formal/Frankl/ReachRows.lean)

**Propagating the margin.** In both cases we have a $j\in T_i$ with $y_j-(Ny)_j\ge (3Q)^{-s}/D$. Set $g_l=y-N^l y$. These vectors are nonnegative and nondecreasing with $l$. Moreover
$$
 g_{l+1}\ge A g_l
$$
since $y\ge Ay$ and $N^{l+1}y\le A N^l y$. The use of $A$ here allows a path to pass through a deleted incidence. Follow the path to $j$ to obtain $(g_{s+1})_i\ge 1/C$.

Now let $x=C\sum_{l=0}^s N^l y$. We have $1\le x_i\le B$ and $x-Nx=Cg_{s+1}\ge\mathbf1$. Put $w_i=\lfloor x_i\rfloor$. Then
$$
 Nw\le Nx\le x-\mathbf1<w.
$$
These are strictly feasible positive **integer** weights. [Propagation and rounding](../formal/Frankl/RoundPaths.lean) · [Complete deletion estimate](../formal/Frankl/BoundedSpend.lean)

## 6. Finishing the estimate

The remaining $m'$ rows and the original $n$ points give a table with the stipulated bound on its weights. Hence
$$
 \frac{km}{n}\le \frac{km'}{n}+\frac{km/n+2k}{a}
 \le L_k(B)+\frac{U+2k}{a}.
$$
Taking the supremum gives (1). [Reading the table](../formal/Frankl/ReadTable.lean) · [Final inequality](../formal/Frankl/MeanInterval.lean)

The Lean theorem `approximation` treats the supremum over finite tables, allowing arbitrary common denominators $Q$ as above. It starts with the definition of non-FC linear systems. The equivalence to the explicit network LP in Section 2 is a separate argument.

## 7. Triple systems as an exact test

One can compute the entire sequence in this case.
$$
 L_3(B)=
 \begin{cases}
 1&1\le B\le2,\\
 6/5&3\le B\le6,\\
 9/7&7\le B\le26,\\
 4/3&B\ge27 .
 \end{cases} \tag{3}
$$

For the lower bounds use a path of $d=1,2,3,4$ triples on $2d+1$ points. In order, use the triples starting at indices $0,2,\ldots,2d-2$ of these lists.

| $d$ | Integer weights |
|---:|:---|
| 1 | $1,1,1$ |
| 2 | $2,2,3,2,2$ |
| 3 | $4,4,7,5,7,4,4$ |
| 4 | $12,12,23,17,27,17,23,12,12$ |

Direct addition shows the sum of the other two weights over triples incident to a point of weight $w$ is less than $3w$.

For the upper bounds a two-position row is impossible because strictness would require two weights each smaller than the other. Sort the three weights $u\le v\le w$. At the smallest we need $v+w<3u$, so $w<2u$. Hence the least cost at every position uses both others. With $Q=3$, every tag $(x,c)$ satisfies $x<c<3x$, where $c$ is the sum of the other two weights.

Call a position single when $c\ge2x-1$. No point can take another tag with it, and at least one position on every row is single since $\sum c=2\sum x$. All points take at most two tags.

* For $B\le2$ all tags are single.
* For $B\le6$ assign a single 2 tokens and each other tag 1. Two nonsingles on a row would imply $w+u\le2v-2$, hence $v\ge u+2$. Also $v+w\le3u-1$, forcing $u\ge5$, $v\ge7$. Every row therefore earns at least 5 tokens, and every point at most 2.
* For $B\le26$ assign a single 3 tokens. Each nonsingle earns 2 if $5c\ge7x+11$, otherwise 1. Two 2-token tags at one point imply $5(3x-1)\ge14x+22$, hence $x\ge27$. Each row with two nonsingles gives both of them 2 tokens. In fact, writing $T$ for the sum on the row, the other nonsingle has weight at least $(T+2)/3$ and the third position has weight at least $(T+1)/4$. So $c\ge(7T+11)/12$ and $5c\ge7x+11$. A row earns at least 7 and a point at most 3.
* For all $B$ use $t=c/(3x)$ and assign $1,2,3,4$ tokens successively on $(1/3,4/9)$, $[4/9,5/9)$, $[5/9,2/3)$ and $[2/3,1)$. Two tags at a point have $t_1+t_2<1$, so a point earns at most 4. On a row, $\sum(1+3t)^{-1}=1$. A row earning at most 8 would, in sorted token order, be bounded coordinatewise by $(1,3,4)$, $(2,2,4)$ or $(2,3,3)$. The respective sums of the infima of $(1+3t)^{-1}$ would be $3/7+1/3+1/4$, $3/8+3/8+1/4$ and $3/8+2/3$. All are at least one, and the infima are strict. Thus a row earns at least 9.

Summation proves (3). It follows also that $\tau_3=4/3$, consistent with [Long's classification](https://hexagonmath.org/pdf/2612.06648v2). The upper bound just given does not require that classification.

[Check the certificates](weight_program.py) · [Results](weight_program.txt) · [核验范围](verification.md#computing-the-threshold)
