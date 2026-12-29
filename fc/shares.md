# One price function for the average degree threshold

[Preprint · Hexagon 2612.10849v1](https://hexagonmath.org/2612.10849v1)

**AI research draft without independent human peer review.** [中文](shares-zh.md) · [Lean reduction](../formal/Frankl/IndependentMean.lean) · [Lean minimum](../formal/Frankl/ScalarPrice.lean) · [Lean finite LP](../formal/Frankl/FinitePrices.lean) · [Generate an LP](share_program.py) · [Checks](verification.md#independent-weights)

A [sharper uniform error estimate](relative.md), omitted from v1, reduces the grid size required in Section 5.

## 1. A scalar dual formula

Fix $k\ge3$ and put $D_j=2^j-1$, $D=D_{k-1}$. A linear system consists of $m>0$ distinct $k$-sets, called edges, on their union of size $n$. Distinct edges intersect in at most one point. The system is Frankl-complete (FC) if in every finite union-closed family containing all its edges some one of the original $n$ points occurs at least half the time. Additional points are allowed in such a family. Let $\tau_k$ be the supremum of $km/n$ over non-FC linear systems. Failure of FC gives no counterexample to Frankl's conjecture.

Give **one** row of $h$ positions positive real weights $y_i$. At each position $i$ choose a nonempty subset $S_i$ of the other positions. The **share** paid there is
$$
 t_i=\frac{\sum_{j\in S_i} y_j}{D_{|S_i|}y_i}.
$$
Use only rows with $t_i<1$ at all positions.

**Theorem 1.** The number $\tau_k$ is the **minimum** of $v$ for which there is a function $\phi:(0,1)\to[0,v]$ satisfying
$$
\begin{aligned}
 \phi(x+y)&\ge\phi(x)+\phi(y) &&(x,y>0,\ x+y<1),\\
 \sum_{i=1}^k\phi(t_i)&\ge k &&(\text{every row of size }k).
\end{aligned} \tag{1}
$$
One may require $\phi$ to be right-continuous. Equivalently one can require the second inequality, with the same right side $k$, at all sizes $2\le h\le k$. The function may have jumps.

In particular, a proof of a proposed bound $\tau_k\le v$ can always be formulated as one price per real number, with one inequality on pairs and one on a single row. Sections 4–5 give finite LPs with just $M$ variables and an explicit convergence estimate. For triples we determine their values for every denominator $M$.

We use the [strict potential criterion, table construction and integer approximation](computable.md). These results start with [C. D. Long's criterion for linear systems](https://hexagonmath.org/pdf/2612.01186v1). The local choices occurring in his criterion have a common weight for each point. The next step permits independent weights at every occurrence of the same point.

## 2. Relating independent rows to actual linear systems

Take any $m$ rows, each of size between 2 and $k$. Assign every position to one of $n>0$ points, allowing repetitions even within a row. Let every point have total share **strictly less than one**. Denote the supremum of $km/n$ over these tables by $T$. A non-FC linear system admits such a table by the strict potential criterion. Hence $T\ge\tau_k$.

**Lemma 2.** $T=\tau_k$.

**Proof.** Index the distinct weights occurring in a table by $w_1,\ldots,w_d$. For any positive integer $N$ take copies of the rows indexed by $z\in\{0,\ldots,N-1\}^d$. Take copies of the points indexed by $x\in\{0,\ldots,N\}^d$ and give each point in layer $x$ the weight
$$
 g(x)=\prod_{i=1}^d w_i^{x_i}.
$$
A position of weight $w_i$ assigned to $p$ now uses point $(p,z+e_i)$ in row layer $z$. The equality $g(z+e_i)=g(z)w_i$ multiplies the weights of **all** positions in that row by the common factor $g(z)$. All shares are preserved. For each fixed original position its copies reach any given point at most once, by injectivity of translation. Hence every point in the new table still pays strictly less than its weight. Positions can be padded to $k$ as inactive slots.

The [common-weight table construction](computable.md#3-from-a-table-to-linear-systems) handles repeated points, padding and linearity. It applies to positive real weights as well as integers. Thus
$$
 \frac{km}n\left(\frac{N}{N+1}\right)^d\le\tau_k .
$$
Let $N$ tend to infinity. This proves the lemma. It asserts equality of suprema. A finite independent table need not itself be a system on the same number of points. [Box identity](../formal/Frankl/BoxExtension.lean) · [Construction](../formal/Frankl/LocalRows.lean) · [Budget and limit](../formal/Frankl/LocalMean.lean) · [Both directions](../formal/Frankl/IndependentMean.lean)

## 3. Keeping only positions used by others

For a row write $B_i$ for the least possible value of $t_i y_i$. Choose minimizing sets $S_i$, breaking ties arbitrarily. Put $r=h-1$. Two active positions are impossible since each weight would have to be smaller than the other. Thus $r\ge2$.

**Lemma 3.** If $i\in S_j$ then $y_i<D_r B_i$.

**Proof.** Write $s=|S_j|$, $p=|S_i|$. Deleting $i$ from $S_j$ gives
$$
 y_i\le(D_s-D_{s-1})B_j=2^{s-1}B_j.
$$
This also holds at $s=1$ by $D_0=0$. If $j\notin S_i$ then $B_j\le B_i$, and $2^{s-1}\le2^{r-1}<D_r$. Otherwise
$$
 D_p B_i\ge y_j+D_{p-1}B_j>2^{p-1}B_j.
$$
Now use $2^{s-1}D_p\le 2^{p-1}D_r$, since $D_a/2^{a-1}$ increases with $a$. This proves the lemma.

Replace a row by $\bigcup_i S_i$, keeping the choices at its surviving positions. They still have the minimum costs there. The total share at any point can only decrease. Every surviving share now exceeds $1/D_r\ge1/D$, so each point accommodates at most $D-1$ positions. Repeating the reduction until it stops gives shares greater than $1/D_{h'-1}$ for the **final** size $h'$. This last refinement is optional.

Singleton choices cannot minimize a cost. Indeed, if $S_i=\{j\}$ then $B_j<y_j=B_i<y_i$. If $i\in S_j$ replace it by $j$ to get a cheaper offer for $i$. Otherwise add $j$ to $S_j$. The cost of this offer is below $y_j$ since $D_s+1\le D_{s+1}$. Either case contradicts minimality. [Comparison](../formal/Frankl/MinimumShare.lean) · [Retained positions](../formal/Frankl/KeepPositions.lean) · [Degree bound after one reduction](../formal/Frankl/ReducedRows.lean)

## 4. A finite price program

For an integer $M\ge2$ use labels $a\in\{1,\ldots,M-1\}$. A list $(a_i)_{i=1}^h$ for $2\le h\le k$ is **admissible** when some row has $t_i\le a_i/M$. For fixed choices this is a rational linear feasibility problem
$$
 y_i\ge 1,\qquad a_iD_{|S_i|} y_i\ \ge\ M\sum_{j\in S_i}y_j .
$$
Scaling allows the lower bounds 1. Enumerate the choices, using at most $k$ real variables per test.

Define $G_k(M)$ as the supremum of $km/n$ over independent tables with every share greater than $1/D$ and at every point
$$
 \sum\lceil M t_i\rceil\le M-1.
$$
Include the empty table with value zero. Allowing smaller shares gives the same value by Lemma 3. One can use any integral labels at least $Mt_i$ since replacing them by the ceilings can only help.

**Theorem 4.** The following finite rational LP has minimum $G_k(M)$.
$$
\begin{array}{ll}
 \text{minimize}& v\\
 \text{subject to}
   &p_a\ge0,\quad p_{M-1}\le v,\\
   &p_a+p_b\le p_{a+b}\qquad (a,b\ge1,\ a+b<M),\\
   &\sum_i p_{a_i}\ge k\qquad(\text{every admissible list}).
\end{array} \tag{2}
$$

**Proof.** For the maximizing LP take variables $u_e\ge0$ for each admissible list $e$ and $z_c\ge0$ for each multiset $c$ of labels summing to less than $M$, including the empty multiset. Use the normalization $\sum_c z_c=1$. For each label $a$ impose
$$
 \sum_e u_e N_e(a)\le\sum_c z_c N_c(a),
$$
where $N$ counts occurrences. Maximize $k\sum_e u_e$. Every table gives a feasible solution by dividing counts by $n$. Conversely, scale a rational solution to integers. Give each row copy its own witnessing weights and choices. Match every position to a distinct seat of its label at a point, ignoring unused seats. This is an independent table after the possible reduction in Section 3. The LP has a rational optimum since it is feasible and bounded, with $\sum_e u_e\le M-1$.

The ordinary LP dual has nonnegative prices $p_a$, the row constraints of (2), and $\sum_{a\in c}p_a\le v$ for each point multiset. Replace $p_a$ by the maximum price sum of any multiset of total label at most $a$. This only raises the row sums. Concatenating multisets proves superadditivity, and the new price at $M-1$ is at most $v$. Conversely the constraints in (2) imply all the point constraints by monotonicity and superadditivity. This proves (2) by finite LP duality.

There are $M$ variables. The pair constraints number $O(M^2)$. Sort each list. For fixed first $h-1$ entries, it suffices to keep the smallest feasible last entry. This takes $O(\log M)$ feasibility tests by monotonicity. The number of row constraints is $O_k(M^{k-1})$. One may skip rows with a label at most $M/D_{h-1}$ by repeated application of Lemma 3, since the final shorter list already imposes a stronger constraint.

## 5. Effective convergence and the infinite dual

In the notation of [the integer approximation](computable.md#1-a-uniform-algorithm), let $Q$ be any positive common denominator for $1/D_1,\ldots,1/D_{k-1}$. For every positive integer $B$ and every $M\ge DQB$,
$$
 L_k(B)\le G_k(M)\le \tau_k. \tag{3}
$$
Indeed, apply the reduction once to a table with integral point weights $w\le B$. Each remaining share at that point is a multiple of $1/(Qw)$. Hence its unused capacity is at least $1/(Qw)$, and rounding up increases the sum by less than $D/M\le1/(Qw)$. This proves the first inequality. Lemma 2 gives the second.

In particular for $a\ge2$, $t=\lceil\log_2 a\rceil$, $s=at$ and $B=(s+1)(3Q)^sD^{s+1+ka}$, the error is at most $(D/(k-1)+2k)/a$ **for every** $M\ge DQB$. Thus $\lim_{M\to\infty}G_k(M)=\tau_k$. [Integer rounding](../formal/Frankl/RoundShare.lean) · [Explicit estimate and limit](../formal/Frankl/GridValue.lean)

**Proof of Theorem 1.** A bounded nonnegative superadditive function on $(0,1)$ is nondecreasing and tends to zero at zero, since $l\,\phi(t)\le v$ whenever $lt<1$ for a positive integer $l$. Any row of size less than $k$ can be padded with extra positions of arbitrarily large weight, each choosing one original position. The old shares stay fixed while the extra shares tend to zero. Thus (1) applies to shorter rows as well. Summing over rows and over points gives $km\le vn$, hence $\tau_k\le v$.

For the reverse direction take $v=\tau_k$. Seek prices on the rationals in $(0,1)$ satisfying the range and pair constraints in (1) and all rational upper labels $x_i\ge t_i$ in the row constraints. Every finite subsystem is feasible by (2)–(3) with a common denominator $M$ of those labels. These are closed constraints on the compact product of copies of $[0,\tau_k]$. The finite intersection property gives a solution $p$ on all the rationals.

Set $\phi(x)=\inf\{p(q):x<q<1,\ q\in\mathbb Q\}$. This function is nondecreasing and right-continuous. For rational $q>x+y$ write $q=q_1+q_2$ with rational $q_1>x$ and $q_2>y$. Superadditivity for $p$ now gives that for $\phi$. Approximate every real share from above by rational labels to obtain each row inequality. This proves attainment at $\tau_k$. The direction of approximation matters because point capacities are strict.

## 6. All triple grids

For triples the exact answer is $G_3(M)=3d/(2d+1)$, with $d$ in this table. For convenience set $G_3(1)=0$.

| $d$ | Denominators $M$ |
|---:|:---|
| 0 | 1, 2 |
| 1 | 3–6, 8 |
| 2 | 7, 9–18, 20, 23 |
| 3 | 19, 21, 22, 24–60, 62–66, 68, 70–72, 74, 78, 80, 86 |
| 4 | 61, 67, 69, 73, 75–77, 79, 81–85, every $M\ge87$ |

In particular these optima can decrease as the denominator increases, although $G_k(M)\le G_k(M')$ whenever $M$ divides $M'$.

Here is a direct proof. For a triple one may take both other positions in each choice by Section 3. Hence the exact test on three labels is
$$
 \frac{M}{M+3a}+\frac{M}{M+3b}+\frac{M}{M+3c}\le1.
$$
Indeed each summand is the minimum fraction of the total weight that the corresponding position must receive. Every feasible label exceeds $M/3$, and the largest is at least $2M/3$.

Write $b=M-1$. Let $f(a)$ be the smallest $c$ giving an admissible triple $(a,b,c)$, with $f(a)=M$ when there is none, including $a=0$. Thus if $9ab>M^2$,
$$
 f(a)=\min\left(M,\left\lceil
 \frac{M^2(2M+3(a+b))}{3(9ab-M^2)}
 \right\rceil\right).
$$
Otherwise $f(a)=M$. The function $f$ is nonincreasing. Start with $q_0=0$ and use $q_{j+1}=f(b-q_j)$ until the first $M$. Let $q_1,\ldots,q_d$ be the terms before that stop. For each of them use one row $(b-q_{j-1},b,q_j)$. The last position of a row and the first position of its successor fit together exactly within $b$. Assign all other positions to their own points. This yields $d$ rows on $2d+1$ points. The known upper bound $\tau_3=4/3$, also proved by [an independent four-token argument](computable.md#7-triple-systems-as-an-exact-test), excludes even a prefix of length 5. Therefore the procedure stops. The terms before the stop are strictly increasing by monotonicity, since repetition would prevent stopping.

To certify the upper bound when $d>0$, let $P(x)=|\{j:1\le j\le d,\ q_j\le x\}|$. Give label $x$ the score
$$
 s(x)=\begin{cases}
 0 & x<q_1,\\
 2d & x\ge q_1,\ x>b-q_1,\\
 P(x)+d-P(b-x)&q_1\le x\le b-q_1.
 \end{cases}
$$
Any point scores at most $2d$. There are at most two positive scores since $q_1>M/3$. Two such labels must be in the third case, and their sum of scores is bounded by that of complementary labels $x,b-x$.

On any admissible row the largest label scores $2d$. Let the other labels be $x,y$. All labels are at least $q_1$. With $j=P(b-x)$ we have $q_j\le b-x$, so
$$
 y\ge f(x)\ge f(b-q_j)=q_{j+1}.
$$
In particular $j<d$, and $P(y)\ge P(b-x)+1$. Interchanging $x,y$ gives the other inequality. As $s(x)\ge P(x)+d-P(b-x)$ on used labels, the row scores at least $4d+2$. Thus $3m/n\le3d/(2d+1)$.

Evaluating the recurrence for $1\le M\le122$ gives the table. For $M\ge123$ take the $61$-grid path with $q=(21,30,39,60)$. Round each fraction $a/61$ up to the next multiple of $1/M$, retaining it if already exact. Each point acquires less than $2/M<1/61$ extra share. The same path still works.

## 7. Generating and checking the LP

The general feasibility test in the [program](share_program.py) uses integer Fourier–Motzkin elimination, with strict positivity of the weights in place of scaling them to at least 1. The current generator uses [explicit tests](bracket.md) at lengths three and four, retaining elimination for longer rows and for cross-checks. For each center it tries the $s$ smallest other weights for $2\le s<h$. It assigns the largest label to the smallest weight and so on. To justify this ordering, if $y_i\le y_j$ then any offer for $i$ gives an offer no dearer for $j$ by replacing $j$ by $i$ if needed. Thus $B_i/y_i\ge B_j/y_j$, and sorting the labels preserves admissibility. Testing these restricted choices without explicit order constraints on the weights also suffices. Any solution found already certifies a row.

**Independent four-position test.** Write $a\ge b\ge c\ge d$ for the labels divided by $M$, and $u\le v\le w\le z$ for the corresponding weights. Feasibility is equivalent to at least one of the following two inequalities.
$$
\begin{aligned}
 \sum_{t\in(a,b,c)}\min\left(\frac1{1+3t},\frac{1+1/(7d)}{1+7t}\right)&\le1,\\
 \sum_{t\in(a,b)}\min\left(\frac{1+1/(3c)}{1+3t},\frac{1+1/(3c)+1/(3d)}{1+7t}\right)&\le1.
\end{aligned}
$$
The sums count entries with multiplicity. If $z$ uses all three other positions, normalize $u+v+w=1$. Then $z\ge1/(7d)$ and the first three positions must meet the respective lower bounds in the first sum. Otherwise a minimizing choice of two at $z$ gives $w\ge4(u+v)/3$, so $w$ also has a minimizing choice of two. Normalize $u+v=1$ to get $w\ge1/(3c)$ and $z\ge1/(3d)$. This gives the second sum. Conversely take the displayed lower limits for the last weight or the last two weights and allocate the normalized unit among the remaining positions subject to the indicated lower bounds. These choices remain valid without imposing any order on the reconstructed weights.

Run `python3 -IBS fc/share_program.py --lp 3 61` to emit (2). The [default checks](share_program.txt) include exact score and capacity tests for every $M\le122$. The Lean proofs include the two minimum statements, using a second argument given below. [Verification scope](verification.md#independent-weights)

## 8. Another proof of duality using integral multiplicities

The formal proof goes directly from integral tables to simultaneous prices, including when the label set is infinite. Here is the argument.

Let $D_i$ and $C_j$ range over two collections of finite lists of labels, allowing repetitions. Suppose each singleton list is available among the $C_j$. Write $N_X(t)$ for the multiplicity of $t$ in $X$. Assume that whenever $a$ lists of the first kind fit into $b$ lists of the second kind, meaning the demand for each label is at most its supply, we have $ak\le bv$. Lists can be taken repeatedly. Then there is a simultaneous nonnegative price of all labels paying at least $k$ per first list and at most $v$ per second list.

**Finite coordinates.** Restrict the labels to a finite set $S$. Use first lists supported there and all second lists with outside labels ignored. In coordinates $S$ together with one extra coordinate, consider the vectors
$$
 (N_{D_i},-k),\qquad (-N_{C_j},v).
$$
No finite sum with nonnegative integer multiplicities can be strictly negative in every coordinate. Such a sum would give lists with enough supply and $ak>bv$.

Here is an elementary alternative for any collection of vectors in a finite positive dimension. If no probability vector has nonnegative dot product with each vector, compactness of the simplex gives a finite subcollection and a number $u>0$ so that for each probability vector some dot product is at most $-u$. Indeed take a finite subcover by strict violations and maximize the minimum of those finitely many dot products.

Add $u$ to each coordinate of each selected vector. The squared norms of the resulting vectors are bounded by some $H$. Start at $x=0$ and repeatedly add such a vector $y$ with $x_+\cdot y\le0$, where $x_+$ is the coordinatewise positive part. This is possible by normalizing $x_+$ when nonzero. The inequality
$$
 \|(x+y)_+\|^2\le\|x_+\|^2+2x_+\cdot y+\|y\|^2
$$
bounds each coordinate of the sum after $N$ steps by $\sqrt{NH}$. Undo the shifts. For $N>H/u^2$ the sum of the original vectors is strictly negative everywhere, as required. [Uniform violation](../formal/Frankl/UniformLoss.lean) · [Iteration and alternative](../formal/Frankl/IntegralAlternative.lean)

Apply the alternative. The probability vector must give the extra coordinate positive weight, since otherwise all singleton constraints force zero elsewhere. Divide by its value there to obtain the required prices on $S$. Extend them by zero. For arbitrary labels each finite set of constraints is covered by some such $S$. All prices lie in $[0,v]$ and each constraint involves finitely many coordinates, so compactness gives simultaneous prices. [Finite comparison](../formal/Frankl/ListComparison.lean) · [Compactness](../formal/Frankl/ListPrices.lean)

**Application.** Use local rows as demands and all point lists of total share less than one as supplies. An injection matching occurrences of each label gives an assignment of the positions to points. This proves the hypothesis by Lemma 2, and the converse is double counting. For real labels in $[0,1)$, replace the price at $x$ by the supremum over lists of cost at most $x$. The empty list is allowed. This gives a superadditive majorant up to the very same cap. For grid labels use their values divided by $M$ as costs. In either case label zero can be included at price zero. [Assignment](../formal/Frankl/AssembleRows.lean) · [Prices](../formal/Frankl/PackedPrice.lean) · [Double count](../formal/Frankl/SlicePrice.lean) · [Superadditivity](../formal/Frankl/PriceClosure.lean)

The statement [`scalar_minimum`](../formal/Frankl/ScalarPrice.lean) uses all active lengths up to $k$ and all upper labels, equivalently the actual shares by monotonicity. The optional right-continuity and reduction to length exactly $k$ follow by the written arguments in Section 5. The statement [`finite_program`](../formal/Frankl/FinitePrices.lean) uses a finite set of multiplicity vectors, each of its $M$ coordinates in $\{0,\ldots,k\}$. It includes the forced coordinate $p_0=0$ and the redundant bounds $p_a\le v$ for every label. The definition of the valid vectors uses existence of a witnessing row. The sorted enumeration and the implementation of elimination are separate from the formal proof.
