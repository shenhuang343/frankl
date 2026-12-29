# Two finite price programs enclosing the threshold

**AI research draft without independent human peer review.** [中文](bracket-zh.md) · [LP generator](share_program.py) · [Lean upper bound](../formal/Frankl/FloorMinimum.lean) · [Checks and limits of formalization](verification.md#two-finite-programs)

## 1. Computing both endpoints

Let $k\ge3$, $D_s=2^s-1$, $D=D_{k-1}$ and $M\ge D$ be integers. Write $\tau_k$ for the supremum of $km/n$ over nonempty linear systems of $m$ distinct $k$-sets on their union of size $n$ that fail Frankl-completeness. Any two distinct edges of a linear system meet in at most one point. Frankl-completeness requires that every finite union-closed extension have a point of the original union occurring in at least half its members. Failure of this condition allows abundant points outside that union.

Use the following common LP for integer labels $1,\ldots,M-1$.
$$
\begin{array}{ll}
 \text{minimize}&v\\
 \text{subject to}&p_i\ge0,\qquad p_{M-1}\le v,\\
 &p_i+p_j\le p_{i+j}\quad(i,j\ge1,\ i+j<M),\\
 &\sum_{i=1}^{h}p_{b_i}\ge k\quad(\text{each permitted list }b).
\end{array} \tag{1}
$$

To test a list of length $2\le h\le k$ give each of its positions $i$ a weight $y_i>0$ and choose a nonempty subset $S_i$ of the other positions. The share at $i$ is $t_i=\sum_{j\in S_i}y_j/(D_{|S_i|}y_i)$. A list is permitted if these choices can be made so that all its positions satisfy the indicated test.

| Program | Permitted list | Meaning of the label |
|---|---|---|
| $G_k(M)$ | $Mt_i\le b_i$ | Round shares up |
| $U_k(M)$ | $Mt_i<b_i+1$ | Round shares down |

The strict inequality on the second line matters, including at $b_i=M-1$. Each test is a finite disjunction of rational linear feasibility problems. The two minima are computable with $M$ variables and $O_k(M^{k-1})$ constraints each.

**Theorem 1.** For every $M\ge D$,
$$
 G_k(M)\le\tau_k\le U_k(M).
$$
Moreover, for every integer $a\ge1$ and $T=2a+1$,
$$
 \boxed{\displaystyle M\ge3T D^{2T+1}
   \quad\Longrightarrow\quad U_k(M)-G_k(M)\le\frac{k}{a+1}.} \tag{2}
$$
Both endpoints tend to $\tau_k$. The difference between their computed values is itself a rigorous error bound whenever the finite optima are certified. There is no common denominator $Q$ for the local fees in (2). The [relative margin argument](relative.md) gives a separate estimate with a Lean proof for the lower endpoint.

For triples we compute both endpoints for every denominator. The first grid giving exact equality on both sides has $M=61$. Every grid with $M\ge87$ also gives equality. For quadruples we include two small pairs of certificates.

| $M$ | $G_4(M)$ | $U_4(M)$ |
|---:|---:|---:|
| 49 | $144/65$ | $44/19$ |
| 126 | $2884/1283$ | $350/153$ |

These are exact LP values. The [specialized four-uniform estimates](quad.md) give much tighter bounds on $\tau_4$.

## 2. Why the two programs work

We use the [independent row theorem and its scalar dual](shares.md). An independent table contains $m$ rows of lengths between 2 and $k$. Each position belongs to one of $n$ points. A point may occur several times in a row. The rows have their own weights and choices. If the sum of shares at each point is strictly below 1, then $km/n\le\tau_k$. The supremum is exactly $\tau_k$.

For each of (1)'s two tests, the minimum also equals the maximum of $km/n$ over tables of **permitted lists** with integer labels summing to at most $M-1$ per point. Allow an empty table. This follows from the same [finite LP duality and clearing of denominators](shares.md#4-a-finite-price-program) for either permitted set. In the maximization LP count rows of each permitted type and points of each label multiset of total at most $M-1$. At optimum, scale to integral counts and match each row occurrence to a point with a seat for that label.

We recall the reduction used in [the retained-share lemma](shares.md#3-keeping-only-positions-used-by-others). At each position replace the offer by one of minimum cost and discard unused positions. Every remaining position had share greater than $1/D_{h-1}$ after minimization on the original row of length $h$. Every minimum choice uses at least two other positions. One may repeat the reduction. Thus, when generating (1), skip lists of length $h$ with any label below $\lfloor M/D_{h-1}\rfloor$ for $U$, or below $\lfloor M/D_{h-1}\rfloor+1$ for $G$. They are implied by shorter lists. In particular, if labels zero are allowed with $p_0=0$, they can be eliminated when $M\ge D$.

The table description immediately gives $G_k(M)\le\tau_k$. For the other direction, start with an independent table of strict point budgets, apply the reduction, then round the shares down to $b_i=\lfloor Mt_i\rfloor$. These labels are positive and sum to at most $M-1$ per point. This proves $\tau_k\le U_k(M)$.

An equivalent proof extends any feasible price by $\phi(x)=p_{\lfloor Mx\rfloor}$ on $[0,1)$ with $p_0=0$. Superadditivity follows from the floor inequality and monotonicity of $p$. Every real row with all shares below one passes the floor test. Apply the [scalar minimum theorem](shares.md#1-a-scalar-dual-formula). In the formal proof the finite row codes use the floors of real upper labels $x_i\ge t_i$. For a given integer label $b_i$, such an $x_i$ with floor $\lfloor Mx_i\rfloor=b_i$ exists exactly when $Mt_i<b_i+1$, by taking $x_i=\max(t_i,b_i/M)$. [Codes](../formal/Frankl/FloorCodes.lean) · [Extension](../formal/Frankl/FloorPrice.lean) · [Feasibility](../formal/Frankl/FloorFeasible.lean) · [Attainment](../formal/Frankl/FloorMinimum.lean)

## 3. Connected tables with many points

We prove (2) for $k\ge4$. Take a maximizing upper table and witnessing rows for its labels. For $M\ge15$ we have $G_k(M)\ge k/2$. Indeed take one row of length four with equal weights and all three other positions chosen at each position. Use two points with two shares $3/7$ each. Then $2\lceil3M/7\rceil<M$.

We may therefore assume the maximizing table has $m>n/2$. On each row minimize the fees again and draw arcs from each position to each of its chosen positions. Keep only one terminal strongly connected component on each row. No retained choice leaves that component. All choices still minimize, and the shares can only have decreased. A retained component has at least three positions since every minimizing choice has size at least two. Each position is used by another, so for a retained arc $i\to j$ the retained-share lemma and the singleton offer give
$$
 y_i<D\,B_i\le D y_j,\qquad
 \frac{y_j}{D_{|S_i|}y_i}\ge D^{-2}. \tag{3}
$$
Here $B_i=t_i y_i$ is the minimum fee and the weights refer only to that row.

Form the bipartite incidence multigraph with a vertex for each row and each point and an edge for each retained position. Choose a component with ratio of rows to points at least the original ratio. It contains a cycle, since at least $3m'$ incidences connect $m'+n'$ vertices with $2m'>n'$. Parallel edges can form a cycle of length two.

**Connected enlargement.** Take any desired number of copies of this component in cyclic order. Choose one incidence on a cycle. In each copy reassign that occurrence to the corresponding point in the next copy. Removing the chosen incidence from a copy leaves it connected, and the new incidences connect the copies. Each point receives the same multiset of labels and shares as before. The weights stay with the positions. Thus we may assume $n>a$ in a connected table of ratio at least the original one. From now on $m,n$ count its rows and points.

The directed graph on points obtained from the retained arcs is strongly connected. Indeed inside any one row its positions can reach one another, and the incidence graph is connected. Each point therefore reaches at least $a+1$ points within $a$ steps. Otherwise its ball is already closed and contains the whole graph. By [the directed covering lemma](relative.md#2-a-directed-covering-lemma-with-sharp-radius) with empty exceptional set, we can mark at most $n/(a+1)$ points so that all points reach a mark in at most $2a$ steps.

## 4. Turning a slightly overfilled table into a strict one

Write $o(i)$ for the point owning position $i$ and use the row weights from Section 3. In the point matrix $A$, add $y_j/(D_{|S_i|}y_i)$ to entry $(o(i),o(j))$ for each retained arc $i\to j$. Thus $A\mathbf1$ is the vector of total shares, and (3) holds for each individual positive contribution.

Each retained label is at least $\lfloor M/D\rfloor$. Since $M\ge D^2$, a point accommodates at most $D$ positions. In fact $M=Dq+r$ with $0\le r<D\le q$, so $(D+1)q>M-1$. Consequently
$$
 A\mathbf1\le(1+\delta)\mathbf1,\qquad \delta=D/M .
$$
This uses $Mt_i<b_i+1$ and the point label bound $M-1$.

For each mark delete one row contributing an outgoing arc there. Call the remaining matrix $N$ and put $B=A/(1+\delta)$, $P=N/(1+\delta)$, $\eta=D^{-2}/(1+\delta)$. Then $0\le P\le B$ and $B\mathbf1\le\mathbf1$. For $g_s=\mathbf1-P^s\mathbf1$ we have
$$
 0\le g_s\le g_{s+1},\qquad g_{s+1}\ge B g_s.
$$
The second inequality follows by subtracting $P^{s+1}\mathbf1\le BP^s\mathbf1$ from $\mathbf1\ge B\mathbf1$. Every mark has $g_1\ge\eta$, and each original arc carries at least $\eta$. After at most $2a$ steps from any point to a mark we get $g_T\ge\eta^T\mathbf1$.

Set $x=\sum_{s=0}^{T-1}P^s\mathbf1$. Thus $\mathbf1\le x\le T\mathbf1$, and
$$
 x-Nx=g_T-\delta Px\ge(\eta^T-T\delta)\mathbf1.
$$
The hypothesis on $M$ gives $3T\delta\le D^{-2T}$. By $(1+\delta)^{-T}\ge1-T\delta>2/3$ we have $\eta^T>2T\delta$. Hence $x-Nx>T\delta\mathbf1\ge\delta x$.

Multiply the weight at every remaining position $i$ by $x_{o(i)}$. The new share sum at point $u$ is exactly $(Nx)_u/x_u<1-\delta$. Rounding up costs at most $D/M=\delta$ per point. Thus the surviving table fits the lower program. We have deleted at most $n/(a+1)$ rows and started with a ratio at least the upper optimum. This proves (2) for $k\ge4$.

This argument also shows that the supremum of $km/n$ over independent tables is unchanged if the point budgets are relaxed to **at most** one while each individual share remains **strictly below** one. Indeed, for any table of this kind, after the reduction in Section 3 the same connected enlargement applies if $m>n/2$. With no excess one can take $\delta=0$ in the propagation argument and dispense with rounding. Let $a\to\infty$. This corollary here concerns $k\ge4$.

## 5. The exact upper programs for triples

For $k=3$ we have $\tau_3=4/3$ by [the four-token bound and a four-row example](computable.md#7-triple-systems-as-an-exact-test). For every $M\ge3$ we have

| $U_3(M)$ | Denominators |
|---:|:---|
| $3/2$ | 3–8 |
| $18/13$ | 11, 13, 17 |
| $15/11$ | 10, 12, 14, 16, 19, 20, 21, 23, 25, 26, 28, 32, 34, 35, 41, 43, 50 |
| $4/3$ | All other $M\ge3$ |

Together with the [exact lower programs](shares.md#6-all-triple-grids) this proves (2) for $k=3$.

**Large denominators.** For $M\ge60$ set $u=\lfloor M/3\rfloor$, $w=\lfloor5M/9\rfloor$. Score each label by the number of cutoffs it meets or exceeds among
$$
 u,\quad M-w,\quad w,\quad M-u .
$$
Each point scores at most four. Indeed $4u\ge M$, and with three positive scores we have $w+2u\ge M$ and $2(M-w)+u\ge M$. With two such scores use $u+(M-u)=M$ and $(M-w)+w=M$.

On a triple, minimizing choices use both other positions. The exact permission test is
$$
 \sum_{i=1}^3\frac{1}{1+3(b_i+1)/M}<1,
$$
since these are strict lower bounds on the weights as fractions of their total. Every label is at least $u$. If a triple scored at most eight, its sorted scores would be dominated by $(1,3,4)$, $(2,2,4)$ or $(2,3,3)$. In score classes at most $1,2,3,4$ the upper limits on $(b_i+1)/M$ are respectively
$$
 A=\frac49+\frac8{9\cdot60},\qquad B=\frac59,\qquad
 C=\frac23+\frac2{3\cdot60},\qquad 1.
$$
For $(A,C,1),(B,B,1),(B,C,C)$ the excesses of the displayed sum over 1 are $9/38948$, $0$ and $25/728$. All contradict the strict test. Hence each row scores at least nine, giving $U_3(M)\le4/3$.

**Finite part.** For $3\le M\le8$, in order, the scores at labels $1,\ldots,M-1$ are
$$
 (1,2),\ (0,2,2),\ (0,1,2,2),\ (0,1,1,2,2),\
 (0,0,3,4,6,6),\ (0,0,1,2,2,3,3).
$$
Each point scores at most the last entry and each row at least twice that. A row of labels $(M-1,i,M-1-i)$ exists for some $1\le i<M-1$ in each case and fits on two points.

For $9\le M<60$ use the [path and rank scores](shares.md#6-all-triple-grids) with the new permission test. Explicitly set $b=M-1$, $q_0=0$ and let $q_{j+1}$ be the least valid last label on $(b-q_j,b,q_{j+1})$, stopping when none exists. Use those $d$ rows as a path on $2d+1$ points. Write $R(i)=|\{j:1\le j\le d,\ q_j\le i\}|$. Score $i<q_1$ by zero, $i>b-q_1$ by $2d$, and all other labels by $R(i)+d-R(b-i)$. The [integer check](check_intervals.py) verifies that all rows score at least $4d+2$ and all point multisets at most $2d$. It handles multisets of three or more labels as well. Thus $U_3(M)=3d/(2d+1)$.

## 6. Exact checks

Run `python3 -IBS fc/share_program.py --upper 4 126` to generate an upper LP. Replace `--upper` by `--lp` for the lower one. For triples and quadruples the generator solves the explicit inequalities for the last label. The [two quadruple inequalities](shares.md#7-generating-and-checking-the-lp) apply with each upper share $(b_i+1)/M$ and a strict comparison to 1. In the forward direction all required bounds on the normalized positions are then strict. Conversely if the sum of the lower bounds is strictly below 1, choose the last weight or last two weights just above their lower bounds and distribute the remaining unit with every necessary inequality strict. For longer rows use elimination with strict comparisons in the upper test.

The [certificates](price_certificates.json) for $k=4$ contain integer prices including $v$, scaled by a positive integer $d$, and nonnegative integer multipliers. To verify optimality start with $d$ copies of the cap constraint $v-p_{M-1}\ge0$. A multiplier with two labels adds copies of $p_{i+j}-p_i-p_j\ge0$. One with three or four labels adds copies of the row constraint. After addition all price coefficients other than that of $v$ are nonpositive. The constant on the right is exactly the candidate value times $d$. Feasibility of the candidate and nonnegativity of prices prove equality.

[Run the integer checks](check_intervals.py) · [Results](check_intervals.txt) · [Formal proof scope](verification.md#two-finite-programs)
