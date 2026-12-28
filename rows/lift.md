# Changing the empty-row mass and bounding one conditional entropy at a time

[701 without the fifteen-point theorem](ten.md) · [Fifteen edges](orders.md) · [Rank tails](boolean.md) · [Checks](verification.md#rank-tails-and-fifteen-edges)

**AI research draft without independent human peer review.** [中文证明](lift-zh.md) · [Parameters](lift.json) · [Row and triple checks](lift.cjs) · [Rational audit](lift.py) · [Suffix check](suffix.cpp) · [Scope](verification.md#extension-to-701)

**Conditional theorem.** Assume the [fourteen-point theorem, the conditional exclusion at fifteen points and the stated local inputs](range.md). A finite union-closed family with nonempty union and all degrees strictly below half its size has at least **701 distinct members**. At least three distinct nonzero incidence columns have degree at least **350**. The unrestricted conjecture remains open.

A [separate proof through 653 members](fifteen.md) uses estimates below without invoking the fifteen-point exclusion.

Suppose there is such a family with at most 700 members. Minimize its size and then the number of columns. By the [685-member bound](eighth.md) and [minimality reduction](README.md) we can include the empty row, merge identical columns and restrict to
$$
 685=m_0\le m\le M=699,\qquad m\text{ odd},\qquad 16\le n\le(m-1)/2 .
$$
The [alternative proof through fourteen](fourteen.md) uses some of the estimates below with its own calculation. The fifteen-point exclusion and its local inputs still need separate review.

We adjust the sampling distribution. We then assume the available gain falls short of the required strict inequality and use the resulting upper bound on each position after deducting the certified contributions of the others. All logarithms are natural.

A [later proof of 685](seventh.md) uses [seven edges on fifteen columns](stopped.md) to avoid the fifteen-point exclusion.

## 1. An exceptional numerator

Take the same minimizing column weights as in the [row argument](proof-zh.md), with row score $s(A)$. Set $L=73/50$ and define
$$
 F(t)=e^{-1.78t-3.27t^2},\qquad
 f_A=\begin{cases}L,&A=\varnothing,\\F(s(A)),&A\ne\varnothing,\end{cases}
 \qquad mh=\sum_A f_A,\qquad \nu(A)=f_A/(mh).
$$
Nonempty rows of score zero retain numerator 1. The first-order condition at the minimizer compares $\sum_A F(s(A))1_{i\in A}$ to $\sum_A F(s(A))s(A)$. The empty row contributes zero on both sides. Thus column probabilities still have upper bound $p=\mathbb E_\nu s$, attained on positive-weight columns. The larger denominator only decreases $p$, so $p<1/2$. The lower bound $h>.070$ persists.

On $[0,1]$ we have $F(t)\le1/(1+t)\le1-t/2$. Each column has at least five full edges, so $\sum_A s(A)\ge5$ and $mh\le m-5/2+L-1<m$. The same boxes cover $p,h,W=\mathbb E_\nu s^2$. All distances, histories and prefixes now refer to the adjusted input. The triple estimates continue to have equal marginals on the support, the required moment identities and independent samples.

For independent $X,Y$ of law $\nu$, let $\pi$ be the law of $Z=X\cup Y$. Then
$$
 H(X)=\log(mh)+1.78p+3.27W-\frac{L\log L}{mh},\qquad
 m\pi_\varnothing=\frac{L^2}{mh^2}.\tag{1}
$$

### Row bound

Keep the notation $P,V,J,c_0,c_2,t,r_0,z,u,v,\beta_j,H_j$ of the row argument. Put $D_0=z+2\sum_j\beta_j H_j(0)$. The moment inequalities use nonnegative squares and their tangents and apply to the adjusted $\nu,h$. Replacing $F(s)$ by $f_A$ changes one term in the row estimate. For the empty row the price becomes $J(0)-(L-1)D_0$. Consequently $Q_m$ decreases by $(L-1)D_0/m$, with ordinary, marked and degree slacks unchanged. Write $q=1-p,\lambda=\phi q$. Using (1), the change to the right-hand side of the master inequality scaled by $M$ is
$$
 \frac{M}{m}\left[(L-1)D_0-\lambda\,\frac{L\log L}{h}\right].\tag{2}
$$
Both expressions here are evaluated at the same $p,h,W$. The two input laws need not belong to the same box.

Use a lower bound on $D_0$, an upper bound on $\phi(1-p_-)$ and the lower endpoint $h_-$ to bound the bracket below by $a$. If $a\ge0$ we may use $a$. If $a<0$ we use $Ma/m_0$. In either case use $a_*=\min(a,Ma/m_0)$. Separately, with $Y_0\le V(0)$, use
$$
 b_*=\max_{j=0,\ldots,120}
 \left[(1-e^{-j/20})Y_0-\frac{jL^2}{20m_0h_-^2}\right].
$$
This bounds $M D(\pi_\varnothing,V(0)/m)$ below by first using the tangent bound on $m$ times the loss and then nonnegativity. `elevate` removes the original empty loss credit in `env` and deducts $a_*+b_*$ instead. The extreme-diameter adjustment in mode 0 is applied separately. Write $T_*$ for the resulting target.

### Histories, full edges and prefixes

Follow the [zero-event argument](eighth.md) for choosing the prefix $I$ and a free seven or eight. With the notation there we seek
$$
 M(G-G_I+R_*+D_J+G_I-G_I^*)>T_* .\tag{3}
$$
When the zero-event test alone suffices we can stop. The following substitutions apply.

* A zero input prefix of probability $x$ still gives output probability $x^2$. Replace $Mh_+x_+-1$ by $Mh_+x_+-L$ in the internal-row inequality since the empty row is excluded.
* In a free suffix the zero history contains only the empty row. Its mass has lower bound $d_0=L/(Mh_+)$. Every ambiguous history avoids that row, as does every full edge. All numerator ratios used for ambiguous histories and full edges consequently retain their original bounds.
* For the [same-history estimate](advance.md) at an input history of mass $\alpha$, the two sources have masses $2L\alpha/(mh)$ and $\alpha^2$. The denominator in the quadratic bound becomes $1/(m\alpha)+h/(2L)$. Thus the single-bit bound uses $1+h/L$ and the joint penalties $C_j$ use $h_+/L$ in place of $h_+$. The middle-position correction uses the upper bound in (1) with upper endpoints for the positive terms and the subtraction $L\log L/(Mh_+)$.
* When there are at least eight edges in a direction, take just eight including the marked edge. In the parallel-edge argument count only those edges in $K$. Other endpoints can be dropped from the norms. As with six and seven, conditional on $j$ earlier directions, $\mathbb E K\le\min(2^j,1+7j/(r-1))$, with value 1 if $r=1$. Interpolate between adjacent integers as before. Keep the [weighted calculation](weighted.md) with five edges.

## 2. Column count from total entropy

Pick the low-entropy positions in reverse order with the [same thresholds](eighth.md). Let $k=7$ or 8, let $r$ be the low count and let $b_j\le\theta_j$ be their input conditional entropies. Since each marginal is at most $p_+\le1/2$, the chain rule gives
$$
 \log(m_0h_-)+1.78p_-+3.27W_- - \frac{L\log L}{m_0h_-}
 \le H(X)\le (n-r)h_2(p_+)+\sum_{j=1}^r\theta_j .\tag{4}
$$
Start at 16, increasing the proposed count only if the lower bound strictly exceeds the upper bound. Call the resulting lower bound $n_0$. It can depend on $k,r$. Count $n_0-3-k$ middle positions and at least $n_0-r$ marks outside the low group.

In the [dimension cost](range.md), let $c=c_0-c_2\ge0$ and let $f$ be `fee`, an upper bound on the power-test cost per extra column. After scaling by $M$ each column beyond 16 adds at least $(M/m)c-Mf\ge c-Mf$ to the main lower bound. For a negative difference `env` has already paid up to the maximum column count. The two maxima of the row function use the same curvature adjustment. Thus one may deduct a further $(n_0-16)\max(0,c-Mf)$ from the target. This explains `nFee`. The earlier downward rounding also remains valid.

## 3. Keeping all other contributions

Fix the prefix, suffix order, $k,r$ and an interval $[l,u]$ for the total low weight $\omega$. Use one common output fraction $\eta=1/T$ in the [weighted suffix proof](weighted.md). For $\lambda_*\ge0$ allow the price coefficient $\rho\le\lambda_*$ of the low positions to be negative. Let $L_*$ be a nonnegative common lower bound on $\ell(w)+\lambda_* w$. Use $\ell(w)+\rho w$ at low positions. The remaining marks then contribute at least
$$
 (n_0-r)L_*-\lambda_*+(\lambda_*-\rho)l .
$$
Indeed $\rho\omega+\lambda_*(1-\omega)\le\lambda_*-(\lambda_*-\rho)l$. On a mesh cell use the **right endpoint** of the weight for a lower bound on $\rho w$ when $\rho<0$. The middle-position estimate of the additional marked slack must use the same $\lambda_*$ as this display.

Write $A$ for the fixed lower bound including this display, the high and middle positions and the prefix correction. Write $B$ for the target after dimension adjustment, also deducting the reserved $Mc$ in the corresponding seven-position branch. Set
$$
 D_j=M\Delta_j+\ell(w_j)+\rho w_j
$$
where $\Delta_j$ is the output conditional entropy less $\lambda$ times the input conditional entropy.

**Simultaneous use.** A lower bound $z_j$ is supported either directly by $z_j\le D_j$, or via the [trial and joint merging argument](proof-zh.md) with [weighted discounts](weighted.md). In the second case the local estimate must be available whenever $D_j<z_j$. A test with a larger trial value $t\ge z_j$ suffices, since then $D_j<t$.

Choose any such list of bounds, taking $C$ to be the positions with $D_j<z_j$ on the actual data. Perform a single joint merge for $C$. Use the direct bound elsewhere. Ordinary row slack is split in fractions $1/r$, and the degree budget for six edges costs at most $t\sigma/r$ per position, with $t$ here the row coefficient. Retain dummy operations in the random order for omitted positions. Merge any marked edges needed by the middle positions afterwards. This proves the joint bound $A+\sum_j z_j$. Local slopes may differ between tests. Only the output fraction and resource allocation have to agree. In particular each position can use its best certified bound so far.

Suppose the available total is at most $B$. Force position $j$ to use its direct bound while keeping all the others. Thus
$$
 D_j\le B-A-\sum_i z_i+z_j .\tag{5}
$$
In a cell with $\ell(w_j)+\rho w_j\ge v$ let $y_j$ be the current entropy ceiling. Skip the cell if $v$ exceeds the right-hand side of (5). Otherwise obtain $\Delta_j\ge s_j b_j$ by the [scalar bounds](proof-zh.md). Use $\min(jw_+,ju/r)$ for the weight cap and $\sum_{i<j}y_i$ for the sum of later entropies. Whenever $s_j>0$ we can replace
$$
 y_j\gets\min\left(y_j,\frac{B-A-\sum_i z_i+z_j-v}{Ms_j}\right).\tag{6}
$$
Tighten separately on each cell and take the maximum over the surviving cells. Every actual parameter belongs to a cell. If none survives then the supposition is already impossible and a zero ceiling is safe.

First compute all $z_j$ with $y_j=\theta_j$. In subsequent passes apply (5) and (6) in order $j=1,\ldots,r$ and recompute that position's lower bound using the current ceilings, keeping the better value. The new ceilings are conditional on the supposition. The thresholds and original ordering never change. Any pass giving a total strictly above $B$ contradicts the supposition. With negative prices one must finish the first pass in full. No convergence claim is needed.

## 4. Parameters and outcome

If the seven earlier methods fail, use a mesh of denominator 500 in weight and score, trying $T=8,9,8.5,7.75$. Internally `suffix.cpp` stores $100T$ as an integer. The breakpoints for total weight are
$$
 0,\ .50,\ .56,\ .61,\ .66,\ .72,\ .78,\ .86,\ 1 .
$$
In the first interval set $\rho=.300$ for $r<5$ and $.650$ otherwise. In the others use $\rho=.600-4(l-.500)$. Also try shifting every $\rho$ by the same amount $-.250$ or $.250$. A fixed exponent and shift must cover all intervals. In each interval try $\lambda_*$ starting at $\max(0,\rho)$ in steps of $.100$ up to $3.500$, maximizing the entire $A$. The trial limit is 2.5, the precision $.0001$, with up to four passes and up to nine ceiling updates per cell.

The [parameters](lift.json) change 120 original indices in the [previous cover](eighth.json), subdividing seven. The checker reconstructs all endpoints, using $W\ge p^2$ on subdivisions to raise the lower endpoint rounded down to thousandths. Each entry gives the box, mode, comparison index and row coefficients, with 0 for an original vector. Check the domain and quadratic coefficient of each reused comparison, including any extension from a parent. Comparison 7 raises the reserved amount to $.00165$. Entries 633 and 634 use a restricted mean interval. The [nine new or revised comparisons](lift-exact.txt) were checked with the indicated prefix adjustments on 1,974,330 nodes.

The [transcript](lift-suffix.txt) covers 1,815 boxes including 536 direct exclusions. Another 651 require only seven positions. One uses the pair mode and eight positions. The other 627 use both lengths, with 11 of them also allowing an unadjusted pair. This gives $1+627+11=639$ zero-event checks and
$$
 651\cdot8+9+627\cdot17=15876
$$
suffix checks. The new methods supply the strict inequalities for 270 of these checks. This excludes the eight odd sizes from 685 through 699. Parity for a minimum counterexample gives the bound 701. The [third-degree deletion argument](proof-zh.md) gives $2c_3+1\ge701$ and hence $c_3\ge350$.

**Scope.** [EmptyTilt](../formal/Frankl/EmptyTilt.lean) checks identities and bounds for the normalization, moments, entropy, empty row and prices. [ZeroTrace](../formal/Frankl/ZeroTrace.lean) now allows a general empty numerator. [SuffixFeedback](../formal/Frankl/SuffixFeedback.lean) verifies the main implication in (5) and (6) assuming a joint bound for every subset. It also covers dimension and price steps. The combinatorial and entropy proof of that joint bound, upstream inputs and the full passage from the parameters to the contradiction require independent review. A [rational audit](lift-audit.txt) checks the new row corrections separately. See the [verification guide](verification.md#extension-to-701).
