# The quarter threshold for Frankl-completeness

**AI research draft without independent human peer review.** [中文证明](quarter-zh.md) · [Lean theorem](../formal/Frankl/FourthDensity.lean) · [Equality](../formal/Frankl/FourthEquality.lean) · [Endpoint](../formal/Frankl/FourthFree.lean) · [Exact check](check_quarter.py) · [Scope](verification.md#quarter-threshold)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-quarter.html) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1) · [PDF](../docs/fc-quarter-v1.pdf)

> [Update](endpoint.md). The analytic argument now covers equality from five marks onward, with at most four marks left after removing free coordinates. The seven-mark part below is used in the combined proof.

Let $V$ be a set of $n$ marked columns and $P$ any finite family of finite sets, called rows. Write $\langle P\rangle$ for all unions of subfamilies of $P$, including the empty union. The **internal density** of a family $B$ is $\rho_V(B)=|B\cap 2^V|/2^n$. A row meeting an outside column contributes nothing here.

**Theorem 1.** Suppose that $n\ge2$ and $\rho_V(\langle P\rangle)>1/4$, or that $n\ge7$ and $\rho_V(\langle P\rangle)\ge1/4$. Then every finite union-closed family $H\supseteq P$ satisfies
$$
 \boxed{\quad \exists i\in V,\qquad 2|\{X\in H:i\in X\}|
         \ \ge\ |H\cup\{\varnothing\}|.\quad} \tag{1}
$$
In particular $P$ is Frankl-complete (FC) on $V$. Extensions may introduce any finite number of new columns. If the empty set is absent the majority is strict. The test can be applied on **any** subset of the marks, or using just the given rows. For nine marks the sufficient number of internal unions drops from [135](census.md) to **128**.

**Theorem 2.** If $n\ge2$ and every mark occurs in at most half the rows of a union-closed $H$, then
$$
 \rho_V(H)\in [0,1/4]\cup\{1/2,1\}.
$$
At or above $1/4$, the family contains the empty row. All but at most six marks vary freely in every fibre. Above $1/4$ there are at most two exceptions, described in Section 8. The open interval $(1/4,1/2)$ therefore forces a strict majority. Here it is important to count the internal rows of $H$ itself. A full cube can extend prescribed rows and tie every column.

The strict bound in Theorem 1 is sharp across all dimensions. The [explicit obstructions](../formal/Frankl/FourthSharp.lean) at equality on two, three and four marks are
$$
 \{\varnothing\},\qquad
 \{\varnothing,123\},\qquad
 \{\varnothing,123,124,1234\}.
$$
Digits list the members of a row. The [restricted test](../formal/Frankl/MorrisTests.lean) scores are all negative with potentials $(1,1)$, $(1,1,1)$ and $(4,4,3,3)$ respectively. This disproves completeness on these marks. An example on three marks can also be seen directly. Add three tags. With no tags use $\varnothing,123$. With tag $j$ alone take the four subsets of $123$ missing $j$, together with $123$. With two or more tags use the entire cube on $123$. This gives a union-closed extension of 49 rows with each mark in 24.

For five and six marks the separate [finite verification](verification.md#internal-density) gives maxima 7 and 14 among non-FC systems. Thus it too permits equality in Theorem 1 in these dimensions. The Lean theorem here uses the strict bound for five and six. The general union-closed sets conjecture remains open in this work.

## 1. Reduction and the weights

We prove a local assertion for $B\subseteq 2^V$ with $n\ge7$, assuming
$$
 |B|\ge 2^{n-2},\qquad |B\cap 2^W|\le 2^{|W|-2}
 \quad(W\subsetneq V,\ |W|\ge2). \tag{2}
$$
Only deletions of one through five columns are used. Union-closure of $B$ is unnecessary.

To deduce the strict version, choose an inclusion-minimal ground of at least two marks on which the internal density exceeds $1/4$. Keep only the rows internal to this ground. For sizes $2,3,4,5,6$, integrality gives at least $2,3,5,9,17$ rows respectively. These suffice by the [39/148 theorem](census.md). Otherwise (2) applies. At equality for $n\ge7$, either some smaller ground passes the strict test or (2) applies directly. Use this reasoning on $\langle P\rangle$ and the extension $H\cup\{\varnothing\}$ to obtain (1).

Set $M=2^{n-1}$ and, for each $i\in V$, put
$$
 B_i=\{X\in B:i\in X\},\quad
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},\quad
 x_i=|B_i|/M,\quad u_i=|\Gamma_i|/M.
$$
The weights are
$$
 q_i=\min(1,x_i+u_i).
$$
They lie in $[1/2,1]$ since $u_i\ge x_i\ge1/4$ by deleting $i$. Multiplication by $M$ makes them integers.

Fix $i$, let $U=V\setminus\{i\}$ and write $[C]=|C|/M$ for families on $U$. In the [single-face criterion](README.md#2-the-networks-and-their-cuts), take any increasing $\mathcal A\subseteq 2^U$ whose rows meet every member of $B_i$. Define
$$
 D=\{X\subseteq U:U\setminus X\notin\mathcal A\},\quad
 h=[D],\quad d_k=[D_k]-[D_{\bar k}],\quad
 s=\sum_{k\in U}d_k,\quad T=\sum_{k\in U}d_k^2 .
$$
A subscript $k$ selects rows containing $k$ and $\bar k$ selects those omitting it. The family $D$ is increasing. The $d_k$ are nonnegative and equal the normalized column imbalances of $\mathcal A$. They count the edges entering $D$ in each direction, divided by $M$. It suffices to show
$$
 \sum_{k\in U}d_k q_k\ \ge\ q_i(1-h). \tag{3}
$$
[Weights](../formal/Frankl/FourthHalf.lean) · [Cuts](../formal/Frankl/FourthFaces.lean) · [Passing to smaller grounds](../formal/Frankl/FourthDensity.lean)

## 2. Selecting half a face

Write $X+i=X\cup\{i\}$ and $R_i=\{X\subseteq U:X+i\in\Gamma_i\}$. Then $R_i\subseteq D$ by the hitting property of $\mathcal A$. Choose $\xi$ from the rows of $B_i$ with $i$ suppressed, and $\eta$ from the rows of $B$ omitting $i$, with
$$
 x=[\xi]=\min(x_i,1/2),\qquad z=[\eta]=1/2-x.
$$
This is possible by (2). In particular $\xi\subseteq R_i\subseteq D$. Use the parameters
$$
 m=h-x,\quad l=h-u_i,\quad R=1/4-z,\quad
 N=\max(0,2h-1-m-l).
$$
Thus $0\le l\le m\le h-1/4$, $z=1/2-h+m$, and $R=h-m-1/4$. We have
$q_i\le 2h-m-l-N=\min(1,x+u_i)$, including when $x_i>1/2$.

For $k\in U$ set
$$
 Y_k=\{X\subseteq U:\exists Z\in\eta_k,\ Z\subseteq X\},\qquad
 G_k=\{X\in D:X+i\in\Gamma_k\}.
$$
Both are increasing families of rows containing $k$. Define
$$
 L_k=z-[\eta_k]-[Y_k],\quad
 B'_k=L_k-[Y_k\setminus D],\quad
 \mu_k=d_k+[\xi_{\bar k}]-[G_k].
$$
The rows counted in $x_k$ include $\eta_k$ and the lifts of $\xi_k$. Those counted in $u_k$ include $Y_k$ and the lifts of the disjoint families $Y_k\setminus D,G_k$. Consequently
$$
 x_k+u_k\ge1/2+d_k-B'_k-\mu_k. \tag{4}
$$
The rows of $R_i$ have a useful deletion property. If $X\in R_i\setminus G_k$, every witness in $B_i$ for $X+i\in\Gamma_i$ misses $k$, so $X\setminus\{k\}\in R_i$.

[Selecting the rows](../formal/Frankl/FourthHalf.lean) · [Deletion](../formal/Frankl/FourthLift.lean) · [Disjoint counts](../formal/Frankl/FourthCount.lean)

## 3. Subset estimates from the lower face

For $S\subseteq U$ of size $1\le r\le4$ we claim
$$
 L_k\le z,\qquad
 (2^r-1)\sum_{k\in S} L_k\le rR . \tag{5}
$$
Let $a_b$ count rows of $\eta$ meeting $S$ in $b$ points, and let $c_b$ count pairs $(k,X)$ with $k\in S$, $X\in Y_k$ and $|X\cap S|=b$. Then $b a_b\le c_b$. For $1\le b<r$ we have $(r-b)c_b\le b c_{b+1}$. Indeed add any missing point of $S$. A resulting pair has at most $b$ possible predecessors since the distinguished $k$ cannot be removed.

These relations give
$$
 r2^r\sum_{b=1}^r a_b\le(2^r-1)\sum_{b=1}^r(b a_b+c_b).
$$
To verify this, move the $b a_b$ terms to the left. Their remaining coefficients $r2^r-(2^r-1)b$ are positive, so replace $a_b$ by $c_b/b$. Now $c_b/(b\binom rb)$ is nondecreasing. The required inequality becomes
$\sum_{b=1}^r [r2^r-2(2^r-1)b]\binom rb\, c_b/(b\binom rb)\le0$.
The bracket decreases with $b$, and its binomially weighted sum over $1,\ldots,r$ is zero. The finite Lean proof handles the four values directly.

Here $\sum b a_b=\sum_{k\in S}|\eta_k|$, $\sum c_b=\sum_{k\in S}|Y_k|$ and $2^r a_0/M\le1/4$ by deleting $\{i\}\cup S$. Rearranging gives (5).

Fix $j\in U$ and any $t\le L_j$. For $S\subseteq U\setminus\{j\}$ of size $1\le r\le3$ we also have
$$
 (2^r-1)\sum_{k\in S}\left(B'_k-\left((h-d_j)/2-t\right)\right)
 \le r(R-t). \tag{6}
$$
Restrict $\eta,Y_k$ to rows missing $j$, keeping the denominator $M$. Denote their masses by $\alpha,y'_k$, with $b'_k=[(\eta_{\bar j})_k]$ and $L'_k=\alpha-b'_k-y'_k$. We have $2\alpha\ge z+L_j$ since $[Y_j]\ge[\eta_j]$. In the smaller cube the same layer count gives $(2^r-1)\sum L'_k\le r(1/8-\alpha)$.

Adding $j$ to the restricted rows gives $[Y_k]\ge2y'_k$. At least $y'_k-(h-d_j)/2$ lies outside $D$. As $b'_k\le y'_k$,
$$
 B'_k\le z-b'_k-3y'_k+(h-d_j)/2
 \le 2L'_k-t+(h-d_j)/2 .
$$
Summing proves (6) because $1/4-2\alpha\le R-t$.

[Layers](../formal/Frankl/FourthLayers.lean) · [Small subsets](../formal/Frankl/FourthSmallSets.lean) · [Restriction](../formal/Frankl/FourthRestriction.lean) · [Normalization](../formal/Frankl/FourthLowerRows.lean)

## 4. Simultaneous upper-face bounds

For **every** $S\subseteq U$,
$$
 \sum_{k\in S}(\mu_k-l)\le m-l. \tag{7}
$$
Indeed $\mu_k=[D_k\setminus G_k]-[(D\setminus\xi)_{\bar k}]$. The part of the first term outside $R_i$ costs at most $l$. For a remaining row $X\in (R_i)_k\setminus G_k$, delete $k$. This maps injectively into $R_i$. If the result misses $\xi$, charge it to the negative term. Otherwise charge $X$ itself to $R_i\setminus\xi$. This last charge can occur at most once per row. If $X\setminus\{k\}\in\xi$, every other $b\in X$ has a witness for $X\in G_b$. The available mass is $[R_i\setminus\xi]=m-l$.

In particular $\mu_j\le m$. Also
$$
 -1/2\le\mu_j\le l+[\xi_{\bar j}]\le l+(h-d_j)/2. \tag{8}
$$
For the upper bound, all rows of $R_i$ outside $G_j$ lie in $D_{\bar j}$ or its copy with $j$ added, so $u_i\le [G_j]+h-d_j$. The lower bound follows from the difference of masses in the proof of (7).

For distinct $j,k$, write $b=[\xi_{\bar j}]$ and $v=[D_{\bar j\bar k}]$. Looking at the four cells of the two columns gives
$$
 d_j+d_k=2([D_{jk}]-v)\le 1/2-2v .
$$
Adding $j$ to the rows of $\xi$ missing $j$ and containing $k$ gives $[G_k]\ge2(b-v)$. Interchanging the two columns gives $[\xi_{\bar k}]\le v+[G_j]/2$. Hence
$$
 \mu_k\le d_k+3v+d_j/2-3b/2-\mu_j/2 .
$$
Substitute $b\ge\mu_j-l$ and the estimate on $v$ to get
$$
 2\mu_j+\mu_k\le 3/4-d_j-d_k/2+3l/2. \tag{9}
$$
[Disjoint charges](../formal/Frankl/FourthExcess.lean) · [Individual and pair bounds](../formal/Frankl/FourthUpper.lean)

## 5. A bound from reflection

Choose $j$ with $d=d_j=\max_k d_k$. Put $e=\min(d,1/2-d)$, $y=s-d$, $V_h=h(1-h)$ and
$$
 W=s/2+T-2V_h .
$$
Every other $d_k$ is at most $e$. Write $\phi$ for the minimum normalized edge boundary at a dyadic density. We use the [binary edge profile](density.md) and the [Boolean derivative bound](prices.md) in the form
$$
 s\ge\phi(h),\qquad s\ge d+\tfrac12(\phi(h-d)+\phi(h+d)),\qquad
 W\ge\max(0,\phi(2d)/8-d/2+d^2). \tag{10}
$$
The second inequality comes from the two sections at $j$ with densities $h-d,h+d$. Of course $d^2\le T\le ds$. We additionally use
$$
 \boxed{\quad 4W\ge s-3V_h+d^2.\quad} \tag{11}
$$

Here is a proof on the uniform cube. For $f=1_D$ expand in the orthonormal products of the signs $2X_k-1$. Let $\widehat f(S)$ be the coefficients. Parseval gives $\sum_{S\ne\varnothing}\widehat f(S)^2=V_h$, and $T$ is the sum on level one. Squaring the difference along each edge gives $s=2\sum |S|\widehat f(S)^2$. Thus $W$ counts level $b\ge3$ with weight $b-2$, and $W\ge O-T$, where
$$
 O=\sum_{|S|\ {\rm odd}}\widehat f(S)^2
   =\tfrac12\big(h-\mathbb E[f(X)f(U\setminus X)]\big).
$$
On opposite sections at $j$, one factor is increasing and the reflected factor is decreasing. Their product expectation is at most the product of their expectations, $(h-d)(h+d)$. To see this, induct on the remaining coordinates. If the two original increasing functions have lower and upper section means $a_0\le a_1$ and $b_0\le b_1$, the induction gives an upper bound $(a_0b_1+a_1b_0)/2$. The product of their means exceeds that by $(a_1-a_0)(b_1-b_0)/4$. It follows that $2O\ge V_h+d^2$, proving (11). Lean proves the energy comparison by direct section induction.

[Reflection](../formal/Frankl/FourthReflection.lean) · [Correlation](../formal/Frankl/FourthHarris.lean) · [All normalized bounds](../formal/Frankl/FourthGeometry.lean)

## 6. Capping a column weight

Suppose (3) fails. The bounds $q_k\ge1/2$ and $q_i\le\min(1,2h)$ give $s<2(1-h)$ and $s<4V_h$. The edge profile satisfies $\phi(v)=\phi(1-v)$, $\phi(v)\ge2v$ up to $1/3$, $\phi(v)\ge1-v$ on $[1/3,1/2]$, and $\phi(v)\ge1/2$ on $[1/6,5/6]$. It follows that
$$
 1/4\le h\le2/3,\quad 1/2\le s,\quad 0\le N\le1/3,\quad y\ge e.
$$
For $d\le1/3$ we have $s\ge2d$. This is immediate up to $d=1/4$. Otherwise $h-d$ and $1-h-d$ sum to $1-2d\le1/2$. If each is at most $1/3$, their profile sum is at least $2(1-2d)\ge2d$. If one is larger, its profile alone is at least $2d$. Use (10).

For $d\ge1/3$ both arguments are at most $1/3$, giving $s+d\ge1$. Here $q_j=1$ would give a bill of at least $(s+d)/2\ge1/2\ge2h(1-h)$, so $q_j<1$.

Define two contributions $A_k,U_k$ as follows. When $q_k<1$ set
$$
 U_k=\mu_k,\qquad A_j=\min(L_j,d-\mu_j)\ \ (k=j),\qquad
 A_k=\min(B'_k,d_k-\mu_k)\ \ (k\ne j).
$$
The distinction at the largest direction is useful. We need the stronger reduction $B'_k$ only away from $j$. Using $L_j$ at $j$ makes the bound $A_j\ge-1/2$ follow from $[Y_j]\le1/2$ and $\mu_j\le m\le5/12$.

When $q_k=1$, set
$$
 (A_k,U_k)=
 \begin{cases}
 (d_k-1/2,0) & d<1/3,\\
 (d_k-3/8,-1/8) & d\ge1/3 .
 \end{cases}
$$
In every case $q_k\ge1/2+d_k-A_k-U_k$ by (4) and the floor on $q_k$. Write $t=A_j$, $u=U_j$, $H_A=\sum d_k A_k$, $J=\sum d_k U_k$. We obtain
$$
 -1/2\le t\le\min(z,R),\quad -1/2\le u\le\min(m,l+(h-d)/2),\quad t+u\le d.
$$
Failure of (3) implies
$$
 W+(1-h)(m+l+N)< H_A+J . \tag{12}
$$

The bounds carry over to these modified contributions.

* Equation (7) holds for $U_k$, since a capped contribution has $U_k-l\le0$.
* Equation (5) holds for $A_k$. For uncapped columns use $A_k\le L_k$. Each capped term is at most $-1/6$. A group of one, two or three uncapped terms sums to at most $1/6$ by (5) and $z+R=1/4$. Hence a group of size at most four with a capped term has nonpositive sum.
* For $d\ge1/3$, (9) holds for $U_j,U_k$. A capped $k\ne j$ needs
  $3/4-d-d_k/2-2u+3l/2\ge-1/8$. Its left side is at least $5/8+d/4-5h/4$ using $d_k\le1/2-d$ and half a copy of $u\le h-1/4$ plus three halves of $u\le l+(h-d)/2$. Now use the bounds on $d,h$.
* For $d\ge1/3$ we have $t\le L_j$, and (6) holds with $A_k$ in place of $B'_k$. Each capped $k$ has $A_k\le1/8-d\le(h-d)/2-R$ because $R\le\min(1/4,h-1/4)$. Thus its shifted term in (6) is at most $-(R-t)$. At most two uncapped terms remain, with shifted sum at most $R-t$ by (6).

[Edge cases](../formal/Frankl/FourthBounds.lean) · [Cap rule](../formal/Frankl/FourthCap.lean) · [Subset bounds after capping](../formal/Frankl/FourthCapSums.lean)

## 7. A finite comparison in ten variables

For weights in $[0,e]$ with sum $b_0\in[ke,(k+1)e]$, assume the sum of any $k$ or $k+1$ entries of a vector is at most $C_k$ or $C_{k+1}$ respectively. Then the weighted sum is at most
$$
 ((k+1)e-b_0)C_k+(b_0-ke)C_{k+1}.
$$
Indeed take a set of the $k$ largest values with sum $C$ and let $p$ be the next largest. Subtract $p$ from all entries, discard nonpositive terms, and use the upper bound $e$ on each weight. Restoring the constant gives $eC+(b_0-ke)p$. Use $C\le C_k$ and $C+p\le C_{k+1}$. If only $b_0\ge ke$ is known, $p\le C/k$ gives $b_0 C_k/k$.

First use (7) on the positive excesses over $l$ with $d_j$ reduced to $e$, then restore its true value. For $d\ge1/3$ also sum (9) on the remaining directions. We get
$$
 J\le J_m=(d-e)u+yl+em,\qquad
 J\le J_q=du+y(3/4-d-2u+3l/2)-(T-d^2)/2\quad(d\ge1/3).
$$

Take $k=1$ if $e\le y\le2e$, $k=2$ if $2e\le y\le3e$, and $k=3$ if $3e\le y$. Overlaps are harmless. Put $a=\min(z,R/(2^{k+1}-1))$. For $k<3$ also set
$b=\min(z,R/(2^{k+2}-1))$, $f=(k+1)e-y$, $g=y-ke$.
With the top weight reduced to $e$, apply the weighted sum rule to (5) at total weight $y+e$. For $d\ge1/3$ also apply it to (6) on the remaining directions with total weight $y$. The results are
$$
 \begin{aligned}
 H_A&\le H_r=(d-e)t+
 \begin{cases}
 (k+1)fa+(k+2)gb&k<3,\\
 (y+e)a&k=3,
 \end{cases}\\
 H_A&\le H_c=dt+y((h-d)/2-t)+(R-t)
 \begin{cases}
 kf/(2^k-1)+(k+1)g/(2^{k+1}-1)&k<3,\\
 y/7&k=3
 \end{cases}
 \quad(d\ge1/3).
 \end{aligned}
$$

Here is the remaining algebraic check. There are ten variables $h,d,s,m,l,N,t,u,a,b$. Each available margin
$$
 L+(1-h)(m+l+N)-H_\alpha-J_\beta
 \qquad(\alpha\in\{r,c\},\ \beta\in\{m,q\})
$$
must be strictly negative by (12). Here $L$ is any of
$$
 0,\quad (s-3V_h+d^2)/4,\quad s/2+d^2-2V_h,\quad
 \lambda(2d)/8-d/2+d^2,
$$
where $\lambda$ is a valid affine lower bound for $\phi$. In $J_q$ substitute $T=L+2V_h-s/2$. This enlarges $J_q$ because $L\le W$. Also $4V_h-s$ and $s/2+ds-2V_h-L$ are nonnegative.

The [rational certificate](quarter.json) gives **142 identities**. Its roots split $d$ at $1/4,1/3$, then use the three choices of $k$. The final large-$d$, $k=3$ case splits once more at $s=3/4$. A node tests one of $h,d,h-d,h+d$ against a rational number with both weak inequalities included. At a leaf the following is a polynomial identity with positive integer coefficients on the indicated terms
$$
 \sum a_i\,\text{margin}_i-\sum b_j P_j P'_j-\sum c_k Q_k=C,\qquad C\ge0.
$$
The $P_j,P'_j$ are nonnegative affine slacks from the above bounds and affine profile lines at $h,h-d,h+d$. The $Q_k$ are the nonnegative quadratics just given. There is a margin term or $C>0$, so the identity contradicts failure. Of 142 constants, 29 are zero. All 17 leaves without margins have positive constants.

[The checker](check_quarter.py) reconstructs the extrema in each closed polygon from intersections of its bounding lines. The lower profile uses eight iterations of $\phi(v)=v+\phi(2v)/2$ after reflecting to $v\le1/2$, then the lower bound $\min(2v,1-v)$. This piecewise affine function has breakpoints on the grid of step $1/1536$. Checking every intervening grid point and the two endpoints suffices for each line. The checker compares polynomial coefficients exactly, with no optimizer.

The Lean proof separately derives the slacks, checks the cases and all identities, and proves (3). No data file is read by Lean.

[Sorting](../formal/Frankl/FourthSorting.lean) · [Regular bound](../formal/Frankl/FourthRegular.lean) · [Additional bound](../formal/Frankl/FourthExtra.lean) · [Slacks](../formal/Frankl/FourthMargins.lean) · [Ten ranges](../formal/Frankl/FourthZones.lean) · [Counting hypotheses](../formal/Frankl/FourthFrame.lean)

## 8. Strict majorities and free columns

Assume all marked columns in $H$ occur at most half the time. If $\rho_V(H)\ge1/4$, the empty row must be present. Otherwise inserting it raises the density strictly above $1/4$ without raising any column count, contradicting (1).

Delete all marks covered by singletons and pairs internal to $H$, leaving $W$. By the [short-row argument](atoms.md), deletion of any such row preserves membership, so the internal density on $W$ is at least the original one. Each row supported on $W$ can account for at most $2^{n-|W|}$ original internal rows. If the density on $V$ lies in $(1/4,1/2)$ then $|W|\ge3$. Indeed if no nonempty row survived, the original internal family would consist of unions of disjoint singleton and pair blocks and have a power of two as its size. A surviving nonempty row has size at least three.

The argument of Section 1 on $W$ now provides a set of marks with a face certificate and no nonempty internal row of size below three. The [strict inequality for minimal rows](atoms.md#1-a-quantitative-strict-inequality) makes the weighted sum of imbalances strictly positive, a contradiction. The same argument applies to a clean ground of size at least seven at equality. For density at least $1/2$, the [classification](equality.md) already gives density $1/2$ or $1$.

More explicitly let $F=\{i\in V:\{i\}\in H\}$. For every $X\in H$ and $Y\subseteq F$ we have $(X\setminus F)\cup Y\in H$. Above $1/4$, the residual ground $V\setminus F$ is empty, one absent mark, or two marks forming a pair. The internal rows consist of arbitrary subsets of $F$, also with the entire pair optionally adjoined in the last case.

At equality remove just $F$. If the remaining ground contains a pair, delete that pair. The internal density increases strictly because the fibre over the empty row lacks both singletons. Now at most two marks remain by the preceding classification. If there is no pair, the clean-ground argument gives at most six marks. This proves Theorem 2. Two disjoint pairs and all their unions attain density $1/4$ with all columns tied.

[Gap](../formal/Frankl/FourthEquality.lean) · [Deleting a pair](../formal/Frankl/FourthFree.lean) · [Independent checks](verification.md#quarter-threshold)
