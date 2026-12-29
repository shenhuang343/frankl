# Three-column counts and Frankl-completeness at internal density 39/148

**AI research draft without independent human peer review.** [中文](census-zh.md) · [55 identities](triple-identities.md) · [Lean theorem](../formal/Frankl/TripleDensity.lean) · [Verification scope](verification.md#three-column-counts)

Let $V$ consist of $n\ge2$ marked columns, and let $P$ be a finite family of finite sets, called rows. Write $\langle P\rangle$ for all unions of subfamilies of $P$, including the empty union. The internal density of $B$ on $V$ is $|B\cap 2^V|/2^n$. A union-closed extension $H\supseteq P$ may introduce arbitrarily many new columns, finitely many at a time.

**Theorem 1.** If
$$
 \boxed{\quad 148|\langle P\rangle\cap 2^V|\ge39\cdot2^n,\quad}
$$
then in every finite union-closed extension $H$ some marked column occurs at least $|H\cup\{\varnothing\}|/2$ times. Thus $P$ is Frankl-complete on $V$. If $H$ omits the empty set, some mark has a strict majority.

**Theorem 2.** Internal density of $H$ itself in $[39/148,1/2)$ forces a strict majority on some mark. More generally, suppose its internal density is at least $39/148$ and every mark occurs at most half the time. Then $\varnothing\in H$. Put $F=\{i\in V:\{i\}\in H\}$ and $N=V\setminus F$. Every row of $H$ stays in $H$ on changing the columns in $F$ arbitrarily. The only possible internal families are as follows.

| $\# N$ | $H\cap 2^V$ | Density |
|---|---|---|
| 0 | $2^V$ | 1 |
| 1 | $2^F$ | $1/2$ |
| 2 | $2^F\cup\{N\cup X:X\subseteq F\}$ | $1/2$ |

For instance, on nine marked columns Theorem 1 reduces the sufficient count from [141](sections.md) to 135. Theorem 2 counts all internal rows of the extension. A bound below $1/2$ on the density of just the prescribed unions cannot force a strict majority. One can extend to a full cube with every column tied.

## 1. Counting rows after three deletions

Use constants
$$
 p=\frac{39}{148},\quad K=\frac{3p}{2},\quad C=\frac{67}{148},\quad c=\frac{10}{148}.
$$

We first prove a sufficient condition using only three types of counts. Let $B\subseteq2^V$, $M=2^{n-1}$ and $r(S)=|\{X\in B:X\cap S\ne\varnothing\}|/M$. Assume
$$
 r(\{i\})\ge p,\qquad r(\{i,j\})\ge K,\qquad r(\{i,j,k\})\ge7p/4 \tag{1}
$$
for every choice of distinct indices in each inequality. Union-closure of $B$ is unnecessary. Put
$$
 B_i=\{X\in B:i\in X\},\quad
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},\quad
 x_i=|B_i|/M,\quad u_i=|\Gamma_i|/M.
$$
Combine the original column counts with those of their upward closures to define
$$
 f_i=(2x_i+u_i)/3,\qquad q_i=\min(C,f_i),\qquad w_i=c+q_i. \tag{2}
$$
We show that these positive weights pass the [single-face test](README.md), proving completeness of $B$ on $V$. Multiplying by $444M$ gives positive integer weights.

To deduce Theorem 1, choose an inclusion-minimal $W\subseteq V$ on which the internal density of $\langle P\rangle$ is at least $p$ and $|W|\ge2$. Relabel $W,\langle P\rangle\cap2^W$ as $V,B$. If $n=2,3,4$ the integer row count is at least $2,3,5$ respectively, so the [11/40 theorem](sections.md) applies. For $n\ge5$, deleting any $l=1,2,3$ columns leaves fewer than $pM/2^{l-1}$ rows out of at least $2pM$, proving (1). Apply completeness to $H\cup\{\varnothing\}$, which contains all prescribed unions and has the original column counts. [Lean](../formal/Frankl/TripleDensity.lean)

## 2. How adding one column gives a pairwise inequality

Fix $i$ and put $U=V\setminus\{i\}$. Let $\mathcal A\subseteq2^U$ be any upward-closed family whose members meet every row of $B_i$. Write
$$
 h=1-|\mathcal A|/M,\quad
 \delta_j=\frac{2|\{X\in\mathcal A:j\in X\}|-|\mathcal A|}{M},\quad v_j=h-\delta_j
 \quad(j\in U).
$$
The number of edges entering $\mathcal A$ in direction $j$ is $M\delta_j$, so $0\le\delta_j\le\min(h,1-h)$. Put $s=\sum_{j\in U}\delta_j,\ t=\sum_{j\in U}\delta_j^2,\ z=\sum_{j\in U}w_j\delta_j$. The face test is
$$
 z\ge(c+q_i)(1-h). \tag{3}
$$

Complementation in $V$ embeds $\Gamma_i$ into $2^U\setminus\mathcal A$, so $p\le x_i\le u_i\le h$. Only $Mv_j/2$ available positions contain $j$. Hence at most $Mv_j/2$ rows of $\Gamma_i$ omit $j$. It follows that
$$
 x_j\ge K-v_j/2,\qquad x_j\ge x_i-v_j/2,\qquad u_j\ge u_i-v_j .
$$
The first two follow from $B_i\subseteq\Gamma_i$ and (1). For the third, a row of $\Gamma_i\setminus\Gamma_j$ containing $j$ remains in $\Gamma_i$ after removing $j$, since its witness in $B_i$ omits $j$. The size of the difference is therefore at most twice the number of rows in $\Gamma_i$ missing $j$. [Lean](../formal/Frankl/TripleClosure.lean)

Write $q=q_i$ and $Q=\min(h,C)$, so $q\le Q$. The last display and $C\ge K$ give
$$
 q_j\ge p,\qquad q_j\ge q-2v_j/3,\qquad
 a_j=q_j-K+v_j/2\ge\max(0,q-K-v_j/6). \tag{4}
$$

**Pairwise inequality.** Before capping $f_j$, put $a'_j=f_j-K+v_j/2$. For distinct $j,k\in U$,
$$
 a'_j+a'_k\ge G(q),\qquad G(q)=q-(h+2p)/3. \tag{5}
$$
Indeed, write $b_j=|B_j\setminus B_i|/M$ and $y_k=|\{Y\in\Gamma_k:i\notin Y\}|/M$. Partition the rows meeting $\{i,j,k\}$ by the first column hit in this order. Each $X$ in the third group gives two rows $X,X\cup\{j\}$ of $\Gamma_k$ omitting $i$. The presence of $j$ distinguishes the two images, and deleting $j$ recovers the original row. Thus
$$
 x_i+b_j+y_k/2\ge7p/4.
$$
As $x_j\ge x_i-v_j/2+b_j$ and $u_k\ge x_i-v_k/2+y_k$, we have
$$
 2x_j+u_k+v_j+v_k/2\ge7p/2+x_i.
$$
Add the inequality with $j,k$ interchanged to get $a'_j+a'_k\ge2(x_i-p)/3$. Now $3q\le2x_i+u_i\le2x_i+h$ gives (5). [Double count](../formal/Frankl/TripleRows.lean) · [Pairwise inequality](../formal/Frankl/TripleCensus.lean) · [Column weights](../formal/Frankl/TripleFees.lean)


## 3. Consequences of a failed face test

Write $\phi(x)$ for the minimum number of boundary edges at density $x$, normalized by the size of the cube. For dyadic arguments, $\phi(x)=\phi(1-x)$ and $\phi(x)=x+\phi(2x)/2$ when $x\le1/2$. The [edge estimates](density.md) give $s\ge\phi(h)$ and $s\ge2(1-h)$ when $h\ge2/3$. Since $2(c+p)>c+C$, this suffices for (3) in that range. It remains to consider $p\le h\le2/3$.

Suppose (3) fails. For a direction $j$ let $d=\delta_j,\ v=h-d,\ w=h+d$. The unsubscripted $w$ here denotes the missing fraction in a section. Define
$$
\begin{aligned}
 F&=(c+p)s-(Q+c)(1-h),\\
 D&=F+(Q-p-2v/3)d,\\
 L&=F+(C-p)d,\qquad R=2(C-Q)+5(h-p)/3-d,\\
 T&=(c+K-h/2)s+t/2-(Q+c)(1-h),\\
 A&=T+G(Q)s/2,\\
 B&=T+G(Q)(s-d),\\
 E&=B+(Q-K-v/6)(2d-s).
\end{aligned}\tag{6}
$$
Here $B$ denotes a scalar. Using $p$ everywhere in (4), or using $q-2v/3$ on the chosen direction and $p$ elsewhere, gives $F<0$ and $D<0$ respectively. Raising $q$ to $Q$ only decreases or preserves those bounds since $d\le1-h$. Also $F<0$ implies $s<2(1-h)$.

**Capping.** If some $f_j>C$ has $a_j\le G(q)$, choose this direction. Then $q_j=C$ and the floor $p$ elsewhere give $L<0$. The bound $C-K+v/2\le G(q)\le G(Q)$ gives $R\le0$. In particular $d\ge5(C-p)/3>1/10$. This argument works for any such direction, regardless of its rank.

In the absence of such a column we still have $a_j+a_k\ge G(q)$ after capping, since any capped term alone exceeds $G(q)$ and all terms are nonnegative. We have
$$
 z=(c+K-h/2)s+t/2+\sum_j a_j\delta_j.
$$
There are two cases.

1. Suppose $\sum_j a_j\delta_j\ge G(q)s/2$. Take $d$ maximal. Then $A<0$ since the coefficient when replacing $q$ by $Q$ is $s/2-(1-h)\le0$.
2. Otherwise there is an $a_j<G(q)/2$. All other terms are at least $G(q)-a_j$, hence
$$
 \sum_k a_k\delta_k\ \ge\ G(q)(s-d)+a_j(2d-s),\qquad d=\delta_j .
$$
If $2d\le s$ the right side is at least $G(q)s/2$, a contradiction. Thus $2d>s$, making $d$ maximal. Applying the two lower bounds for $a_j$ in (4) gives $B<0$ and $E<0$ respectively. The coefficients when raising $q$ to $Q$ are $s-d-(1-h)$ and $d-(1-h)$, both nonpositive.

This leaves three possible failures. [Lean derivation](../formal/Frankl/TripleBranches.lean)

| Case | Simultaneous requirements | Direction | Blocks of identities |
|---|---|---|---|
| 1 | $F,D,A<0$ | maximal | A, B |
| 2 | $F,D,B,E<0$ | $2d>s$ | C, D |
| Cap | $L<0,\ R\le0$ | arbitrary | E, F |

## 4. Ruling out all three cases

Split $\mathcal A$ along the chosen direction. The sections have missing fractions $v,w$ and their difference has relative size $2d$. The boundary splits to give
$$
 s\ge d+(\phi(v)+\phi(w))/2.
$$
For a maximal direction, $t\le ds$ and the [moment estimates](density.md) and [Boolean derivative estimate](prices.md) give
$$
\begin{aligned}
 s+2t&\ge 4h(1-h),\\
 s+4t&\ge 4h(1-h)+d,\\
 s+2t&\ge 4h(1-h)+\phi(2d)/4-d+2d^2.
\end{aligned}\tag{7}
$$

**Maximum at most $1/10$.** Here $s\ge(10/3)h(1-h)>2d$, leaving only case 1. For $h\ge1/2$ this gives $F\ge0$ directly. For $h\le1/2$, use the first line of (7) to obtain
$$
 A\ge m s-(Q+c-h)(1-h),\qquad
 m=c+K-h/2+G(Q)/2-1/4.
$$
At $p,C,1/2$ the values of $m$ are $3/37,11/222,2/111$, and those of $(10/3)hm-(Q+c-h)$ are $5/1369,355/49284,13/1332$. The former is affine on each piece and the latter is a concave quadratic on each piece. Thus both are positive, giving $A>0$. [Lean](../formal/Frankl/TripleSmall.lean)

**Chosen direction at least $1/10$.** The [table of identities](triple-identities.md) covers $p\le h\le2/3,\ 1/10\le d\le\min(h,1-h)$ separately for each of the three cases, with 55 cells in total.

* For $A,B,E$ first substitute a lower bound on $t$ from one of the last two lines of (7). Superscripts $V,W$ denote the last and penultimate lines, respectively.
* Substitute the specified affine lower bounds for $\phi(v),\phi(w)$ and, where needed, $\phi(2d)$, and apply the lower bound for $s$. At each substitution the coefficient of the variable being replaced is nonnegative.
* The table gives identities $I=J+c_0$. The left side is a positive combination of the corresponding margins, and the right side is a sum of nonnegative products plus a nonnegative constant. The constant is positive in 51 cells. In the other four, the left side contains at least one term that would be strictly negative on failure. Either way we have a contradiction.

For example, at $h=d=3/8$ one can have $s=5/8,\ t=11/64$ with nonzero directions $3/8,1/8,1/8$. This gives $B=0$ in C4. It is important to allow equality in the bound. This numerical equality leaves open the question of optimality for the original family.

This proves (3) for all faces and cuts, completing Theorem 1. [Lean partition](../formal/Frankl/TripleRegions.lean) · [Assembly](../formal/Frankl/TripleCompare.lean) · [Independent rational check](check_triples.py)

## 5. Strict majority and classification

Suppose every mark occurs at most half the time. If the internal density is at least $p$, Theorem 1 implies $\varnothing\in H$. If the density is also below $1/2$, then since $p>1/4$ the [short-row deletion argument](atoms.md) gives $W\subseteq V$ of size at least three with at least the same density, where $H\cap2^W$ is non-FC on $W$. This contradicts Theorem 1. Thus the density is at least $1/2$ and the [earlier classification](equality.md) gives the rest of Theorem 2. The Lean proof works also in a fixed finite ambient type, using the [quantitative bound for minimal nonempty rows](../formal/Frankl/StrictAtoms.lean) directly to rule out the residual case. [Lean classification](../formal/Frankl/TripleEquality.lean)
