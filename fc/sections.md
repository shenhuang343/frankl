# Internal density 11/40 forces Frankl-completeness

**AI research draft without independent human peer review.** [中文证明](sections-zh.md) · [Exact identities](section-identities.md) · [Strict majority with prescribed internal rows](atoms.md) · [Lean](../formal/Frankl/ElevenFortieths.lean) · [Checks](verification.md#section-bounds)

Let $V$ be a set of $n\ge2$ marked columns and $P$ a finite family of finite sets. Call the sets rows and write $\langle P\rangle$ for all unions of subfamilies of $P$, including the empty union. An extension is any finite union-closed family $H$ containing $P$. It may use arbitrarily many other columns. We count a row as internal only if it is a subset of $V$.

**Theorem 1.** If
$$
 \boxed{\quad 40|\langle P\rangle\cap 2^V|\ge11\cdot2^n,\quad}
$$
then in every extension some $i\in V$ occurs at least $|H\cup\{\varnothing\}|/2$ times. In particular $P$ is Frankl-complete on $V$. If $\varnothing\notin H$ the majority is strict.

**Theorem 2.** Suppose the internal density of the extension itself is at least $11/40$ and every marked column occurs in at most half the rows of $H$. Then $\varnothing\in H$. Put $F=\{i\in V:\{i\}\in H\}$ and $N=V\setminus F$. The only possibilities for the internal family are

| $N$ | $H\cap2^V$ | Density |
|---|---|---|
| Empty | $2^V$ | $1$ |
| One column | $2^F$ | $1/2$ |
| Two columns | $2^F\cup\{Y\cup N:Y\subseteq F\}$ | $1/2$ |

Every row of $H$ admits arbitrary changes on $F$. In particular, **density in $[11/40,1/2)$ forces a strict majority on a marked column**. This extends the [classification starting at $5/18$](equality.md). A family with 141 internal rows on nine marked columns already satisfies the new threshold. The former bound required 143 rows.

## 1. Column and pair counts

Here is the sufficient condition behind Theorem 1. For $P\subseteq2^V$ write $M=2^{n-1}$, let $r_i$ count the rows containing $i$ and let $r_{ij}$ count the rows meeting $\{i,j\}$. If
$$
  x_i=r_i/M\ge11/40,\qquad r_{ij}/M\ge33/80 \quad (i\ne j), \tag{1}
$$
the following weights pass the [single-face test](README.md).
$$
 q_i=Q(x_i),\qquad Q(x)=\min\{360,\max\{114+560x,-36+960x\}\}. \tag{2}
$$
Thus the average of the column counts with these positive weights is at least half the size of every extension. Multiplication by $M$ gives integer weights. [Lean](../formal/Frankl/SectionFaces.lean)

To deduce Theorem 1, take an inclusion-minimal $W\subseteq V$ of size at least two satisfying the density hypothesis with $W$ in place of $V$. Relabel $W$ and $\langle P\rangle\cap 2^W$ as $V,P$. For $n=2,3$ there must be a singleton or pair. A singleton gives an injection by adding its column. A pair gives an injection from rows missing both columns to rows containing both. In either case one of the columns occurs at least half the time.

For $n\ge4$, there are at least $11M/20$ internal rows. Deleting one column leaves fewer than $11M/40$ rows, and deleting two leaves fewer than $11M/80$. Taking differences gives (1). Apply the result to $H\cup\{\varnothing\}$, which contains all the unions. This does not change any column count.

## 2. A cut and its two sections

Fix $i$ and let $U=V\setminus\{i\}$. Take any increasing $A\subseteq 2^U$ whose members meet every row of $P$ through $i$. Set
$$
\begin{aligned}
 h&=1-|A|/M, & \delta_j&=(2|\{X\in A:j\in X\}|-|A|)/M,\\
 s&=\sum_{j\in U}\delta_j, & t&=\sum_{j\in U}\delta_j^2,\\
 d&=\max_{j\in U}\delta_j, & z&=\sum_{j\in U} q_j\delta_j .
\end{aligned}
$$
The number $\delta_j$ is the number of edges entering $A$ in direction $j$ divided by $M$. The test requires $z\ge q_i(1-h)$. We prove the stronger comparison with $Q(h)$.

The complements in $V$ of the $r_i$ rows through $i$ lie outside $A$, so $x_i\le h$. Of these complements, $r_{ij}-r_j$ contain $j$, and there is room for only $M(h-\delta_j)/2$ such points. Thus $x_j\ge33/80-(h-\delta_j)/2$. By (2) we have
$$
 q_j\ge268,\qquad q_j\ge345-280h+280\delta_j,\qquad
 q_j\ge360-480h+480\delta_j .
$$
For the capped weight use $\delta_j\le h$. Write $v=h-d,\ w=h+d$. Applying the middle estimate everywhere, then switching to the last estimate in a maximizing direction, gives the first two inequalities below. The other two use the floor for all but one direction or for every direction.
$$
\begin{aligned}
 z&\ge (345-280h)s+280t,\\
 z&\ge (345-280h)s+280t+(15-200v)d,\\
 z&\ge 268s+(92-480v)d,\\
 z&\ge 268s .
\end{aligned}\tag{3}
$$
[Lean summation](../formal/Frankl/SectionSum.lean)

Denote the binary edge profile by $\phi$. It is the least boundary edge count at a given density divided by the size of the cube. At dyadic arguments it satisfies $\phi(x)=\phi(1-x)$ and $\phi(x)=x+\phi(2x)/2$ for $x\le1/2$. We use the [elementary bounds](density.md#4-edge-profile-and-the-two-targets) derived from this recursion.

Split $A$ along a direction attaining $d$. The sections have missing proportions $v,w$. Write $a,b$ for their boundary counts divided by the size of a section. Write $y$ for the boundary count of the set where the two sections differ, with the same normalization. The [two moment estimates](density.md) and the [Boolean derivative estimate](prices.md) give
$$
\begin{aligned}
 &0\le d\le\min(h,1-h),\quad t\le ds,\quad s\ge\phi(h),\\
 &s=d+(a+b)/2,\quad a\ge\phi(v),\quad b\ge\phi(w),\quad y\ge\phi(2d),\\
 &4h(1-h)+d\le s+4t,\qquad
 4h(1-h)+y/4-d+2d^2\le s+2t .
\end{aligned}\tag{4}
$$

## 3. Restricting a direction inside a section

The maximum $e$ of the normalized directional boundaries in the section with missing proportion $w$ satisfies $e\le2d$. Indeed, outside the splitting direction each $\delta_j$ is the mean of the two nonnegative section values. This extra condition yields the following bounds.

| Range of $w$ | Range of $d$ | Lower bound on $b$ |
|---|---|---|
| $[13/32,19/32]$ | $d\le3/16$ | $45/64$ |
| $[11/24,13/24]$ | $d\le5/24$ | $2/3$ |
| $[11/24,13/24]$ | $d\ge5/24$ | $3/2-4d$ |

A zero-dimensional section has $w=0$ or $1$, so the table is vacuous there.

First suppose $13/32\le w\le19/32$ and $e\le3/8$. When $e\le1/6$, applying $4w(1-w)\le b+2eb$ inside the section gives $b\ge3w(1-w)>45/64$. For $1/6\le e\le3/8$ put $x=\min(w,1-w)$, $u=x-e$, $l=1-x-e$. Splitting once more and reflecting the profile where needed gives
$$
 1/32\le u\le1/3,\quad u\le l\le41/96,\quad
 b\ge e+(\phi(u)+\phi(l))/2 .
$$
* If $u\ge1/12$, use $\phi(u)\ge u+1/4$ and $\phi(l)\ge l+3/16$. The latter follows from $\phi(l)\ge l+1/4$ up to $5/12$ and $\phi(l)\ge5/8$ thereafter in this range.
* If $u\le1/12$ and $l\le1/6$, use $3u,3l$ and $e\le3/8$.
* Otherwise $u\le1/12$ and $l\ge1/6$. Use $\phi(l)\ge1/2$ and $\phi(u)\ge2u+3/32$. For the latter double once. Below $2u=1/12$ use $\phi(2u)\ge8u$, and above it use $\phi(2u)\ge2u+1/4$.

Each case gives $b\ge45/64$. Finally when $11/24\le w\le13/24$ and $e\ge3/8$, both $w-e$ and $1-w-e$ are at most $1/6$. Using $3x$ at these arguments gives $b\ge3/2-2e\ge3/2-4d$. Combining the cases proves the table. [Lean section proof](../formal/Frankl/SectionGap.lean)

## 4. The weighted inequality

When $h\ge2/3$, $s\ge\phi(1-h)\ge2(1-h)$ suffices by the last line of (3), strictly if $h<1$. In the rest of the proof take
$$
 11/40\le h\le2/3,\quad q=Q(h),\quad r=q-560h .
$$
Each of the following four quantities is a lower bound for $z-q(1-h)$.
$$
\begin{aligned}
 A_0 &= (205-280h)s+35y-140d+280d^2-r(1-h),\\
 B_0 &= A_0+(15-200v)d,\\
 C_0 &=268s+(92-480v)d-q(1-h),\\
 D_0 &=(275-280h)s+70d+(15-200v)d-(q-280h)(1-h).
\end{aligned}\tag{5}
$$
Indeed, substitute the last inequality in (4) for $2t$ in the first two lines of (3). Line three gives $C_0$ directly. For $D_0$ substitute the bound for $4t$ in line two. All coefficients of $s,y$ in (5) are nonnegative in our range.

**Small directions.** If $d\le1/6$, then $y\ge4d$, so $(1/2+d)s\ge2h(1-h)+d^2$ by (4). Writing $\beta=2h(205-280h)-r/2$ gives
$$
 (1/2+d) A_0 \ \ge\ (1-h)(\beta-rd)+(345-280h+280d)d^2 .
$$
For $h\le3/8$, $r=114$, $\beta\ge12$ by concavity, and $345-280h+280d\ge360(1-h)$. Now $12-114d+360d^2>0$.

For $h\ge3/8$, $r\le129$ and $\beta\ge747/80$ by concavity on each side of $33/80$ and evaluation at the three endpoints. Also $345-280h+280d\ge(1-h)(384+448d)$. Finish with
$$
 747/80-129d+(384+448d)d^2
 =448d(d-1/8)^2+(124d-17)^2/31+747/80-289/31>0 .
$$
Thus $A_0>0$ in both ranges. [Lean](../formal/Frankl/SectionWeights.lean)

**Larger directions.** For $1/6\le d\le\min(h,1-h)$ the [table of identities](section-identities.md) gives a finite rational proof in 44 cells. Here are the details of its use.

1. Read off the cell by successive comparisons of $h,d,v,w$ with rationals. Choose either side when a comparison is tight.
2. In each indicated margin in (5), substitute $s\ge d+(L_i(v)+L_j(w))/2$ and if needed $y\ge L_k(2d)$. Positive indices are affine bounds for $\phi$ on the listed intervals. Negative $j$ use the section bounds in `3.
3. The indicated positive combination of the resulting polynomials equals a sum of nonnegative products plus a constant. The constant is positive in 43 cells. For example in A2 one has $v\in[1/15,1/12]$, $w\in[7/15,1/2]$, $d\in[23/120,5/24]$. Substituting $s\ge d+(4v+2/3)/2$ and $y\ge2d+1/4$ in $B_0$ gives at least $125/12$.
4. In the remaining cell C16 the product sum dominates $3360(1/2-d)^2$. This proves strict positivity of some margin unless $d=1/2$. In that case $h=1/2$, $v=0$, $s\ge1/2$, and $C_0\ge0$.

Consequently $z\ge Q(h)(1-h)\ge q_i(1-h)$, with equality possible only for $h=1$ or $d=h=1/2$. This completes Theorem 1. The three cell proofs and the final comparison are in [A](../formal/Frankl/LowRegion.lean), [B](../formal/Frankl/MiddleRegion.lean), [C](../formal/Frankl/HighRegion.lean) and [SectionCost](../formal/Frankl/SectionCost.lean). A separate [exact checker](check_sections.py) verifies the subdivision and polynomial identities.

## 5. Rigid internal densities

Suppose every marked column occurs in at most half the rows. Theorem 1 gives $\varnothing\in H$. If the internal density lies strictly between $1/4$ and $1/2$, the [deletion argument](atoms.md) produces a subset $W\subseteq V$ of at least three columns. The internal density on $W$ is at least the original density. Yet $H\cap2^W$ fails to be Frankl-complete on $W$. This contradicts Theorem 1 whenever the original density is at least $11/40$.

Thus the density is at least $1/2$, and the [previous classification](equality.md) gives Theorem 2. The Lean proof applies the quantitative estimate on minimal nonempty rows directly and works even with a fixed finite ambient type. [Lean classification](../formal/Frankl/SectionEquality.lean)

The density in Theorem 2 counts all internal rows of the actual extension. The strict conclusion for the interval $[11/40,1/2)$ need not hold if we know only that the prescribed unions have density in this interval. The full cube is an extension of any internal family and every column there occurs exactly half the time.
