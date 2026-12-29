# A mean size criterion for Frankl's conjecture with additive constant 8/5

**AI research draft without independent human peer review.** [中文证明](levels-zh.md) · [15-page paper](../docs/frankl-average-v1.pdf) · [TeX](../docs/frankl-average-v1.tex) · [Lean theorem](../formal/Frankl/MeanCriterion.lean) · [Verification](verification.md#level-sets-and-parity)

The [later 1.71 criterion](sharp.md) combines rational certificates with a formal induction. The proof below at $8/5$ is formalized throughout.

Let $\mathcal F$ be a finite union-closed family of distinct finite sets with a nonempty member. Call the members rows. Write $w=\sum_{X\in\mathcal F}|X|$ and let $m$ count either the original rows or the rows after adjoining the empty set. All logarithms are binary. Put $J(x)=x\log x$ with $J(0)=0$.

**Theorem.** An element occurs in at least half the original rows if
$$
 \frac wm\le\frac12\log m+\frac85,\qquad
 \text{equivalently}\qquad 2^{10w}\le m^{5m}2^{16m}.
 \tag{1}
$$
There is no restriction on the dimension or number of rows. The general conjecture remains open.

The [earlier $71/47$ criterion](truncation.md) truncates the generator weights at several heights and uses a uniform lower bound on expansion. We record where the size of the level set crosses one sixth of the cube. We can then use stronger expansion on the smaller sets and an absolute lower bound on the boundary of the larger sets. We also use parity when propagating integer bounds.

## 1. Splitting at a minimum shadow

For every nonempty finite $S$ and $i\in S$, let $U_i(S)$ consist of the subsets of $S$ containing some row $X$ with $i\in X$. A family in which every frequency is strictly below half satisfies
$$
 6\min_{i\in S}|U_i(S)|<2^{|S|}. \tag{2}
$$
This is the [internal row lemma](truncation.md#1-internal-rows). If some $S$ violates (2), grouping rows by their parts outside $S$ forces the mean size inside $S$ to be at least $|S|/2$ in each group. Summing contradicts strict failure.

We prove that any union-closed family satisfying (2) with at least five rows has
$$
 2w\ge J(m)+\tfrac{16}5 m. \tag{3}
$$
Here $m$ counts the empty row if present. Condition (2) is inherited by subfamilies. In induction we work with the rows contained in $S$. Take $i$ minimizing the shadow and set $V=S\setminus\{i\}$, $n=|V|$, $N=2^n$ and
$$
 A=\mathcal F\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
With $a=|A|$, $b=|B|$, $h=|\uparrow B|=|U_i(S)|$ and $T=2w(B)-nb$ we have
$$
 m=a+b,\qquad w=w(A)+w(B)+b,\qquad 3h<N,\qquad ah\le bN .
$$
The last assertion is the [union image inequality](README.md#1-size-of-a-family-of-unions), since $B$ is union-closed and stable under union with $A$.

## 2. Bounding the boundary by height

Use [the truncated transfer argument](truncation.md#2-truncating-the-transfer), building on [Aguilera, Section 7.3](https://hexagonmath.org/pdf/2612.08211v1) and [Long, version 2, Lemmas 3–5 and Proposition 6](https://hexagonmath.org/pdf/2612.08301v2). Complement the rows of $B$ in $V$, giving an intersection-closed family $C$. Assign each point $y$ in its down-closure to the intersection $X$ of the rows of $C$ containing it. The resulting classes $G_X$ have sizes $j_X$ summing to $h$. Set $v=1/j_X$ on $G_X$, zero elsewhere. Then $v$ is decreasing. Put
$$
 F(j)=\sum_{i=0}^{j-1}\operatorname{popcount}(i),\quad o(j)=2F(j)/j,\quad
 c(t,j)=\min(1,tj),\quad \tau(x)=\min(1,(2-x)_+).
$$
Thus $F$ sums the numbers of ones in binary. Let $D(f)=\sum_y(n-2|y|)f(y)$. For a nonnegative decreasing function, $D(f)$ is the integral over $r>0$ of the number of edges leaving $\{y:f(y)\ge r\}$.

Use $z=N/h$ only when $h>0$. For $3\le z\le6$ set
$$
 \gamma=\max\left(\frac z{2(z-1)},\frac2{z-1}\right).
$$
[Transfer and the bound on omissions within each class](../formal/Frankl/HeightPayment.lean) give
$$
 T\ge D(\min(v,t))-\sum_X(1-\gamma\tau(tj_X))o(j_X),\qquad t\ge0. \tag{4}
$$
We have retained the actual boundary integral. For $6\le z\le7$, (4) still holds with $\gamma=1/2$. Indeed the density $u$ of the event in the entry estimate is at most $1-1/z$. It suffices that the normalized boundary profile satisfy $\phi(u)\ge\gamma u$ up to that point. Through $2/3$ we have $\phi(u)\ge u$. Beyond that, use symmetry and the bounds $3(1-u)\ge u/2$ for $1/7\le1-u\le1/6$ and $1/2\ge u/2$ for $1/6\le1-u\le1/3$. See [SmallLevel](../formal/Frankl/SmallLevel.lean).

For levels $u,d$ consider the following two conditions.
$$
 P(u):\ 6|\{v>u\}|\le N,\qquad Q(d):\ 6|\{v\ge d\}|\ge N .
$$
Given $P(u),Q(d)$, take $0\le l\le r\le e\le t$ with $e=t$ or $e\ge u$, and $l=r$ or $r\le d$. Each level set at a height in $(0,t]$ has size $k\le h$ and boundary at least $2k$. On $(e,t]$ we can use $3k$ and on $(l,r]$ we can use $N/2$, by [the cube boundary estimates](minimum.md#2-two-lower-bounds-for-the-upper-face). Setting $C_p=\sum_Xc(p,j_X)$ and integrating, we obtain
$$
 D(\min(v,t))\ge 2C_t+C_t-C_e-2(C_r-C_l)+N(r-l)/2. \tag{5}
$$
The last two terms replace the whole estimate on $(l,r]$. On some levels $N/2$ may be less than $2k$.

For a class of size $j$ define
$$
 \begin{aligned}
 H(j)={}&\ell-\beta c(t,j)+(1-\gamma\tau(tj))o(j)\\
 &-c(t,j)+c(e,j)+2(c(r,j)-c(l,j))-\tfrac z2(r-l)j.
 \end{aligned} \tag{6}
$$
By (4) and (5) with $\beta=2$ we have $\ell b-T\le\sum_X H(j_X)$. When $e=t$ and $l=r=0$, one can take $\beta=5/2$ for $z\ge5$ and $\beta=3$ for $z\ge6$, since every level set at positive height is sufficiently small. We still require the respective hypotheses of (4).

## 3. Thirteen rational mixtures

We claim
$$
 \ell b-T\le\psi_\ell N,\qquad
 (\psi_3,\psi_2,\psi_1,\psi_0)=(1/3,14/125,37/1000,1/100). \tag{7}
$$
We also need $\psi_0=1/125$ when $5\le z\le6$. The case $h=0$ is immediate. Recall the [untruncated bounds](truncation.md#2-truncating-the-transfer)
$$
 T\ge\beta b-O,\quad O=\sum_Xo(j_X)\le(k-1)b+h/2^k,\quad
 O\le b(n-\log q), \tag{8}
$$
for nonnegative integers $k$ and positive integers $q$ satisfying $qh\le bN$. Take $\beta=2$ in general and $\beta=3$ when $6h\le N$. For $\ell=3$ use $k=0$. For $\ell=1,2$ with $6h\le N$ use $k=4-\ell$. For $7h\le N$ use $k=4$ to get $-T\le h/16\le N/112$.

Each row of the table specifies a weighted mean $\overline H$ of (6). Heights are encoded as denominators. A positive integer $p$ stands for $1/p$ and zero stands for zero. The columns $U,D$ encode the heights in $P(u),Q(d)$. Each tuple gives the weight followed by the codes of $t,e,l,r$. Divide weights by the row sum. The last column gives the minimum of $\psi z j-\overline H(j)$ in the finite test below.

| Case | $\ell$ | $U$ | $D$ | $\psi$ | Tuples | Minimum |
|---|---:|---:|---:|---:|---|---:|
| twoA | 2 | 1 | 1 | 14/125 | (1,1,1,2,1) | 43/500 |
| twoB | 2 | 2 | 2 | 14/125 | (1,1,2,0,0) (1,2,2,4,2) | 47/2000 |
| twoC | 2 | 3 | 4 | 14/125 | (6,1,3,0,0) (1,1,3,8,4) (2,2,3,8,4) (5,4,4,0,0) | 33/28000 |
| twoD | 2 | 4 | 0 | 14/125 | (9,1,4,0,0) (2,2,4,0,0) (5,4,4,0,0) (2,8,8,0,0) | 4/375 |
| oneA | 1 | 1 | 4 | 37/1000 | (1,1,1,8,4) (1,4,4,8,4) | 383/5000 |
| oneB | 1 | 4 | 8 | 37/1000 | (3,1,4,16,8) (1,1,4,32,8) (1,2,4,16,8) (3,4,4,16,8) (2,8,8,0,0) (6,8,8,16,8) | 13/1500 |
| oneC | 1 | 8 | 16 | 37/1000 | (9,1,8,0,0) (3,2,8,32,16) (5,4,8,32,16) (6,8,8,0,0) (4,8,8,32,16) (13,16,16,0,0) | 1/6000 |
| oneD | 1 | 16 | 0 | 37/1000 | (2,1,16,0,0) (1,2,16,0,0) (1,4,16,0,0) (1,8,16,0,0) (2,16,16,0,0) (1,32,32,0,0) | 59/1000 |
| levelA | 0 | 1 | 32 | 1/100 | (2,4,4,64,32) (3,8,8,64,32) (4,16,16,64,32) (9,32,32,64,32) (3,64,64,0,0) | 13/10080 |
| levelB | 0 | 32 | 64 | 1/100 | (2,4,32,0,64) (2,8,32,0,64) (3,16,32,0,64) (4,32,32,0,64) (10,64,64,0,64) (1,0,0,0,0) | 7/5280 |
| levelC | 0 | 64 | 0 | 1/100 | (2,4,64,0,0) (3,8,64,0,0) (3,16,64,0,0) (5,32,64,0,0) (6,64,64,0,0) (6,0,0,0,0) | 0 |
| levelD | 0 | 1 | 0 | 1/125 | (1,4,4,0,0) (2,8,8,0,0) (2,16,16,0,0) (3,32,32,0,0) (3,64,64,0,0) | 493/17600 |
| levelE | 0 | 1 | 0 | 1/125 | (1,1,1,0,0) (1,32,32,0,0) | 9/1000 |

Use the first eight rows for $3\le z\le6$ and the next three for $3\le z\le5$. To select the row, observe that $P(1)$ and $Q(0)$ always hold. At any height $x$ we have $P(x)$ or $Q(x)$. For positive integers $k$, failure of $Q(1/k)$ implies $P(1/(k+1))$, since every positive value of $v$ is the reciprocal of an integer.

* For $\ell=2$, try $Q(1),Q(1/2),Q(1/4)$ in order, taking the first success, or twoD if all fail.
* For $\ell=1$, try $Q(1/4),Q(1/8),Q(1/16)$ in order, then oneD.
* For $\ell=0$ and $z\le5$, try $Q(1/32),Q(1/64)$ in order, then levelC.
* Use the last two rows for $5\le z\le6$ and $6\le z\le7$ with $(\beta,\gamma)=(5/2,3/5),(3,1/2)$ respectively. For these rows $H$ is independent of $z$, so use $5,6$ respectively in $\psi z j$.

For the first eleven rows (6) is nonincreasing in $\gamma$. Substitute the maximum of [three lower tangents](truncation.md#3-a-finite-calculation-for-all-class-sizes), $\max((16-z)/18,(14-2z)/9,(5-z)/2)$. This is piecewise affine, so use $(z,\gamma)=(3,1),(17/5,4/5),(4,2/3),(6,5/9)$, replacing the last vertex by $(5,11/18)$ in rows nine through eleven.

Use $o(j)=0,1,4/3$ at $j=1,2,3$. For $k\ge2$ and $j\in[2^k,2^{k+1}]$, replacing $o(j)$ by $k-1+j/2^k$ can only increase the bound. The truncations are affine on the interval, including the cap with denominator 3 which has already reached 1. Both factors of the product term are nondecreasing affine functions, so convexity gives the comparison from the endpoints. From $j=128$ on, use $o(j)\le6+j/128$. The resulting slope is at most $1/128\le\psi z$. Thus the full list of class sizes to test is
$$
 j=1,2,3,4,8,16,32,64,128 .
$$
All [414 rational margins](levels.txt) are nonnegative. Hence $\overline H(j)\le\psi z j$. Summing over classes with $\sum_Xzj_X=N$ proves (7). Retaining the exact $j=3$ value matters. Substituting $3/2$ for $4/3$ would give slack $-1901/28000$ in twoC at $(3,1)$.

## 4. Parity and the dense range

In dimension $s$ bound the count by $M$ and the scores $(s+L)m-2w$ by $S_L$ for $L=4,3,2,1$. At $s=n+1$ the identity
$$
 (s+L)m-2w=(n+L+1)a-2w(A)+(L-1)b-T
$$
and (7) give the following new bounds from the bounds in dimension $n$.
$$
 M+\lfloor N/3\rfloor,\quad S_4+M+\lfloor N/3\rfloor,\quad
 S_4+\lfloor14N/125\rfloor,\quad S_3+\lfloor37N/1000\rfloor,\quad S_2+\lfloor N/100\rfloor .
$$
If $s+L$ is even, round the new $S_L$ down to an even integer. Starting in dimension zero with the empty row allowed gives the table below.

| $s$ | $M$ | $S_4$ | $S_3$ | $S_2$ | $S_1$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 4 | 3 | 2 | 1 |
| 1 | 1 | 5 | 4 | 3 | 2 |
| 2 | 1 | 6 | 5 | 4 | 3 |
| 3 | 2 | 8 | 6 | 5 | 4 |
| 4 | 4 | 12 | 8 | 6 | 5 |
| 5 | 9 | 21 | 12 | 8 | 6 |
| 6 | 19 | 40 | 24 | 12 | 8 |
| 7 | 40 | 80 | 46 | 26 | 12 |

For $s\ge7$ induction gives $3m\le2^s$ and $S_L\le D_L2^s$ with
$$
 (D_4,D_3,D_2,D_1)=(2/3,146/375,1279/6000,1339/12000).
$$
After checking dimension seven use $D_L=(D_{L+1}+\psi_{L-1})/2$ and $(D_4+2/3)/2=D_4$. Set $R=2^s/m$. We have $2w/m-\log m\ge\log R+L-D_LR$. Concavity reduces each of the following comparisons to its endpoints. At the four knots in order use the lower logarithm bounds $19/12,23/10,33/10,4$, verified by taking powers. The table gives the margins over $16/5$.

| $L$ | Left | Right | Left slack | Right slack |
|---:|---:|---:|---:|---:|
| 3 | 3 | 5 | 323/1500 | 23/150 |
| 2 | 5 | 197/20 | 41/1200 | 37/120000 |
| 1 | 197/20 | 16 | 217/240000 | 11/750 |

If $s\le6$, the table gives $m\le19$ and $2w\ge\max(8m-12,9m-24)$. On $[5,16]$ use the chord of $J$ and $\log5\le7/3$ to get $J(m)+16m/5\le8m-12$. On $[16,19]$ the chord on $[16,32]$ gives $J(m)\le6m-32$, so the second bound suffices. If all we know is $5\le m\le7$, shrink the ground to the top row. If its size is at least seven, every other nonempty row has size at least three by applying (2) on that row. Hence $w\ge7+3(m-2)\ge4m-6$. Smaller top rows are covered by the low-dimensional argument.

## 5. Sparse induction

It remains to treat $s\ge7,m\ge8,R\ge16$. When $b=0$, apply induction to $A$. If $a\le4$, use the [small count estimate](truncation.md#5-sparse-families) and (8) with $q=3b$ to get
$$
 2w(A)\ge J(a)+4(a-1),\qquad
 2(w(B)+b)\ge J(b)+(4+\log3)b .
$$
Now (3) follows from $J(m)-J(a)-J(b)\le m$ and $4(a-1)+(4+19/12)b\ge(1+16/5)m$. For $a\ge5,b>0$ it suffices to prove
$$
 2(w(B)+b)\ge J(m)-J(a)+\tfrac{16}5 b \tag{9}
$$
and add the induction hypothesis for $A$. Put $q=\max(a,3b)$, so $qh\le bN$.

**When $6h\le N$.** By (8), $2w(B)\ge b(\log q+3)$. Convexity of $J$ allows us to shift the increment to $q$ and then use the chord on $[q,4q/3]$, giving $J(m)-J(a)\le b(\log q+4\log(4/3))$. Use $\log3\ge19/12$ to obtain (9) with slack at least $2/15$ per row.

**When $6h\ge N$ and $R\ge64$.** Set $t=0$ in (4). Using $\gamma\ge3/5$ and (8) gives
$$
 2w(B)\ge b\left(\tfrac25\log q+\tfrac35n\right).
$$
Both $J(a+b)-J(a)$ and $a\log(1+b/a)$ are increasing in $a$. Take their weighted mean with weights $2/5,3/5$ and replace $a$ by $q$, obtaining
$$
 J(m)-J(a)-\tfrac35 b\log m
 \le \tfrac25 b\log q+(q+2b/5)\log(1+b/q).
$$
Since $q+2b/5\le(30/29)(q+8b/21)$, the [estimate used in (10) of the previous proof](truncation.md#5-sparse-families) bounds the last term by $(30/29)(29/20)b=3b/2$. As $n-\log m=\log R-1\ge5$, the slack per row is at least $2+3-3/2-16/5=3/10$.

**When $6h\ge N$ and $16\le R\le64$.** Take $(c,\psi)=(5,1/100)$ if $5h\ge N$ and $(6,1/125)$ otherwise. Then $a\le cb$ and $T\ge-\psi N$. Hence
$$
 J(m)-J(a)\le b(\log m+c\log(1+1/c)),\qquad N/b\le(c+1)R/2 .
$$
From $2(w(B)+b)=T+(n+2)b$ the slack in (9) per row is at least
$$
 1+\log R-c\log(1+1/c)-\psi(c+1)R/2-16/5 .
$$
Use concavity in $R$ and the bounds $\log(6/5)\le5/19$, $\log(7/6)\le9/40$. Both endpoints pass.

| $c$ | $\psi$ | $R=16$ | $R=64$ |
|---:|---:|---:|---:|
| 5 | 1/100 | 2/475 | 268/475 |
| 6 | 1/125 | 1/500 | 329/500 |

This completes the induction for (3).

## 6. Excluding equality and returning to the original family

A strict counterexample has at least five rows. Otherwise every degree is at most one and the union of all rows is itself a row. Only that row and possibly the empty set are then possible, giving an abundant element. Apply (2) and (3) to a strict counterexample. Equality in (3) would force $m^{5m}2^{16m}=2^{10w}$, whence $m=2^k$ and $5km+16m=10w$, implying $5\mid m$, a contradiction. Adjoining the empty set preserves union closure, total size and strict failure, proving (1) for both counts.

Here are necessary lower bounds on total size for a hypothetical strict counterexample. When the empty set is missing we test after adjoining it.

| Original rows | $71/47$ present | $71/47$ missing | $8/5$ present | $8/5$ missing |
|---:|---:|---:|---:|---:|
| 64 | 289 | 294 | 295 | 300 |
| 128 | 642 | 648 | 653 | 659 |
| 731 | 4582 | 4589 | 4647 | 4654 |
| 1024 | 6667 | 6675 | 6759 | 6766 |

The [formal proof](../formal/Frankl/MeanCriterion.lean) does not use the [731-row bound](../rows/band.md). Union closure and (2) alone cannot give a constant greater than $1+\tfrac12\log3$, by [arbitrarily large increasing examples](minimum.md#7-exact-infimum-for-increasing-families) approaching that value. Those examples have abundant elements.

For inductions starting at five rows, a [six-row obstruction](inside.md#4-a-separate-obstruction-at-six-rows) lowers that upper limit to $3-\tfrac12\log_2 6$.
