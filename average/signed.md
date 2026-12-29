# A mean size criterion with additive constant 9/5

**AI research draft without independent human peer review.** [中文证明](signed-zh.md) · [Lean theorem](../formal/Frankl/NineFifths.lean) · [Arithmetic](check_signs.txt) · [Scope of verification](verification.md#nine-fifths)

The [11/6 criterion](adjacent.md) uses a two-count inequality and the same local estimates.

Let $P$ be a finite union-closed family of distinct finite sets, called rows, including some nonempty row. Write $m=|P|$ and $w=w(P)=\sum_{X\in P}|X|$. All logarithms below are binary.

**Theorem.** If
$$
 \boxed{\quad w/m\le\tfrac12\log m+\tfrac95\quad}
 \qquad\Longleftrightarrow\qquad 2^{10w}\le m^{5m}2^{18m},\tag{1}
$$
some element belongs to at least half the rows. One may also use $m=|P\cup\{\varnothing\}|$ in the test, with the conclusion for the original $P$.

For instance a 731-row counterexample would require $w\ge4794$, or $w\ge4801$ if it omits the empty set. This improves the [7/4 test](quarter.md). The [limiting examples](profile.md) show that the internal condition alone cannot give the new constant at any fixed minimum row count. The extra step uses the signs of the column biases in the original family. The general Frankl conjecture remains open.

**Verification boundary.** The [formal implication](../formal/Frankl/NineFifths.lean) uses the 24 local inequalities in the [earlier rule](../formal/Frankl/ProjectedCaps.lean) and 26 [additional inequalities](../formal/Frankl/RateGrid.lean). The derivation of those local inequalities uses the delayed transfer argument and 2,737 certificate leaves checked outside Lean. The argument below from the 50 estimates to (1), including the interval and integer comparisons, is in Lean.

## 1. The sign restriction on every subground

Write $J(t)=t\log t$ with $J(0)=0$ and $E(P)=2w-J(m)$. Suppose every element belongs to strictly fewer than half the rows. Call this strict failure. Recall the [internal condition](quarter.md#1-an-internal-statement)
$$
 6\min_{i\in S}|\{Y\subseteq S:\exists X\in P,\ i\in X\subseteq Y\}|<2^{|S|}
 \qquad(S\ne\varnothing). \tag{2}
$$
By the internal row lemma, strict failure implies (2). Every subfamily inherits (2), and $P\cap 2^V$ retains union closure. The earlier proof gives $E(P\cap 2^V)>(7/2)|P\cap 2^V|$ whenever there are at least ten such rows.

Let $A=P\cap 2^V$ have size $a\ge10$. For $Z\ne\varnothing$, let $H_Z$ consist of the traces on $V$ of the rows whose part outside $V$ is $Z$. Its size $e_Z$ is the number of those rows. Each $H_Z$ is union-closed and stable under union with $A$. The [relative size inequality](README.md) therefore gives
$$
 2w(H_Z)\ge e_Z(2\log a-\log e_Z)
$$
for nonempty fibres. For any upper bound $M>0$ on all these sizes, sum over $Z$ and include $A$. Counting incidences by columns in $V$ gives
$$
  a(\log a+7/2)+(m-a)(2\log a-\log M)
  <2\sum_{X\in P}|X\cap V|\le m|V|. \tag{3}
$$

For $0<x<1$ put $\theta=(1-x)/x$. Call $(x,R)$ admissible for $R>0$ if
$$
 \log R+\max(0,\theta\log(\theta R))\le7/2 . \tag{4}
$$
**Consequence.** If $2^{|V|}\le Ra$ and $(x,R)$ is admissible, then $a<xm$. Indeed, otherwise $m-a\le\theta a$ and one may take $M=\theta a$. Then (3) gives
$$
 7/2<\log R+\frac{m-a}{a}\log(\theta R)
 \le\log R+\max(0,\theta\log(\theta R)).
$$
This includes $a=m$. The maximum handles a negative logarithm. See [FibreBias](../formal/Frankl/FibreBias.lean).

## 2. Which increments suffice

For an internal family $F=P\cap 2^S$ choose a column in $S$ with minimum upper shadow as in [the previous split](quarter.md#2-the-split-and-the-certificates). Deleting the column gives $V$ with $n=|V|$ and $N=2^n$. Write $A=P\cap2^V$ for the lower face and $B$ for the upper face with the column removed. Write $a=|A|$, $b=|B|$, $h=|\uparrow B|/N$, $T=2w(B)-nb$ and $S_B(u)=(ub-T)/N$. In particular $h\le1/3$ and $ah\le b$.

Consider the following local implication with parameters $(L,r,C)$
$$
 L(a+b)\le2N\quad\Longrightarrow\quad
 \Delta=E(F)-E(A)=2(w(B)+b)-J(a+b)+J(a)\ \ge r b-Ca . \tag{5}
$$
We will use $(12,3.87,0)$, $(16,4,0)$ and the last three columns of all ten rows of the following table. All terminating decimals stand for exact rationals.

| $d$ | $D$ | $x$ | $L$ | $r$ | $C$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 3.15 | .608 | 8 | 3.87 | .074 |
| 3.15 | 3.4 | .623 | 8.2 | 3.87 | .063 |
| 3.4 | 3.7 | .639 | 8.55 | 3.87 | .052 |
| 3.7 | 4 | .655 | 9 | 3.87 | .042 |
| 4 | 4.4 | .675 | 9.4 | 4 | .092 |
| 4.4 | 4.8 | .694 | 10 | 4 | .076 |
| 4.8 | 5.2 | .713 | 10.5 | 4 | .061 |
| 5.2 | 5.55 | .728 | 11 | 4 | .047 |
| 5.55 | 5.8 | .738 | 11.1 | 4 | .039 |
| 5.8 | 6 | .747 | 11.6 | 4 | .035 |

For each row we have
$$
 \begin{aligned}
 &(x,D/x)\text{ admissible},\\
 &2d\ge L\quad\text{or}\quad 2d/L\ge3/4\text{ and }(2d/L,L)\text{ admissible},\\
 &(r-7/2)(1-x)-Cx>1/10 .\tag{6}
 \end{aligned}
$$
The smallest surplus in the last test is $7/10^6$. For reproduction of (4) one can replace each log by its upper multiple of $2^{-14}$, comparing integer powers. [WindowValues](../formal/Frankl/WindowValues.lean) instead uses small rational upper bounds with explicit proofs by powers.

## 3. From these increments to the theorem

First suppose $m\ge15$. Choose $k$ with $3m\le 2^k\le6m$ and use any row with $d\le 2^k/m\le D$. The original support has size at least $k+1$, since $2w/m\le|\bigcup P|$ by strict failure, whereas $2w/m>\log m+7/2>\log(6m)$.

Delete a minimum-shadow column at a time, keeping only the internal rows. At dimensions at least $k+2$ we have $2N\ge4dm\ge4d(a+b)$. We may use (5) with $C=0$ and the selected $r$, since $4d\ge12$ or $4d\ge16$ as required. Summing through these steps to a family $F$ on $k+1$ points gives
$$
 E(P)\ge E(F)+r(m-|F|).
$$
We have $L|F|\le2^{k+1}$. This is immediate for $L\le2d$. Otherwise a violation implies $|F|>(2d/L)m\ge3m/4>10$, contradicting the sign restriction with $(2d/L,L)$ on that ground.

Split $F$ once more into $A,B$. Now (5) gives
$$
 E(P)\ge E(A)+r(m-a)-Ca .\tag{7}
$$
If $a\ge10$, then $a<xm$, since $a\ge xm$ would give $2^k\le Dm\le (D/x)a$ in violation of (4). Hence $E(A)>7a/2$ and (6)–(7) give $E(P)>18m/5$.

If $a\le4$, use $E(A)\ge4(a-1)$ from [the small-count inequality](../formal/Frankl/CompleteRows.lean). For $5\le a\le9$, use [the linear bound](triples.md) $E(A)\ge8a-12-J(a)$, replacing $J$ by its upper chord on $[5,9]$. In (7) it suffices to take $m=15$ after subtracting $18m/5$, and to test the endpoints $a=0,4$ or $5,9$ with $(r,C)=(3.87,.074)$ or $(4,.092)$. Use $\log5\le7/3$, $\log9\le317/100$. Even at $a=9$, $r=3.87$ the surplus is at least $.024$. See [OuterLayers](../formal/Frankl/OuterLayers.lean) and [StopWindow](../formal/Frankl/StopWindow.lean).

For the remaining cases strict failure implies $m\ge5$. For $5\le m\le8$ the earlier $7/4$ bound already implies (1)'s strict reverse by integrality, with $w\ge15,19,23,27$ respectively. For $9\le m\le14$ use the following strengthening, valid for all $m\ge9$ under strict failure
$$
 w\ge4m-4 . \tag{8}
$$
For each column in the support, the union of rows omitting that column is a proper row containing at least five rows as subsets. By (2) and the [discrete count bound](levels.md#4-parity-and-the-dense-range) it has size at least five. Choose one such row, then another by omitting a column of the first. The two are distinct. Each adds at least one to the proper-row excess in the [exact decomposition](triples.md), giving (8). Substitution in the integer comparison proves $E(P)>18m/5$ in this range too. [Lean proof](../formal/Frankl/MissingRows.lean).

Finally adjoining the empty set preserves both union closure and strict failure and leaves $w$ unchanged. This proves both versions of the theorem, subject to (5).

## 4. Uniform estimates for sparse faces

It remains to prove (5). If $b=0$, then $\Delta=0$ and $C\ge0$. Assume henceforth $b>0$ and put $R=2N/(a+b)$. We first prove $\Delta\ge4b$ in three regions. We use the [class argument](quarter.md#4-the-sparse-increment) with generator class sizes $j$, including repetitions, and
$$
 o(j)=\frac2j\sum_{i=0}^{j-1}\operatorname{popcount}(i),\quad
 O=\sum_j o(j),\quad \sum_j j=Nh .
$$
There are $b$ classes. If $q>0$ is an integer and $qh\le b$, then $O\le b(n-\log q)$.

For $h\le1/6$ take $q=a+b$ when $a\le5b$ and $q=a$ otherwise. Then $qh\le b$, since $6h\le1$ and $ah\le b$. In either case
$$
 J(a+b)-J(a)\le b(\log q+8/5).\tag{9}
$$
In the first range use $a\log(1+b/a)\le 5b\log(6/5)$ with the limiting interpretation at zero. In the second use the chord for $J$ from $a$ to $6a/5$, giving $b(\log a+6\log(6/5))$. Both estimates suffice by $6^{30}<2^8 5^{30}$.

### 4.1. Shadow at most 1/11

For every dyadic density $z\le1/11$, the [minimum edge boundary](../formal/Frankl/HalfProfile.lean) divided by cube size is at least $\min(4z,1/4+z)\ge15z/4$. The untruncated level estimate gives $T\ge15b/4-O$. Thus (9) gives $\Delta/b\ge2+15/4-8/5>4$ without a restriction on $R$.

### 4.2. Shadow from 1/11 to 1/6 and reciprocal density at least 64

Here we can use entry rate $3/8$ in the [transfer estimate](levels.md#2-bounding-the-boundary-by-height). In fact the edge profile satisfies $\phi(u)\ge3u/8$ for dyadic $u\le1-h$. Up to $2/3$ we have $\phi(u)\ge u$. Thereafter $v=1-u\in[1/11,1/3]$. For $v\le1/4$ use $\phi(v)\ge\min(4v,1/4+v)$, and for $v\ge1/4$ use $\phi(v)\ge2v$. Both give $\phi(u)=\phi(v)\ge3(1-v)/8$.

Since all levels have density at most $1/6$, their boundary is at least three times their size. Hence for any height $v\ge0$,
$$
 T\ge\sum_j H(vj,o(j)),\qquad
 H(t,o)=3\min(1,t)-(1-\tfrac38\tau(t))o,\qquad
 \tau(t)=\min(1,\max(2-t,0)).
$$
Choose $k\ge5$ with $2^k\le N/q<2^{k+1}$, possible since $R\ge64$ and $q\le a+b$. Write $t=j/2^k$ and $o=o(j)$. For each class
$$
 \frac{6H(8t,o)+16H(4t,o)+22H(2t,o)+28H(t,o)+28H(t/2,o)}{100}
   +k-1+t\ge18/5 . \tag{10}
$$
To see this, use $o\le k+d-1+t/2^d$ for $d=-5,\ldots,1$ on $[2^d,2^{d+1}]$, extending the first interval to zero. This is a [binary edge inequality](../formal/Frankl/OmissionCost.lean), and the payment decreases in $o$. After substitution the coefficient of $k$ is nonnegative. Each piece is concave in $t$, because the only quadratic terms come from multiplying decreasing affine pieces of $\tau$ by increasing affine functions. At $k=5$ the left side minus 3 has these endpoint values.

| $t$ | 0 | 1/32 | 1/16 | 1/8 | 1/4 | 1/2 | 1 | 2 | 4 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Gain | 13/8 | 1947/1600 | 647/800 | 247/400 | 49/80 | 31/50 | 63/100 | 63/100 | 1 |

For $t\ge4$ the last substitution gives gain $t/2-1\ge1$. This proves (10). Sum over classes, use the indicated convex combination of heights, $qh\le b$ and the log chord on $[2^k,2^{k+1}]$. We get
$$
 T\ge(18/5)b-(k-1)b-Nh/2^k\ge (18/5)b-b(n-\log q).
$$
Together with (9) this gives $\Delta\ge4b$. See [FiveCuts](../formal/Frankl/FiveCuts.lean).

### 4.3. Shadow at least 1/6 and reciprocal density at least 128

Take $q=\max(a,3b)$, so again $qh\le b$. The [previous sparse estimates](levels.md#5-sparse-induction) give
$$
 T\ge-2O/5,\qquad J(a+b)-J(a)\le b(2\log q/5+3\log(a+b)/5+3/2).
$$
Hence $\Delta/b\ge2+(3/5)(n-\log(a+b))-3/2\ge4.1$. This completes the three [uniform estimates](../formal/Frankl/OutsideRate.lean).

## 5. The remaining local estimates

We now have $1/11\le h\le1/3$, $R\le128$ and $c=a/b\le11$ by $ah\le b$. If $c>6$ then $h<1/6$ and the remaining range has $R\le64$. The assumptions on $A,B$ for the following bounds are exactly those in [Section 2 of the 7/4 proof](quarter.md#2-the-split-and-the-certificates). They are union closure of $B$, stability under union with $A$, $h\le1/3$ and the minimum-shadow inequalities on $V$. We use the same [delayed transfer and optimization](../layers/README.md#4-the-score-and-five-certificates) with its [certificate checks](increments/). The normalized increasing part ranges over its entire possible interval. Each extra restriction only tightens the upper endpoint of $h$.

| Table | $u$ | Restriction | Upper bound on $S_B(u)$ | Leaves |
|---|---:|---|---:|---:|
| J06_00 | 3/2 | $h\le5/19$ | .0296 | 227 |
| J06_01 | 3/2 | $h\le1/4$ | .0294 | 88 |
| J06_02 | 3/2 | $h\le10/41$ | .0283 | 27 |
| J06_03 | 3/2 | $h\le4/17$ | .02685 | 35 |
| J06_04 | 3/2 | $h\le2/9$ | .02436 | 31 |
| J06_05 | 3/2 | $h\le1/5$ | .02065 | 46 |
| J06_06 | 3/2 | $h\le1/6$ | .01786 | 40 |
| J06_07 | 3/2 | $h\le1/7$ | .0157 | 36 |
| J06_08 | 3/2 | $h\le1/8$ | .0148 | 18 |
| J06_09 | 3/2 | $h\le2/17$ | .0136 | 11 |
| J06_10 | 3/2 | $h\le4/37$ | .0126 | 9 |
| J06_11 | 3/2 | $h\le1/10$ | .01145 | 8 |
| J04_00 | 1 | $h\le2/9$ | .0163 | 22 |
| J04_01 | 1 | $h\le1/5$ | .01209 | 105 |
| J04_02 | 1 | $h\le1/7$ | .01068 | 27 |
| J04_03 | 1 | $h\le1/8$ | .0101 | 28 |
| J04_04 | 1 | $h\le2/17$ | .00931 | 14 |
| J04_05 | 1 | $h\le4/37$ | .00864 | 25 |
| J04_06 | 1 | $h\le1/10$ | .00793 | 35 |
| J00_00 | 0 | $h\le1/3$ | .0068 | 17 |
| J00_01 | 0 | $h\le1/5$ | .0058 | 21 |
| J00_02 | 0 | $h\le1/7$ | .0053 | 49 |
| J00_03 | 0 | $h\le1/8$ | .0051 | 20 |
| J00_04 | 0 | $h\le2/17$ | .00471 | 22 |
| J00_05 | 0 | $h\le4/37$ | .00437 | 27 |
| J00_06 | 0 | $h\le1/10$ | .004 | 43 |

Use also the earlier P and Q1 bounds $S_B(3/2)\le.03$ and $S_B(1)\le.018$. The 26 additional tables have 1,031 leaves in all, checked by [integer rounding](projected.py) and [exact rationals](projected_exact.py).

Divide $[0,11]$ into consecutive intervals $[x,y]$ with endpoints
$$
 0,\ 2.4,\ 3.4,\ 3.8,\ 4,\ 4.1,\ 4.25,\ 4.5,\ 5,\ 6,\ 7,\ 8,\ 8.5,\ 9.25,\ 10,\ 11 .
$$
If $x\le c\le y$, then $h\le1/\max(3,x)$. For $R\in[L,22]$, $[22,42]$, $[42,128]$ respectively take $u=3/2,1,0$, replacing $128$ by $64$ for $x\ge6$ and assigning $c=6$ to the preceding interval. Take the least applicable cap $d$ for that $u$ using only $h\le1/\max(3,x)$. It suffices to verify
$$
 \Delta/b\ge1+\log R+u-y\log(1+1/y)-d(1+y)R/2
 \ \ge r-Cx . \tag{11}
$$
The first inequality follows by substituting $T\ge ub-dN$, using $N/b=(1+c)R/2$ and monotonicity of $c\log(1+1/c)$, extended at zero. For the second, the expression is concave in $R$, so check both endpoints. In the last two ranges it even suffices to use $4$ on the right, as in the Lean calculation.

[Exact endpoint results](check_signs.txt) use lower and upper multiples of $2^{-14}$ for the logs in (11). The smallest surplus over $r-Cx$ is at least $964203/512000000$. The separate [Lean calculation](../formal/Frankl/RateIntervals.lean) uses $R/2$, rational bounds proved by powers, and the [fifteen intervals](../formal/Frankl/RateCells.lean). [RateGrid](../formal/Frankl/RateGrid.lean) applies the caps. [AllRates](../formal/Frankl/AllRates.lean) gives (5) in all twelve cases. Since $C\ge0$ and $c\ge x$, (11) concludes the proof.
