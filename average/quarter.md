# A mean size criterion with additive constant 7/4

**AI research draft without independent human peer review.** [中文证明](quarter-zh.md) · [Proof of the small minima](triples.md) · [Lean reduction](../formal/Frankl/QuarterTest.lean) · [Verification](verification.md#seven-quarters)

The [9/5 criterion](signed.md) also uses the signs of the column biases. Its proof adds 26 local estimates.

Let $P$ be a finite union-closed family of distinct finite sets, called rows. Write $m=|P|$, $w=\sum_{X\in P}|X|$, $J(t)=t\log_2 t$ with $J(0)=0$, and
$$
 G(P)=w/m-\tfrac12\log_2 m.
$$
All logarithms below are binary.

**Theorem.** If $P$ has a nonempty row and
$$
 \frac wm\le\tfrac12\log m+\frac74,
 \qquad\text{equivalently}\qquad 2^{4w}\le m^{2m}2^{7m},
 \tag{1}
$$
some element belongs to at least half the rows. One may also take $m$ in (1) to be the count after adjoining the empty set. The conclusion refers to the original family in both cases.

This improves the [criterion at 1.71](sharp.md). It leaves the general Frankl conjecture open. The argument uses 24 local estimates with rational certificates. The [formal proof](../formal/Frankl/QuarterBound.lean) derives the result assuming precisely these estimates. Their justification in Section 2 and the certificate checks are outside the Lean kernel.

The [sharp density construction](profile.md) limits arguments from (2) to $14/15+\tfrac12\log(16/5)$ at any fixed cutoff. [A matching lower bound](endpoint.md) holds at density at least one fifth and ten or more rows.

## 1. An internal statement

Write $U_i(P,S)=\{Y\subseteq S:\exists X\in P,\ i\in X\subseteq Y\}$. Assume on every nonempty finite $S$ that
$$
 6\min_{i\in S}|U_i(P,S)|<2^{|S|}. \tag{2}
$$
Every family in which all elements belong to strictly fewer than half the rows satisfies (2) if it is union-closed, by the [internal row lemma](truncation.md#1-internal-rows). Subfamilies inherit (2). We prove
$$
 \boxed{\quad m\ge10\ \Longrightarrow\ 2w>J(m)+\tfrac72m\quad} \tag{3}
$$
for union-closed $P$ satisfying (2). Under just these hypotheses ten is the smallest possible cutoff in (3). The exact minima of $G$ when $m$ is bounded below by $5,6,7,8,9$ are given in the [companion note](triples.md). For instance, a nine-row family has total size 30 and gap $10/3-\log 3<7/4$. Increasing examples in [the minimum shadow analysis](minimum.md#7-exact-infimum-for-increasing-families) limit the constant obtainable from these hypotheses at any fixed cutoff to $1+\frac12\log 3=1.79248\ldots$.

The two ingredients are the dependence of the upper face on the increasing part of the lower face, and a gain uniform in the mean size of the generator classes. The first improves the dense range. The second covers sparse families.

## 2. The split and the certificates

For a ground $S$ of size $s=n+1$ containing the rows, take $i$ minimizing $|U_i(P,S)|$. Put $V=S\setminus\{i\}$, $N=2^n$ and
$$
 A=P\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in P\}.
$$
Thus $m=a+b$ and $w=w(A)+w(B)+b$, where $a=|A|$ and $b=|B|$. Use normalized shadow and increasing densities
$$
 h=|\uparrow B|/N,\quad I_V(B)=\{X\subseteq V:\forall Y,\ X\subseteq Y\subseteq V\Rightarrow Y\in B\},
 \quad y=|I_V(B)|/N.
$$
Write $p_P=m/2^s$, $x_P=|I_S(P)|/2^s$ and analogously $p_A,x_A$ in $V$. By the [union image bound](README.md#1-size-of-a-family-of-unions) and the [increasing part estimates](inside.md) we have
$$
 h<1/3,\quad ah\le b,\quad
 y\ge x_Ah,\quad x_P\ge\max(y/2,x_Ah),\quad
 x_P\ge2p_P-7/15\quad(s\ge3). \tag{4}
$$
In fact the lower face of $I_S(P)$ is $I_V(A)\cap\uparrow B$, an increasing family contained in $I_V(B)$ of density at least $x_Ah$. The upper face is $I_V(B)$.

Set $T=2w(B)-nb$, $S_B(u)=(ub-T)/N$ and
$$
 R_L(P)=((s+L)m-2w)/2^s,\qquad
 2R_L(P)=R_{L+1}(A)+S_B(L-1). \tag{5}
$$
To bound $S_B$ we use only union closure of $B$, stability $A\vee B\subseteq B$, $h\le1/3$ and $2|U_j(A\cup B,V)|\ge Nh$ for $j\in V$. The last follows by projection from the minimum shadow. Throughout, decimals denote exact rational numbers.

First take the [five estimates already checked](sharp.md#2-the-local-estimates), including $S_B(5/2)\le.19$ and $S_B(3/2)\le.03$. Add the following [nineteen tables](projection/). A blank restriction means the full range.

| Table | $u$ | Additional restriction | Upper bound on $S_B(u)$ | Leaves |
|---|---:|---|---:|---:|
| Q2 | 2 | | .073 | 67 |
| Q2x | 2 | $y\ge.115h$ | .063 | 27 |
| Q2a | 2 | $h\le.21$ | .047 | 7 |
| Q2b | 2 | $h\le.23$ | .056 | 6 |
| Q2c | 2 | $h\le.24$ | .059 | 9 |
| H5 | 5/2 | $y\le.22$ | .158 | 14 |
| H3x | 3/2 | $y\ge.11h$ | .013 | 15 |
| Q9 | 9/4 | | .115 | 17 |
| Q9a | 9/4 | $h\le.27$ | .086 | 20 |
| Q9b | 9/4 | $h\le.30$ | .099 | 17 |
| Q9y | 9/4 | $y\le.12$ | .106 | 57 |
| Q5 | 5/4 | | .024 | 162 |
| Q5x | 5/4 | $y\ge.06h$ | .009 | 28 |
| Q5a | 5/4 | $y\ge.031h$ | .017 | 148 |
| Q5b | 5/4 | $y\ge.045h$ | .014 | 71 |
| Q1 | 1 | | .018 | 95 |
| Q1a | 1 | $y\ge.017h$ | .0134 | 169 |
| Q1b | 1 | $y\ge.023h$ | .011 | 136 |
| Q1c | 1 | $y\ge.027h$ | .010 | 85 |

Here is the modification of the [delayed transfer estimate and finite optimization (6)–(7)](../layers/README.md#4-the-score-and-five-certificates) based on the minimum shadow order of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2). The event identity and the applicability of the estimate under the four hypotheses above are proved in [Section 2 of the 1.71 argument](sharp.md#2-the-local-estimates).

Assign each point of $\uparrow B$ to its largest $B$ subrow. Equivalently, complement all sets in $V$ and use the intersection closure classes in the delayed estimate. Let $z_j$ be the fraction of the cube in classes of size at most $j$. Then **$z_1=y$**. A row with all supersets present has a singleton class. Any other row has a missing immediate superset, since unions of immediate supersets would give every larger one. That missing set is in the same class.

On a shadow interval $[l,r]$, if the table uses $y\ge dh$ or $y\le v$, take the respective restriction, using $d=0$ or $v=1$ when absent. Require
$$
 dl\le z_1\le\min(v,r),\qquad z_1\le z_2\le\cdots\le z_H\le r .
$$
This relaxes the lower constraint by using $l$ in place of $h$. Insert both endpoints for $z_1$ in the common grid. Now the same equal-block argument for the piecewise affine objective gives a maximum on the grid. Every split includes its common endpoint in both children. The [integer pass](projected.py) with outward rounding and an [independent rational pass](projected_exact.py) give strict comparisons at all 1,150 leaves. See [the exact upper bounds](projected_exact.txt).

## 3. Five dense estimates

The following table bounds $R_L(P)$ for $s\ge7$.

| $L$ | 7/2 | 3 | 5/2 | 9/4 | 2 |
|---|---:|---:|---:|---:|---:|
| $D_L$ | $307/600$ | .365 | .263 | .221 | 3/16 |

The [earlier discrete bounds](levels.md#4-parity-and-the-dense-range) give $p_P\le1/3$ for $s\ge3$ and $R_4\le2/3$, $R_{17/4}\le3/4$, $R_{9/2}\le5/6$ for $s\ge5$. At $s=5$ we have the sharper $R_{17/4}\le(21+9/4)/32<.73$. From (5), at $s\ge6$,
$$
 R_{7/2}\le(5/6+.19)/2=307/600,\qquad R_{13/4}\le(.75+.115)/2=.4325 .
$$

**At 3.** In dimension six, $64R_3\le21+32(.073)<24$, so the integral numerator is at most 23. Induct from this dimension. If $R_3(P)>.365$ then $R_4(A)>.73-.073=.657$, so $p_A=R_4(A)-R_3(A)>.292$. By (4), $x_A>.115$ and $y\ge.115h$. Table Q2x gives $2R_3(P)\le2/3+.063<.73$.

For the next three bounds, split $A$ itself at a minimum shadow, with lower face $C$ and upper face $D$. Denote the new $h,y$ by $h',y'$.

**At 5/2.** If $R_{5/2}(P)>.263$, then $R_{7/2}(A)>.526-.03=.496$. If $y'\le.22$, H5 gives $2R_{7/2}(A)\le5/6+.158<.992$. Therefore $x_A\ge y'/2>.11$. H3x gives $2R_{5/2}(P)\le307/600+.013<.526$.

**At 9/4.** Suppose $R_{9/4}(P)>.221$ and write $r=R_{13/4}(A)$. By Q5, $r>.442-.024=.418$. If $x_A\ge.06$, Q5x gives $r>.433$, impossible. Thus $y'<.12$, and Q9y gives
$$
 S_D(9/4)\le.106,\quad r\le.428,\quad R_{17/4}(C)>.730.
$$
Hence $C$ has ground size at least six. Also $S_D(9/4)>.836-.75=.086$, so Q9a gives $h'>.27$.
Now $p_C>(.730-.365)/(5/4)=.292$, whence $x_C>.117$ and $x_A\ge h'x_C>.031$. Apply Q5a to get $r>.425$. This forces $S_D(9/4)>.100$, so Q9b gives $h'>.30$. We now have $R_{17/4}(C)>.744$ and $p_C>(.744-307/600)/(3/4)$. Thus $x_C>.152$, $x_A>.045$ and Q5b yields $r>.428$, a contradiction.

**At 2.** At $s=7$, $128R_2\le23+64(.018)<25$ and the numerator is integral. At $s\ge8$ suppose $R_2(P)>3/16$. In each row of the following table an upper bound $d$ on $S_B(1)$ gives $R_3(A)>r=.375-d$. Then
$$
 S_D(2)>2r-2/3,\quad R_4(C)>2r-.073,\quad
 x_C>2(2r-.073-.365)-7/15.
$$
The successive bounds on $h'$ use Q2a, Q2b, Q2c. Multiply by the bounds on $x_C$ to get the last column.

| Starting bound | $d$ | $r$ | $h'$ exceeds | $x_C$ exceeds | $x_A$ exceeds |
|---|---:|---:|---:|---:|---:|
| Q1 | .018 | .357 | .21 | .085 | .017 |
| Q1a | .0134 | .3616 | .23 | .103 | .023 |
| Q1b | .011 | .364 | .24 | .113 | .027 |

Q1c now gives $R_3(A)>.365$, impossible. This proves all five estimates.

Put $R=2^s/m$. Each line gives $2w/m-\log m\ge\log R+L-D_LR$. Use the lines in order on the five successive intervals determined by
$$
 R=3,\ 7/2,\ 49/10,\ 6,\ 149/20,\ 8 .
$$
Lower bounds for the logarithms are $19/12,9/5,229/100,31/12,197/68,3$, by taking powers. At both endpoints of each interval we have
$$
 \log R+L-D_LR\ \ge\ 7/2+(8-R)/100000 .
$$
Concavity gives (3) for $R<8$. [All margins](check_quarter.txt).

## 4. The sparse increment

For $R\ge8$ we prove
$$
 \Delta=2(w(B)+b)-J(a+b)+J(a)\ge r b,\qquad
 r=3.531,\quad\text{or }r=3.65\ \text{when }a\le3b . \tag{6}
$$
Assume $b>0$ since otherwise $\Delta=0$. Write $j$ for a generator class size and $o(j)=2\sum_{i<j}\operatorname{popcount}(i)/j$. Here the sum starts at zero. We have $b$ classes, $\sum j=Nh$, and $O=\sum o(j)\le b(n-\log q)$ when $qh\le b$ and $q$ is a positive integer. See [the class bounds](levels.md#3-thirteen-rational-mixtures).

### 4.1. When the shadow is small

Suppose $h\le1/6$, so $T\ge3b-O$. Put $q=\max(a,6b)$, which satisfies $qh\le b$. When $a\le5b$, we have $m\le q$ and
$$
 J(m)-J(a)\le b\log q+5b\log(6/5).
$$
This follows by writing the increment as $b\log m+a\log(1+b/a)$ and using monotonicity of the second term with its continuous extension at zero. Thus $\Delta/b\ge5-5\log(6/5)>3.65$.

Suppose $a\ge5b$. Then $q\le m$ and $4q\le N$ by $R\ge8$. Shifting the increment to $q$ by convexity of $J$ and using the chord up to $7q/6$ gives
$$
 J(m)-J(a)\le b\log q+7b\log(7/6).
$$
If $h\le1/10$, the normalized cube edge boundary at any dyadic density $z\le h$ is at least $\min(4z,1/4+z)\ge7z/2$ by the [corner bound](../formal/Frankl/HalfProfile.lean). The [untruncated class estimate](../formal/Frankl/RealExpansion.lean) gives $T\ge(7/2)b-O$. In the remaining range we will show
$$
 T\ge3.09b-b(n-\log q). \tag{7}
$$
Either bound gives $\Delta/b\ge5.09-7\log(7/6)\ge5.09-7\cdot51/229>3.531$.

### 4.2. A gain from four truncations

Let $1/10\le h\le1/6$. In the [transfer estimate](levels.md#2-bounding-the-boundary-by-height) we can use the entry rate $1/3$. Indeed for dyadic $u\le1-h$, the normalized boundary profile $\phi$ satisfies $\phi(u)\ge u/3$. Up to $2/3$ we have $\phi(u)\ge u$. Thereafter use symmetry, $\phi(1-u)\ge3(1-u)$ when $1-u\le1/6$ and $\phi(1-u)\ge1/2$ when $1/6\le1-u\le1/3$. Every nonempty level has density at most $1/6$, so its boundary is at least three times its size. Consequently for any $v\ge0$ we have
$$
 T\ge\sum_j P(vj,o(j)),\qquad
 P(t,o)=3\min(1,t)-(1-\tau(t)/3)o,\qquad
 \tau(t)=\min(1,(2-t)_+),
$$
where class sizes in the sum include repetitions.

Choose $k\ge2$ with $2^k\le N/q<2^{k+1}$. Mix heights $1,2^{1-k},2^{-k},2^{-k-1}$ with respective weights $43,22,26,9$ divided by 100. Use $3-o$ in place of the first payment, a lower bound. For each class put $t=j/2^k$. We claim
$$
 \frac{43(3-o)+22P(2t,o)+26P(t,o)+9P(t/2,o)}{100}
     +k-1+t\ \ge\ 3.09 .\tag{8}
$$
The expression is nonincreasing in $o$. For every integer $d\ge0$, $o(j)\le d-1+j/2^d$ by the [binary edge bound](../formal/Frankl/OmissionCost.lean). Use $d=k-2,k-1,k,k+1$ respectively in the next table. The gains are the left side of (8) minus 3 after substitution at $k=2$.

| $t$ | Substitute for $o$ | Left gain | Right gain |
|---|---:|---:|---:|
| $[0,1/2]$ | $k-3+4t$ | 1/10 | 39/400 |
| $[1/2,1]$ | $k-2+2t$ | 39/400 | 59/600 |
| $[1,2]$ | $k-1+t$ | 59/600 | 9/100 |
| $[2,4]$ | $k+t/2$ | 9/100 | 1 |

After substitution the coefficient of $k$ is nonnegative, and each piece is concave in $t$ because the only quadratic terms come from multiplying decreasing affine functions $\tau$ by an increasing affine function. For $t\ge4$ the last substitution gives gain $t/2-1\ge1$. This proves (8). Summing and using the chord for the logarithm on $[2^k,2^{k+1}]$ gives
$$
 T\ge3.09b-(k-1)b-Nh/2^k
 \ge3.09b-b(k-1+N/(q2^k))\ge3.09b-b\log(N/q),
$$
as required in (7). See [the formal four-height calculation](../formal/Frankl/QuarterCuts.lean).

### 4.3. When the shadow is large

Suppose $h\ge1/6$. If $R\ge80$ take $q=\max(a,3b)$. The [long interval argument](levels.md#5-sparse-induction) gives
$$
 T\ge-2O/5,\qquad J(m)-J(a)\le b(2\log q/5+3\log m/5+3/2).
$$
Since $n-\log m\ge5.3$, this yields $\Delta/b\ge2+(3/5)5.3-3/2=3.68$.

In the other intervals use $a\le cb$, $S_B(u)\le d$. As in the [previous increment argument](sharp.md#4-sparse-increments),
$$
 \Delta/b\ge 1+\log R+u-c\log(1+1/c)-d(1+c)R/2 . \tag{9}
$$
For $8\le R\le32$ use $u=3/2$ and the first column of caps below. For $32\le R\le80$ use $u=0$ and the second, which follows from the [level estimates](levels.md#3-thirteen-rational-mixtures). The last row takes precedence if applicable.

| Range | $c$ for $u=3/2$ | $d$ | $c$ for $u=0$ | $d$ |
|---|---:|---:|---:|---:|
| $1/6\le h\le1/5$ | 6 | .021 | 6 | .008 |
| $1/5\le h\le2/9$ | 5 | .0255 | 5 | .01 |
| $2/9\le h\le4/17$ | 9/2 | .0285 | 5 | .01 |
| $4/17\le h\le1/3$ | 17/4 | .03 | 5 | .01 |
| $a\le3b$ | 3 | .03 | 3 | .01 |

For $c=6,5,9/2,17/4,3$ use $\log(1+1/c)\le51/229,5/19,20/69,18/59,5/12$, respectively. Concavity in $R$ reduces (9) to endpoints. Each comparison has slack greater than $.037$ over the relevant value of $r$, using $\log80\ge6.3$. This proves (6).

## 5. Small dimensions and induction

By the [discrete table](levels.md#4-parity-and-the-dense-range), $m\ge10$ requires $s\ge6$. At $s=6$, $m\le19$ and
$$
 2w\ge\max(9m-23,\ 8.5m-17,\ 10m-40).
$$
Use Section 3 at 3, the [earlier half-integral bound](sharp.md#3-the-two-dense-estimates) at $5/2$ and the discrete bound at 4. These suffice by integrality for $11\le m\le19$. At ten rows the lower face has $a\le9$, $8a\le2w(A)+12$ and the upper bound $S_B(3/2)\le.03$ gives $13b\le4w(B)+1$ by integrality. If $w\le34$, these force $a=9,b=1,w(A)=30,w(B)=3$. But $A$ contains a row of size at least four, by uniting two distinct nonempty rows. The sole upper row must contain it, a contradiction. The resulting lower bounds on $w$ for $m=10,\ldots,19$ are
$$
 35,\ 39,\ 43,\ 47,\ 52,\ 56,\ 61,\ 65,\ 70,\ 75.
$$
Each passes the strict power comparison in (3).

Induct on $s$. For $s\ge7$ use Section 3 if $R<8$. Otherwise use (6).

* When $a\le4$, the [small count estimates](truncation.md#5-sparse-families) give $2w(A)\ge J(a)+4(a-1)$ and $2(w(B)+b)\ge J(b)+(4+\log3)b$. We have $J(m)-J(a)-J(b)\le m$ and $4(a-1)+(4+19/12)b>(1+7/2)m$ for $m\ge10$. This proves (3).
* When $5\le a\le9$, the lower bounds on $w(A)$ are $15,18,22,26,30$ in order. See the [five-row argument](sharp.md#5-initial-counts-and-induction) and [triple count](triples.md). The deficit $J(a)+7a/2-2w(A)$ is at most $-5/6,.51,1/3,0,.03$ respectively, using $\log5\le7/3$, $\log7\le17/6$ and $\log3\le317/200$. After six or seven lower rows, $a\le3b$ and the extra $.15b$ in (6) strictly exceeds the deficit. In the other cases $.031b$ suffices since $b\ge1$.
* When $a\ge10$, add (6) to the strict induction hypothesis for $A$, also valid when $b=0$.

This proves (3), including at $R=8$.

## 6. From the internal condition to abundance

A strict counterexample has at least five rows by the [top-row argument](levels.md#6-excluding-equality-and-returning-to-the-original-family). For $5\le m\le9$, let $S$ be the union of all rows, itself a row. At least three rows avoid each point. Their union is a proper row of size at least four. Taking a point in this row and repeating gives another distinct proper row of size at least four. Thus $w\ge |S|+3(m-2)+2$. Also $w\le |S|\lfloor(m-1)/2\rfloor$. These imply the sufficient lower bounds $16,21,26,30,31$ for $m=5,\ldots,9$, each contradicting (1).

For $m\ge10$, (2) and (3) exclude strict failure under (1). Adjoining the empty row when absent preserves strict failure and total size, proving the other convention in (1). Here are the resulting necessary total sizes for hypothetical strict failures, obtained by integer powers.

| Original rows | 1.71 with empty row | 1.71 missing | 7/4 with empty row | 7/4 missing |
|---:|---:|---:|---:|---:|
| 64 | 302 | 307 | 305 | 310 |
| 128 | 667 | 673 | 673 | 678 |
| 731 | 4728 | 4735 | 4757 | 4764 |
| 1024 | 6872 | 6879 | 6913 | 6920 |

The proof uses no lower bound on the size of a counterexample from a separate search.
