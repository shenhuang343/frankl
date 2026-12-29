# A mean size test with additive constant 15/8

**AI research draft without independent human peer review.** [中文证明](weighted-zh.md) · [Lean theorem](../formal/Frankl/FifteenEighths.lean) · [Independent arithmetic](check_weighted.py) · [Verification](verification.md#fifteen-eighths)

[Preprint and citation](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html) · [Hexagon 2612.11168v1](https://hexagonmath.org/2612.11168v1) · [PDF](../docs/frankl-mean-15-8-v1.pdf)

Let $P$ be a finite union-closed family of distinct finite sets, called rows, with at least one nonempty row. Write $m=|P|$, $w(P)=\sum_{X\in P}|X|$. Logs are binary, $J(x)=x\log x$ and $J(0)=0$. Decimals in inequalities are rational numbers.

**Theorem.** If
$$
 \boxed{\quad\frac{w(P)}m\le \frac12\log m+\frac{15}8\quad}
 \qquad\Longleftrightarrow\qquad
 2^{8w(P)}\le m^{4m}2^{15m},
 \tag{1}
$$
some element occurs in at least half the rows. In (1) we may also use $m=|P\cup\{\varnothing\}|$, with the conclusion still referring to $P$.

At 731 rows a hypothetical counterexample would therefore have total size at least 4,848, or 4,856 if the empty row is missing. The [11/6 criterion](adjacent.md) gave 4,818 and 4,825. This is a statement about total size. The general Frankl conjecture remains open.

The new step is to keep track of the incidences on a fixed set of columns during the deletion argument. The columns can be chosen **after** fixing the whole deletion order. Charging a fifth of a trace expression improves four sparse estimates. Two choices of the reference columns give complementary inequalities on the same three faces.

[Lean](../formal/Frankl/FifteenEighths.lean) proves the implication from the same [90 local estimates](refinement.md) used in the exact internal mean theorem, including all 88 regions of the final calculation. Deriving those estimates and verifying their 5,069 certificate leaves are external to Lean. The proof here does not use a lower bound of 731 on the number of rows.

## 1. Three faces and the initial inequalities

Assume **strict failure**, meaning that every element occurs in fewer than half the rows. Set
$$
 E(H)=2w(H)-J(|H|),\qquad K(H)=4|H|-E(H),\qquad P_V=P\cap2^V.
$$
Our target is $K(P)<m/4$. We first record why $m\ge39$ suffices as the starting point.

The [short-count argument](adjacent.md#1-setup-and-a-short-count-reduction) gives $m\ge31$. If a smaller example than 39 exists, take one of minimum size. Project to one representative of each of its $n$ distinct nonzero columns. The projection preserves all $m$ rows and strict failure. With $d_0=\lfloor(m-1)/2\rfloor$ the same argument gives $2n+(m-d_0)\le 2d_0+2$. Its total size $w'$ is at most $nd_0$. For $m=31,\ldots,38$ the corresponding upper bounds on $6w'$ are
$$
 720,\ 630,\ 768,\ 768,\ 918,\ 816,\ 972,\ 972 .
$$
Each gives $2^{6w'}\le m^{3m}2^{11m}$, contradicting the earlier criterion. See [WeightStart](../formal/Frankl/WeightStart.lean).

Choose $k$ with $7m/4\le N=2^k\le7m/2$. For example take $k=\lfloor\log(7m)\rfloor-1$. The number of used columns is at least $k+2$ by the [width argument](../formal/Frankl/AdjacentBound.lean), comparing the sum of column counts with the 7/4 bound.

Use the [minimum-shadow deletion](signed.md#2-which-increments-suffice). In a nonempty current set of columns $S$, choose $i$ minimizing the number of $Y\subseteq S$ with $i\in X\subseteq Y$ for some row $X\in P$. Delete $i$ and retain the rows inside $S\setminus\{i\}$. Stop at $k$ columns. Denote the last three sets of columns in reverse order by
$$
 V,\quad W=V\cup\{i\},\quad U=W\cup\{j\},\qquad |V|=k.
$$
Write $A=P_V$, $B=P_W$, $C=P_U$ with counts $X,Y,Z$ and deficits $a,b,c$. Write $g=K(P)$. Thus $0\le X\le Y\le Z\le m$.

All restricted families inherit the [internal condition](truncation.md#1-internal-rows). For a face $H$ of size $s$ we use
$$
 \begin{array}{ll}
 s\ge10 &: K(H)\le .456s,\\
 s\le9 &: 39s\le9m,\qquad K(H)\le(23/195)m.
 \end{array} \tag{2}
$$
Indeed the [internal mean theorem](refinement.md) gives $E(H)/s>28/15+\log(16/5)>3.544$. For the second line use $K(H)\le23/5$ from [AdjacentRows](../formal/Frankl/AdjacentRows.lean) and $m\ge39$. We apply these alternatives to $A$ and $B$.

For both adjacent pairs $(X,Y,N,a,b)$ and $(Y,Z,2N,b,c)$ retain [the earlier linear bound (4) and estimates (6)–(9)](adjacent.md#2-two-nested-sets-of-columns). The linear bound is used only when the smaller count is at least ten. We give the precise rules for these estimates in Section 5.

## 2. A fixed set of reference columns

Fix a nonempty subfamily $D\subseteq P_L$ on columns $L$. On every intermediate face $H$ containing $D$ define
$$
 Q(H)=2\sum_{R\in H}|R\cap L|+J(|H|)-2|H|\log |D|.
$$
Strict failure implies
$$
 Q(P)\le |L|m+J(m)-2m\log |D|. \tag{3}
$$
Suppose a deletion reduces $H$ to $H'$ with sizes $s+t$ and $s$. Then
$$
 Q(H)-Q(H')\ge J(s+t)-J(s)-J(t). \tag{4}
$$
To see this, group the $t$ removed rows by their part outside $L$. Within each group the traces on $L$ are union-closed and stable under unions with $D$. Indeed those unions stay in $H$ and still contain the deleted column. A group of $e>0$ rows has total trace size at least $e(2\log|D|-\log e)/2$ by the [relative inequality](README.md). Sum using $e\le t$. The empty sum gives (4) also at $t=0$.

Let $M$ be the size of the smaller Boolean cube at a deletion. Write $v=M/(s+t)$ when $s+t>0$. The following table gives rates for the increments of $E$ and $E+Q/5$ when adding back the removed rows. All bounds on $v$ can be read after multiplication by $s+t$.

| $v$ at least | $h_0$ for $E$ | $r$ for $E+Q/5$ |
|---:|---:|---:|
| 7 | 3.9416 | 4.68 |
| 8 | 4 | 4.72 |
| 10 | 4 | 4.77 |
| 12 | 4 | 4.81 |

The increment in either column is at least the indicated rate times $t$. The first column of rates follows from [the earlier table](adjacent.md#3-bounds-at-a-deletion) at reciprocal densities 13.5 and 16. Sections 3 and 4 prove the weighted column.

For any row of this table with threshold $v_0$ satisfying $v_0m\le4N$, the same row applies at every deletion down to and including the step that lands on $C$. Sum along this path. This gives
$$
 g\le c+(4-h_0)(m-Z),\qquad
 g\le c+(4-r)(m-Z)-\tfrac15(Q(C)-Q(P)). \tag{5}
$$
The first bound holds even if $C$ is empty. The deletion choices use only the original family and current columns, so the same path works for all $D\subseteq C$ and all applicable table rows. See [TracePotential](../formal/Frankl/TracePotential.lean) and [TraceSteps](../formal/Frankl/TraceSteps.lean).

For $u>0$ let
$$
 R(u)=2Z\log(Z/u)+2m\log(u/m)-m\log(N/m).
$$
Use $(D,L)=(A,V)$ and $(B,W)$ in turn, whenever the indicated reference family is nonempty. Then
$$
 \begin{aligned}
 Q(C)-Q(P)&\ge 4Z-c+R(X)-2((Z-Y)+(Z-X)),\\
 Q(C)-Q(P)&\ge 4Z-c+R(Y)-2(Z-Y)-m.
 \end{aligned} \tag{6}
$$
The two lines refer to their own choices of $Q$. Among the rows of $C$, at most $Z-X$ contain $i$, and precisely $Z-Y$ contain $j$. Subtract those upper bounds on incidences from $w(C)$ for the first line. For the second line subtract only $Z-Y$ and use $|W|=k+1$ in (3), which accounts for the extra $m$. Substitution yields (6). This is [DoubleTrace](../formal/Frankl/DoubleTrace.lean).


## 3. Weighted increments away from the finite table

For one deletion use the letters $D_0,D_1$ for its lower face and its upper face after stripping the column. They have sizes $s,t$, respectively. Put $n=\log M$, $T=2w(D_1)-nt$ and $h=|\uparrow D_1|/M$. The minimum-shadow rule gives $h\le1/3$, $sh\le t$, and the control of omission events used in [the sparse estimates](signed.md#4-uniform-estimates-for-sparse-faces). In view of (4), it suffices to show
$$
 L(s,t)+rt\le 2(w(D_1)+t),\qquad
 L(s,t)=\tfrac45(J(s+t)-J(s))+\tfrac15 J(t). \tag{7}
$$
At $t=0$ this is automatic. Assume $t>0$.

**Many retained rows.** If $s\ge6t$, convexity of $J$ gives
$$
 J(s+t)-J(s)-J(t)\ge(7\log7-6\log6)t>4.1t.
$$
Each $r$ is at most $h_0+.82$, so the unweighted rates and (4) suffice.

**Large $v$.** Suppose $v\ge64$. We prove (7) with $r=4.81$ in all three shadow ranges. We use the following consequences of [the unweighted argument](signed.md#4-uniform-estimates-for-sparse-faces).

* For $h\le1/11$, let $q=\max(s,6t)$. Then $T\ge(15/4)t-t(n-\log q)$.
* For $1/11\le h\le1/6$, any $q>0$ with $32q\le M$ and $qh\le t$ gives $T\ge(18/5)t-t(n-\log q)$. Take $q=\max(s,6t)$ when $s\ge2t$, and $q=2(s+t)$ otherwise. Both conditions follow from $M\ge64(s+t)$, $sh\le t$ and $h\le1/6$.
* For $1/6\le h\le1/3$, put $q=\max(s,3t)$. Then $T\ge-(2/5)t(n-\log q)$.

In the first two ranges it is enough to prove $L(s,t)\le t(\log q+.79)$. At $q\ge\max(s,6t)$ use $J(s+t)-J(s)\le t(\log q+8/5)$, so the added term is at most $32/25-\log(6)/5<.79$. For $s\le2t$ and $q=2(s+t)$ use $s\log(1+t/s)\le(25/19)t$ and $\log t\le\log(s+t)$. We take the continuous limit at $s=0$.

In the third range we use
$$
 L(s,t)\le t\left(\tfrac25\log q+\tfrac35\log(s+t)+.79\right). \tag{8}
$$
For $(x,y)=(3,3.2),(3.2,3.6)$, whenever $xt\le q$ and $s\le yt$ the excess per row in (8) before adding .79 is bounded by
$$
 \tfrac15\log(1+y)+\tfrac45 y\log(1+1/y)-\tfrac25\log x<.79.
$$
This covers $s\le3.6t$. For $s\ge3.6t$ use the [earlier log estimate](../formal/Frankl/LevelIncrement.lean)
$$
 J(s+t)-J(s)\le t\left(\tfrac25\log q+\tfrac35\log(s+t)+\tfrac32\right).
$$
The excess is at most $6/5-(2\log3.6+3\log4.6)/25<.79$. Finally $n-\log(s+t)\ge6$ and $2+(3/5)6-.79=4.81$. This proves (7). See [EntropyFifth](../formal/Frankl/EntropyFifth.lean) and [RemoteBoost](../formal/Frankl/RemoteBoost.lean).

## 4. The finite intervals

It remains to handle $s/t\le6$ and $7\le v\le64$. For a row $[x,y]$ of the next table with $xt\le s\le yt$, we have
$$
 L(s,t)\le t(\log(s+t)+p),\qquad
 p=\tfrac45 y\log(1+1/y)-\tfrac15\log(1+x).
$$
This follows by expanding $J$ and using monotonicity of $u\log(1+1/u)$. Use $h\le1/3$ and $xh\le1$ to select [the score estimates](signed.md#5-the-remaining-local-estimates) $ut-T\le D_u M$.

| $x$ | $y$ | $D_{3/2}$ | $D_1$ | $D_0$ |
|---:|---:|---:|---:|---:|
| 0 | 2 | .03 | .018 | .0068 |
| 2 | 3.25 | .03 | .018 | .0068 |
| 3.25 | 3.8 | .03 | .018 | .0068 |
| 3.8 | 4 | .0296 | .018 | .0068 |
| 4 | 4.1 | .0294 | .018 | .0068 |
| 4.1 | 4.25 | .0283 | .018 | .0068 |
| 4.25 | 4.4 | .02685 | .018 | .0068 |
| 4.4 | 4.5 | .02685 | .018 | .0068 |
| 4.5 | 5 | .02436 | .0163 | .0068 |
| 5 | 6 | .02065 | .01209 | .0058 |

Since $M\le v(1+y)t$, (7) follows once
$$
 2+\log v+u-p-D_u(1+y)v\ge r .
$$
For each row of the preceding table, test this at both endpoints in the following five intervals. Concavity in $v$ gives the whole interval. At a shared endpoint the interval starting there gives the higher rate if needed.

| $v$ | $u$ | $r$ |
|---:|---:|---:|
| $[7,8]$ | 1.5 | 4.68 |
| $[8,10]$ | 1.5 | 4.72 |
| $[10,12]$ | 1 | 4.77 |
| $[12,18]$ | 1 | 4.81 |
| $[18,64]$ | 0 | 4.81 |

The [rational checks](check_weighted.py) use integer powers to bound all logarithms. The [Lean proof of the interval test](../formal/Frankl/FifthBands.lean) and [all ten cases](../formal/Frankl/FifthGrid.lean) also cover the cases of Section 3.

## 5. Completing the linear calculation

We specify the calculation so it can be repeated without a numerical optimizer. In each of the four intervals for $N/m$ with endpoints $7/4,2,5/2,3,7/2$, use the corresponding row of (5). In each interval separate the three cases $X\ge10$, $X\le9<Y$ and $Y\le9$. These cases need no lower bound on $Z$. The remaining cuts are on
$$
 N/m,\qquad X/m,\qquad Y/m,\qquad 2N/Y,\qquad 4N/Z
$$
in this order of indices, numbered from zero. Always read a cut as two weak inequalities after cross multiplication. This convention includes a zero denominator on the side with no finite upper bound.

For either adjacent pair use $(u,v,D,e,f)=(X,Y,N,a,b)$ or $(Y,Z,2N,b,c)$. We use the following forms.

* The count bound [from (4)](adjacent.md#eight-affine-consequences) is $u+\lambda(v-u)\le A m+B D$ with coefficients from that table, using its row for $D/m$.
* Given $Lv\le2D$, use $f-e\le(4-r_0)(v-u)$ from [the rate table](adjacent.md#3-bounds-at-a-deletion) for a threshold at most $L$. If $L\ge8$ one may also use $f-e\le.13(v-u)+.074u$.
* When $Lv\le2D\le Uv$, use
$$
 f-e\le p u+q v+sD.
$$
For $i>0$, $T_-=1.44269<1/\ln2<T_+=1.4427$, sufficient checks are
$$
 p\ge\log i-1/2-T_-,\qquad
 \tfrac2j(1/2-q-\log(j/2))\le s-.03-T_+/i
 \quad(j=L,U).
$$
This is the [chord and tangent estimate](../formal/Frankl/SliceChords.lean) for the adjacent deficits.

For (6) with $Lm\le u\le Um$ and $0<L<U$, take any $i,d>0$. The lower tangent for $Z\log(Z/u)$ with ratio $i$, the upper tangent to $\log(N/m)$ at $d$ and the chord of $\log(u/m)$ give
$$
 R(u)\ge p u+q Z+sN+t m
$$
whenever
$$
 \begin{aligned}
 q&\le2(\log i+T_-),& s&\le -T_+/d,\\
 (p+2T_+i)j+s_0&\le2\log j \quad(j=L,U),&
 s_0&=t+\log d-T_- .
 \end{aligned}
$$
Indeed $Z\log(Z/u)\ge(\log i+T_-)Z-T_+i u$ and $m\log(N/m)\le(\log d-T_-)m+(T_+/d)N$. The endpoint tests bound the remaining affine function by the chord. See [TraceLines](../formal/Frankl/TraceLines.lean).

The [tree](weighted.json) lists successive cuts and the inequalities used at each leaf. A node is an axis number, a rational cut, and the two subtrees in increasing order. At a leaf the keys identify rows in [the checker](check_weighted.py). The letters a and b in the keys select the first and second adjacent pairs. A and B select the two lines of (6). Numerical suffixes on the plane and trace estimates specify $i$. For the trace estimates $d$ is the midpoint of the current $N/m$ interval.

Put every row in the form linear expression $\le0$ in $(N,X,Y,Z,a,b,c,g,m)$. Solve for positive multipliers yielding the coefficients of $g$ in the first eight positions. The resulting inequality is $g\le\gamma m$. At leaves marked with an exclamation point, solve instead for the complete coefficient vector of $m$, contradicting $m>0$. All products and sums are checked as rational equalities. There are 5 infeasible leaves and 83 direct estimates. In the latter the largest coefficient is
$$
 \frac{672581590766478031}{2696638270559026250}<\frac14 .
$$
[TraceCover](../formal/Frankl/TraceCover.lean) checks coverage by successive splits. [WeightedRoot](../formal/Frankl/WeightedRoot.lean) proves $g<m/4$ using those cases. This gives (1) by contraposition. Adjoining the empty row preserves strict failure, union closure and total size. The [last Lean file](../formal/Frankl/FifteenEighths.lean) includes both conventions and the two integer lower bounds.
