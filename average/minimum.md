# A gap of 7/5 for nonempty rows in Frankl's conjecture

**AI research draft without independent human peer review.** [中文证明](minimum-zh.md) · [Lean theorem](../formal/Frankl/ShadowCriterion.lean) · [Verification](verification.md#minimum-shadow)

The [truncation proof](truncation.md) improves the constant to $71/47$ and counts all rows, with the option to adjoin the empty set.

Let $\mathcal F$ be a finite union-closed family of distinct finite sets with at least one nonempty member. Write $m=|\mathcal F\setminus\{\varnothing\}|$ and $w=\sum_{X\in\mathcal F}|X|$. All logarithms are binary unless marked $\ln$. Put $J(x)=x\log x$, with $J(0)=0$.

**Theorem.** If
$$
 \frac wm\le\frac12\log m+\frac75,
 \tag{1}
$$
some element belongs to at least half of **all** members of $\mathcal F$. An equivalent test is $2^{10w}\le m^{5m}2^{14m}$. The mean in (1) counts only nonempty members. The conclusion includes the empty set in the denominator whenever present.

For example, a strict counterexample with 731 members would require $w\ge4494$ if it contains the empty set, or $w\ge4501$ otherwise. The [previous recurrence](classes.md#5-integer-increments) gave 4360. Neither number is by itself an exclusion of size 731.

## 1. The internal condition

For nonempty finite $S$ and $i\in S$ write
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
If every frequency is below one half, then
$$
 \forall S\ne\varnothing,\qquad 6\min_{i\in S}|U_i(S)|<2^{|S|}.
 \tag{2}
$$
Indeed, in case of failure, adjoin the empty set to the internal family $\mathcal F\cap 2^S$. Group the original rows by their parts outside $S$. Their traces on $S$ within each group are union-closed and stable under unions with the internal family. The [local rank bound](../rows/boolean.md) gives mean trace size at least $|S|/2$ in every group. Summing contradicts strict failure. See [the Lean implication](../formal/Frankl/InsideDensity.lean).

We prove $2w\ge J(m)+14m/5$ under the weaker assumption (2). Delete the empty set. This preserves both (2) and union closure. In the proof, the family on a ground $S$ consists of the remaining rows contained in $S$. It may be empty.

For $S\ne\varnothing$ choose $i$ minimizing $|U_i(S)|$. Put $V=S\setminus\{i\}$, $n=|V|$, $N=2^n$, and split into
$$
 A=\mathcal F\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
Write $a=|A|$, $b=|B|$, $m=a+b$, $h=|\uparrow B|=|U_i(S)|$, where $\uparrow B$ consists of supersets in $V$ of rows of $B$. Thus $3h<N$. The family $B$ is union-closed and stable under unions with $A$. The [union image inequality](README.md#1-size-of-a-family-of-unions) gives $ah\le bN$. The total weight is $w(A)+w(B)+b$. We will estimate
$$
 T=2w(B)-nb.
$$
We never require (2) for $B$.

## 2. Two lower bounds for the upper face

**Class sizes.** As in the [generator proof](classes.md#2-level-sets-of-the-generator-weights), take the complements of $B$ in $V$ and their down-closure $K$. We have $|K|=h$. For $y\in K$ let $x(y)$ be the intersection of the complemented rows containing $y$. The $b$ classes with common $x(y)$ have positive sizes $J_X$ summing to $h$. Write $F(j)$ for the number of ones in the binary expansions of $0,\ldots,j-1$. Put
$$
 O=\sum_X\frac{2F(J_X)}{J_X}.
$$
The generator proof, including its integer bounds, gives
$$
 \begin{aligned}
 O&\le(d-1)b+h/2^d &&(d=0,1,\ldots),\\
 O&\le b(n-\log q) &&(q>0,\ qh\le bN),\\
 T&\ge\beta b-O &&(\beta=2).
 \end{aligned} \tag{3}
$$
The first inequality follows by applying $2F(j)/j\le d-1+j/2^d$ to every class. For instance take dimension $n+d$ and index $n$ in [the binary estimate](classes.md#5-integer-increments). For the second use concavity of the logarithm if $b>0$. For $b=0$ all sums vanish.

One can use $\beta=3$ for $6h\le N$ or $\beta=5/2$ for $5h\le N$. In fact the proof only needs $\phi(z)\ge\beta z$ through $z=h/N$, where $\phi(j/2^r)=(rj-2F(j))/2^r$ is the normalized minimum edge boundary. Recall
$$
 \phi(z)\ge z \ (z\le2/3),\quad
 \phi(z)\ge2z\ (z\le1/3),\quad
 \phi(z)\ge3z\ (z\le1/6).
$$
The first two follow by [simultaneous induction](../formal/Frankl/StopProfile.lean), and the third by $\phi(z)=z+\phi(2z)/2$ for $z\le1/2$. Also $\phi(z)\ge1/2$ for $1/6\le z\le1/3$. For $z\ge1/4$ use $2z$ and for $z\le1/4$ use $\phi(2z)=\phi(1-2z)\ge1-2z$. This proves the claim for $5h\le N$.

**The other coordinates.** For $j\in V$ take the increasing event $E_j$ on $2^{V\setminus\{j\}}$ that no member of $A\cup B$ containing $j$ is disjoint from $y$. On $K$ in this face it means $j\in x(y)\setminus y$. A witness in $A$ can be united with any row of $B$ disjoint from $y$ to get a witness in $B$.

Every set in $U_j(S)$ projects, on deleting $i$, to a set in $V$ containing a $j$-row of $A\cup B$. The projection has multiplicity at most two. By minimality its image has at least $h/2$ members. Complementation identifies the sets containing a $j$-row with the complement of $E_j$ in its face. Thus
$$
 2|E_j|+h\le N. \tag{4}
$$

Here we use the entry and transfer arguments of [Long, version 2](https://hexagonmath.org/pdf/2612.08301v2) and the generator weights as in [Aguilera, Section 7.3](https://hexagonmath.org/pdf/2612.08211v1). We give the precise deduction. Let $v(y)=1/J_{x(y)}$ on $K$ and zero elsewhere. This function decreases under inclusion. Write $M=\sum_{y\in K}v(y)|x(y)\setminus y|$. The omissions inside each class form a downset, so $2M\le O$. The sum $D$ of absolute differences of $v$ over cube edges satisfies $T=D-2M$ by summing coordinate differences and then replacing $y$ by $x(y)$.

Suppose $0\le\gamma\le1$ and $\phi(z)\ge\gamma z$ up to $z=1-h/N$. By [the entry estimate](../audit/density-zh.md#2-进入递增事件的代价引理-3), applied to $v\mathbf1_{E_j}$ on each face using (4), the sum of the weights of upper endpoints of edges entering $E_j$ is at least $\gamma\sum_{y\in E_j}v(y)$. Sum over $j$. The [transfer inequality](../audit/density-zh.md#3-从生成元到截断转移引理-4) at truncation zero gives $D\ge2\gamma M$. Consequently $T\ge-(1-\gamma)O$. These steps are [proved together in Lean](../formal/Frankl/FractionalEntry.lean).

For $N\le6h$ both $\gamma=N/(2(N-h))$ and $\gamma=2h/(N-h)$ work. For $z\le2/3$ use $\phi(z)\ge z$. Otherwise $1/6\le h/N\le1-z<1/3$ and $\phi(z)=\phi(1-z)\ge\max(1/2,2h/N)$. We obtain
$$
 (2h-N)O\le2(N-h)T,\qquad (3h-N)O\le(N-h)T. \tag{5}
$$

## 3. Five linear bounds

For $\ell=-1,0,1,2,3$ we claim
$$
 \ell b-T\le\psi_\ell N,\qquad
 (\psi_{-1},\psi_0,\psi_1,\psi_2,\psi_3)
 =\left(\frac1{156},\frac1{32},\frac1{12},\frac16,\frac13\right).
 \tag{6}
$$
For $\ell=1,2,3$ apply (3) with $d=3-\ell$ and $3h\le N$.

For $\ell=0$ and $4h\le N$, take $d=3$. Otherwise (3) with $d=2$ gives $b\le T+h/4$ and $O\le b+h/4$. Substitute into the second inequality in (5) to get $-(4N-8h)T\le h(N-3h)$. Now use $(4h-N)(6h-N)\ge0$.

For $\ell=-1$ divide the range into four parts.

* If $6h\le N$, use $\beta=3,d=5$ to get $-b-T\le h/32$.
* If $N\le6h$ and $4h\le N$, put $c=(N-2h)/(2(N-h))\in[1/3,2/5]$. Then $-T\le cO$. Multiply the two bounds $O\le2b+h/8$ and $O\le3b+h/16$ by $3c-1$ and $1-2c$ respectively and add. This gives
$$
 -b-T\le(4c-1)h/16=\frac{h(N-3h)}{16(N-h)}\le N/156.
$$
The last inequality follows from $468(117h^2-43hN+4N^2)=(234h-43N)^2+23N^2$.
* If $4h\ge N$ and $10h\le3N$, then $-T\le O/3$ by (5). Take $d=4$ to get $-b-T\le h/48$.
* If $10h\ge3N$, use $-T\le O/4$ and $d=5$ to get $-b-T\le h/128$.

Now take any ground of size $s$ and write $m,w$ for the count and total size of its nonempty internal rows. We claim $3m\le2^s$ and
$$
 (s+L)m-2w\le D_L2^s,\qquad
 (D_0,D_1,D_2,D_3,D_4)=
 \left(\frac{367}{4992},\frac9{64},\frac14,\frac5{12},\frac23\right).
 \tag{7}
$$
At $s=0$ we have $m=0$. For $s=n+1$, use $3a\le N$ by induction and $3b\le3h\le N$. The expression on the left of (7) splits into
$$
 (n+L+1)a-2w(A)+(L-1)b-T.
$$
For $L=4$ use the bound with index 4 for $A$, plus $a\le N/3$ and (6). For $L=3,2,1,0$ use $D_L=(D_{L+1}+\psi_{L-1})/2$. This proves all five bounds simultaneously.

## 4. When the density is at least one twenty-fifth

For $m>0$ write $z=2^s/m$. By (7),
$$
 \frac{2w}m-\log m\ge\log z+L-D_Lz.
$$
Use $L=2$ on $[3,10]$, $L=1$ on $[10,149/10]$ and $L=0$ on $[149/10,25]$. By concavity it suffices to check the endpoints. The following lower bounds follow by raising to integer powers.
$$
 \log 3\ge19/12,\qquad\log10\ge33/10,\qquad
 \log(149/10)\ge113/29,\qquad\log25\ge65/14 .
$$
Substitution gives at least $14/5$ on each interval. The [six exact margins](minimum-check.txt) include $23/18560$ and $1649/1447680$ at the common endpoint $149/10$.

## 5. The sparse case

Complete the proof of $2w\ge J(m)+14m/5$ by induction on $s$. If $m=0$ the result holds. If $2^s\le25m$, Section 4 applies. Otherwise use the same split with $s=n+1$. For $b=0$ apply induction to $A$. For $b>0$ we will show
$$
 2(w(B)+b)\ge J(a+b)-J(a)+\frac{283}{100}b. \tag{8}
$$
Adding the inductive bound for $A$ then suffices.

If $5h\le N$, put $q=\max(a,5b)$. By $qh\le bN$ and (3) we have $2w(B)\ge b(\log q+5/2)$. By convexity of $J$, shift the starting point of the increment to $q$ and use the chord on $[q,4q/3]$. This gives $J(a+b)-J(a)\le b\log q+4b\log(4/3)$. Use $2+5/2-4(2-19/12)>283/100$.

If $5h\ge N$, put $q=\max(a,3b)$. Then $qh\le bN$ and (5) gives $T\ge-3O/8$. Consequently
$$
 2w(B)\ge b\left(\tfrac38\log q+\tfrac58 n\right).
$$
We use a different estimate of the increment,
$$
 J(a+b)-J(a)\le b\left(\tfrac38\log q+\tfrac58\log(a+b)+\tfrac{13}9\right).
 \tag{9}
$$
To see this, subtract $\tfrac58 b\log(a+b)$ from the left. The remainder is the weighted sum, with coefficients $3/8$ and $5/8$, of $J(a+b)-J(a)$ and $a\log(1+b/a)$, the latter zero at $a=0$. Both increase with $a$, by convexity of $J$ and concavity of $\log$ respectively. Replace $a$ by $q$. It remains to show
$$
 (q+3b/8)\log(1+b/q)\le 13b/9 .
$$
For $0\le t\le1/3$, $\ln(1+t)\le t/(1+3t/8)$ by comparing derivatives using $(1+3t/8)^2\le1+t$. Take $t=b/q$ and use $1/\ln2<13/9$. This proves (9). Since $25m\le2^{n+1}$ we have $n-\log m\ge51/14$, and $2+(5/8)(51/14)-13/9>283/100$. This proves (8).

Finally equality in $2w\ge J(m)+14m/5$ for $m>0$ would give $2^{10w}=m^{5m}2^{14m}$. Thus $m=2^k$ and $10w=5km+14m$, forcing $5\mid m$, impossible. This proves the inclusive test (1).

## 6. A limit of the internal condition

In the [six-point enumeration](minimum.txt) every nonempty family of nonempty rows satisfying union closure and (2) has $w/m-\tfrac12\log m>2$. This does not extend to all dimensions.

Take an increasing family $P$ on $r$ points with $3|P|<2^r$ and form
$$
 \mathcal H=\{X\cup Y:X\in P,\quad \varnothing\ne Y\subseteq [t]\}
$$
on disjoint grounds. This is union-closed and satisfies (2). If $S$ has a new point, choose it as $i$. The old part of a set in $U_i(S)$ must belong to $P$. Restricting an increasing family to a smaller ground cannot increase its density, by freely adding omitted coordinates. Hence the proportion is at most $|P|/2^{r+1}<1/6$. If $S$ lies in the old ground it has no internal row. The same conclusion holds with unused points by choosing one of them.

For $P=\{12,123,124,1234,134\}$ in digit notation and $t=5$, this gives $m=155,w=865$ and gap $1.94258\ldots$. More generally the gap equals
$$
 \frac{w(P)}{|P|}-\tfrac12\log|P|
 +\frac{t2^{t-1}}{2^t-1}-\tfrac12\log(2^t-1).
$$
The last two terms sum to $o(1)$ as $t\to\infty$. Taking the [increasing examples](classes.md#3-approaching-the-infimum) with $3|P|+1=2^r$ shows that (2) and union closure alone cannot force a universal gap larger than $1+\tfrac12\log3=1.79248\ldots$. These examples have abundant elements. They only bound what can follow from the internal condition.

## 7. Exact infimum for increasing families

Fix an arbitrary nonnegative integer $M$. Consider all nonempty finite grounds and all increasing families $\mathcal H$ on them with more than $M$ rows and satisfying (2). In this class
$$
 \inf\left(\frac{w(\mathcal H)}{|\mathcal H|}-\frac12\log|\mathcal H|\right)
 =1+\frac12\log3, \tag{10}
$$
and the infimum is never attained.

**Lower bound.** For each coordinate $i$, adding $i$ injects the rows missing it into the rows containing it. On the full ground $V$, the latter rows form exactly $U_i(V)$. Thus (2) implies $3|\mathcal H|<2^{|V|}$. As $\uparrow\mathcal H=\mathcal H$, the [strict one-third inequality](classes.md#1-up-closure-density-at-most-one-third) applies.

**Upper bound.** The last two terms in Section 6 equal
$$
 \frac{t}{2(2^t-1)}+\frac12\log\frac{2^t}{2^t-1}\le\frac2t\qquad(t\ge4).
$$
Indeed $t^2\le2^t$ by induction, and $\tfrac12\log((x+1)/x)\le 1/(x+1)$ for $x\ge3$ by $\ln(1+u)\le u$ and $\ln 2>2/3$. Choose $r=2t$ and the increasing family with $3|P|+1=2^{2t}$ and $2w(P)=(2t+2)|P|$. By the same logarithm bound its gap is at most $1+\tfrac12\log3+2^{-2t}$. The product in Section 6 is increasing, has at least $t$ rows and has gap at most $1+\tfrac12\log3+3/t$. We can make $t$ larger than $M$ and the last error as small as desired.

**Equivalent recursive test.** For any family on a nonempty finite $V$, even without union closure, (2) holds if and only if one can delete a coordinate $i$ with $6|U_i(V)|<2^{|V|}$ and the rows missing it satisfy (2) on the remaining coordinates. In fact every deletion satisfying the inequality works when (2) holds. Necessity follows by restriction. Conversely, for any $S\subseteq V$ containing $i$, every member of $U_i(S)$ extends in $2^{|V|-|S|}$ ways into $U_i(V)$. Thus the same $i$ works in $S$. Other subgrounds use the recursive hypothesis. Unused points outside $V$ have empty upper family. The process ends on the empty ground. This proves the product construction by adding one new coordinate at a time.

**Verification scope.** The main theorem, (2) through (9) in the cases used, the integer comparison, the recursive test and (10) are proved in Lean. [ShadowLift](../formal/Frankl/ShadowLift.lean) gives the equivalence, [ShadowProduct](../formal/Frankl/ShadowProduct.lean) constructs the sequence by stacking faces and [ShadowBarrier](../formal/Frankl/ShadowBarrier.lean) proves (10) for every cutoff $M$. See [the independent checks](verification.md#increasing-families). Equation (10) gives an upper limit for arguments using only union closure and (2). The sharp infimum without monotonicity remains undetermined here. The general conjecture remains open.
