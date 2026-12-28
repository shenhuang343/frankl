# A gap of more than one above Reimer's bound for Frankl counterexamples

**AI research draft without independent human peer review.** [中文证明](cone-zh.md) · [Lean theorem](../formal/Frankl/LargeGap.lean) · [Verification](verification.md#cone-gap)

The [two-line argument](lines.md) raises the constant to $53/48$. The up-closure estimates and the rounding procedure used there are given below.

Let $\mathcal F$ be a finite union-closed family of distinct finite sets with at least one nonempty member. Call its members rows and its elements columns. Put $m=|\mathcal F|$ and $w(\mathcal F)=\sum_{X\in\mathcal F}|X|$. All logarithms are binary, with $0\log 0=0$. Set
$$
 c=\tfrac32\log 3-\tfrac43=1.0441104177\ldots,\qquad
 d=11-6\log 3=1.4902249956\ldots .
$$

**Theorem 1.** If
$$
 \frac{w(\mathcal F)}m\le \tfrac12\log m+c+\frac d m,
 \tag{1}
$$
some element occurs in at least half the rows. There is no restriction on the number of rows or columns. One can also adjoin the empty set first and use the new cardinality in (1).

For example, with 731 rows the sufficient condition applies through total size 4,242. The [previous one-fifth gap](gap.md) applies through 3,623. For $m\ge5$ the test (1) has an exact integer form
$$
 2^{6w(\mathcal F)+8m}\le 2^{66}m^{3m}3^{9m-36}.
 \tag{2}
$$
The choice of 731 is illustrative. The proof needs no lower bound on counterexample size, numerical certificate or conditional entropy input. The general conjecture remains open.

## 1. A condition on every subset of columns

For any nonempty finite $S$ and $i\in S$, write
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
Consider the condition
$$
 \text{for every nonempty } S,\quad
 6|U_i(S)|<2^{|S|}\ \text{for some }i\in S .
 \tag{3}
$$
Every strict counterexample satisfies (3). Otherwise fix a violating $S$ and group the rows by their part outside $S$. In each group the traces on $S$ form a union-closed family $R$ stable under unions with $\mathcal F\cap2^S$. The [local rank inequality](../rows/boolean.md) gives $\sum_{X\in R}(2|X|-|S|)\ge0$. Summing over the groups, the mean degree on $S$ is at least half the family size. The [formal proof](../formal/Frankl/InsideDensity.lean) includes the case where the empty set is absent.

**Theorem 2.** Suppose $\mathcal F$ is union-closed and satisfies (3). For every finite $S$, the internal family $P=\mathcal F\cap2^S$ with $m=|P|\ge3$ satisfies
$$
 w(P)\ge G(m),\qquad G(x)=\tfrac12x\log x+cx+d .
 \tag{4}
$$
Here $m$ has been reassigned to the internal family. This family retains just the original rows contained in $S$. It can have abundant elements.

To deduce Theorem 1, any strict counterexample has at least five members. Otherwise each degree is at most one, so every nonempty row equals its union with any other row. This leaves at most one nonempty row and each of its elements is abundant. Apply (4) on the entire ground. When $m\ge5$, equality $w=G(m)$ would give equality in (2), impossible since only the right side is divisible by 3. Thus $w>G(m)$. Adjoining the empty set preserves union closure and strict failure.

## 2. The face containing a selected column

Choose $i$ by (3) and write $V=S\setminus\{i\}$. Split into
$$
 A=\mathcal F\cap2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
Put $a=|A|$ and $b=|B|$. Then $m=a+b$ and $w(P)=w(A)+w(B)+b$. Also $B$ is union-closed and $X\cup Y\in B$ for $X\in B,Y\in A$. Suppose $b>0$. Let $\uparrow B$ be the family of subsets of $V$ containing a row of $B$. By (3) and the [union image inequality](README.md#1-size-of-a-family-of-unions),
$$
 3|\uparrow B|<2^{|V|},\qquad a|\uparrow B|\le b\,2^{|V|}.
$$
Hence $q=\max\{a,3b\}$ satisfies $q|\uparrow B|\le b\,2^{|V|}$. In fact we can replace $a$ in the second inequality by $|A\cup B|$ since $B$ is stable under unions with the entire projection.

Write $F(k)$ for the number of ones in the binary expansions of $0,\ldots,k-1$. For every integer $r\ge0$ we have
$$
 L_r(q):=r+1-\frac{2^r}{q}\le\frac{w(B)+F(b)}b .
 \tag{5}
$$
Indeed use [Reimer's rising map](README.md#2-rising-intervals) on $B$. The disjoint intervals $[X,f(X)]$ are in $\uparrow B$. With $\ell_X=|f(X)\setminus X|$, this gives $\sum_X2^{\ell_X}\le b\,2^{|V|}/q$. The complements of the upper endpoints form a downset, so $\sum_X|V\setminus f(X)|\le F(b)$. Sum the elementary inequality $1+j\le2^j$ for integers $j=r+\ell_X-|V|$ to get (5). This argument only requires union closure of $B$ and the bound on its up-closure.

## 3. The gain at density one third

**Lemma.** For any nonempty union-closed $B\subseteq 2^V$ of size $b$ and integer $q\ge3b$ with $q|\uparrow B|\le b\,2^{|V|}$,
$$
 w(B)\ge \tfrac12b\log b+\tfrac53 b+\tfrac12b\log\frac{q}{3b}.
 \tag{6}
$$

First evaluate the left side of (5) at $q=3b$. Choose $M=2^k\le b<2M$ and put $t=b-M$. The chord of $x\log x$ on $[M,2M]$ gives
$$
 T=\tfrac12kb+t\ge\tfrac12 b\log b.
$$
Also $F(b)=F(M)+F(t)+t=T-\Phi_M(t)/2$ with $\Phi_M(t)=kt-2F(t)$. Use the [binary edge bounds](../stability/README.md#3-binary-edge-counts) as follows.

* If $3b\le4M$, then $3t\le M$, so $\Phi_M(t)\ge2t$. With $r=k+2$, the difference $bL_r(3b)-F(b)-T-5b/3$ is at least $(b-M)/3$.
* If $3b\ge4M$, then $3(M-t)\le2M$, so $\Phi_M(t)=\Phi_M(M-t)\ge M-t$. With $r=k+3$, the same difference is at least $(2M-b)/6$.

Next increase the multiplier from $3b$ to $q$. When $n\ge3$,
$$
 \tfrac12\log((n+1)/n)\le1/(n+1)
$$
by $\ln(1+1/n)\le1/n$ and $\ln2\ge2/3$. If $2^r\ge n$, then $L_r(n+1)-L_r(n)=2^r/(n(n+1))\ge1/(n+1)$. Otherwise
$$
 L_{r+1}(n+1)-L_r(n)=1-\frac{(n-1)2^r}{n(n+1)}\ge\frac2{n+1}.
$$
Keeping or increasing $r$ at each step gives the last term of (6) by summation. See [RankTransfer](../formal/Frankl/RankTransfer.lean) and [ThirdCone](../formal/Frankl/ThirdCone.lean).

## 4. Cost of the split

Write $J(x)=x\log x$. Since $0\le a\le q$ and $3b\le q$, convexity gives
$$
 \begin{aligned}
 J(a+b)-J(a)&\le J(q+b)-J(q)\\
 &\le \tfrac{3b}q\big(J(4q/3)-J(q)\big)\\
 &= b\log q+4b\log(4/3).
 \end{aligned}
$$
The first inequality uses the chord on $[a,q+b]$ at both $a+b$ and $q$. The second uses the chord on $[q,4q/3]$ at $q+b$. Subtracting from (6) gives
$$
 w(B)+b\ge\tfrac12(J(a+b)-J(a))+c b=G(a+b)-G(a),
 \tag{7}
$$
since $1+5/3-\tfrac12\log3-2\log(4/3)=c$. See [WeightSecants](../formal/Frankl/WeightSecants.lean).

## 5. Base cases and induction

For every nonempty row $X$ apply (3) to $S=X$. Each $U_i(X)$ contains $X$, so $|X|\ge3$. When $m\ge3$ there are at least two distinct nonempty rows, whose union has size at least four. Thus $w(P)\ge3m-2$, enough at $m=3,4$ since $G(3)=7$ and $G(4)=29/3$. The chain $\varnothing,\{1,2,3\},\{1,2,3,4\}$ satisfies (3) and attains equality in (4). It has abundant elements.

Induct on $|S|$. For $m\ge5$ split as in Section 2. When $b=0$, apply induction directly to $A$. When $b>0,a\ge3$, add (7) to $w(A)\ge G(a)$. We continue to use (3) on subsets of the original ground at every step.

It remains to handle $a\le2$. The minimum nonempty row size gives $w(A)\ge J(a)/2+2(a-1)$ by checking $a=0,1,2$. Also $J(m)-J(a)-J(b)\le m$ by the upper bound one on binary entropy. From (6),
$$
 w(P)-G(m)\ge
 2(a-1)+\tfrac83 b-(\tfrac12+c)m-d
 \ \ge\ b+a/3-7/2>0.
$$
Here $c\le7/6$, $d\le3/2$, $m\ge5$ and $a\le2$. The constant estimates follow from $19/12\le\log 3\le8/5$, checked by $2^{19}\le3^{12}$ and $3^5\le2^8$. This completes the induction.

## 6. Under internal sparsity alone

The earlier [one-fifth estimate](gap.md) also applies under the weaker condition $3|\mathcal F\cap2^S|\le 2^{|S|}$ for $|S|\ge2$. For these families one can replace one fifth by one quarter if $m=2^k\ge5$. Let $H$ be the downset of complements after rising and put $E=m\log m-2w(H)$. If $E\ge m/2$, use $w(\mathcal F)+w(H)\ge m\log m$. Otherwise [equal-size stability](../stability/README.md) gives a size-$m$ subcube at symmetric difference at most $E$ from $H$. Since $H$ is a downset, setting the fixed bits to zero can only increase the intersection. Thus some $2^S$ has at most $E/2$ rows missing from $H$. The [short-interval estimate](gap.md) gives
$$
 w(\mathcal F)+w(H)-m\log m\ge m/3-E/2 ,
$$
so the gap in this case is at least $1/3$. The [Lean proof](../formal/Frankl/PowerGap.lean) is independent of Theorem 1.

## 7. Keeping integer rounding

Using (5) at every split yields a separate numerical bound on total size. Start with $D(0),\ldots,D(4)=0,0,3,7,10$. For $m\ge5$ put
$$
 D(m)=\min_{0\le a<m}\left\{
 D(a)+(r+2)b-\left\lfloor b2^r/q\right\rfloor-F(b)
 \right\},
 \quad b=m-a,\ q=\max(a,3b),\ r=\lceil\log q\rceil.
$$
This gives $w(P)\ge D(m)$ under (3) by the same induction. If $b=0$ we simply delete the unused column before invoking the recurrence. For $b>0$ apply (5) and round the lower bound for $w(B)$ up to an integer. The cases $a<3$ use the direct bounds above. Allowing every $a$ can only weaken the estimate. The rank $r$ is optimal since $L_{r+1}(q)-L_r(q)=1-2^r/q$.

At 731 rows this gives $D(731)=4,326$, compared with $\lceil G(731)\rceil=4,243$. At 1,024 rows the two bounds are 6,270 and 6,191. [Two implementations](verification.md#cone-gap) agree on all entries through 1,024 and the least minimizing $a$ for every entry from 5 onwards.

## 8. Proof coverage

Theorems 1 and 2 are proved in Lean from the finite set definitions. See [ConeGap.internal](../formal/Frankl/PeelColumn.lean) and [ConeGap.abundant](../formal/Frankl/LargeGap.lean). The [verification record](verification.md#cone-gap) covers the supplementary programs and modules. The recursion in Section 7 has a written proof using the formalized rank bound. For Reimer's rising map, Rodaro's up-closure estimate and the relative size argument used here see the [sources in the previous note](README.md#5-sources-and-verification).
