# A 53/48 gap above Reimer's bound for Frankl counterexamples

**AI research draft without independent human peer review.** [中文证明](lines-zh.md) · [Lean theorem](../formal/Frankl/BinaryAverage.lean) · [Verification](verification.md#two-lines)

The [generator argument](classes.md) gives a larger constant by changing the cost of a split. The limits in Section 6 concern the earlier cost specified here.

Let $\mathcal F$ be a finite union-closed family of distinct finite sets with at least one nonempty member. Write $m=|\mathcal F|$ and $w=w(\mathcal F)=\sum_{X\in\mathcal F}|X|$. Call the members rows. Use binary logarithms and put $J(x)=x\log x$, $J(0)=0$.

**Theorem 1.** If
$$
 \frac{w}{m}\le \tfrac12\log m+\frac{53}{48}+\frac{5}{4m},
 \tag{1}
$$
some element occurs in at least half the rows. The equivalent integer test is
$$
 2^{48w}\le m^{24m}2^{53m+60}.
 \tag{2}
$$
One may also adjoin the empty set before applying the test. There is no size or dimension restriction. This raises the constant term in the [previous bound](cone.md) from $1.0441104\ldots$ to $53/48=1.1041666\ldots$. The general conjecture remains open.

## 1. Two lines at each scale

For a nonnegative integer $t$, put $N=2^t$ and define
$$
 L_t(x)=(t/2+2)x-43N/48,\qquad
 R_t(x)=(t/2+13/6)x-9N/8 .
$$
Use [condition (3) from the previous proof](cone.md). For each nonempty finite $S$ there must be an $i\in S$ with
$$
 6|\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}|<2^{|S|}.
 \tag{3}
$$
Every strict counterexample satisfies (3) by the [local rank inequality](../rows/boolean.md). See [InsideDensity](../formal/Frankl/InsideDensity.lean).

**Theorem 2.** Suppose a union-closed family satisfies (3). For any finite $S$, let $P=\mathcal F\cap 2^S$ and write $m=|P|$ locally. If $m\ge3$, then for every $t$,
$$
 w(P)\ge\max\{L_t(m),R_t(m)\}+5/4 .
 \tag{4}
$$
Thus failure of either inequality at any one scale on the entire ground suffices for abundance when there is a nonempty member. The [linear tests](../formal/Frankl/BinaryAverage.lean) use integer arithmetic alone.

Choose $N\le m\le 2N$. The larger line agrees with $J(x)/2+53x/48$ at $N$ and $2N$. The lines meet at $11N/8$, where their common value is at least this function since $\log(11/8)\le7/15<43/88$ by $11^{15}<2^{52}$. Convexity on the two pieces gives the logarithmic lower bound from (4).

Every strict counterexample has at least five members by the [previous argument](cone.md). If $w=J(m)/2+53m/48+5/4$, equality holds in (2), so $m$ is a power of two. For $m=2^k$ the exponents satisfy $48w=(24k+53)m+60$, forcing $3\mid m$, a contradiction. This proves Theorem 1 with an inclusive hypothesis. Adjoining the empty set preserves strict failure.

Here are lower bounds on the **total weight** of a strict counterexample, rounded up.

| Rows | Previous formula | From (1) | From (4) | Recursive rounding |
|---:|---:|---:|---:|---:|
| 64 | 261 | 264 | 264 | 268 |
| 731 | 4,243 | 4,286 | 4,299 | 4,326 |
| 1,024 | 6,191 | 6,252 | 6,252 | 6,270 |

The last column uses a [separately checked recursion](cone.md#7-keeping-integer-rounding). Neither theorem depends on the table.

## 2. Splitting and starting the induction

Induct on $|S|$. Select $i$ by (3), put $V=S\setminus\{i\}$ and write
$$
 A=P\cap 2^V,\quad B=\{X\subseteq V:X\cup\{i\}\in P\},\quad
 a=|A|,\quad b=|B|,\quad q=\max(a,3b).
$$
Then $m=a+b$ and $w(P)=w(A)+v$ with $v=w(B)+b$. If $b=0$, use induction directly on $A$. Suppose $b>0$. Write $F(b)$ for the total number of ones in the binary expansions of $0,\ldots,b-1$.

The family $B$ is union-closed and stable under unions with $A$. Its up-closure satisfies $3|\uparrow B|<2^{|V|}$. By [Sections 2 and 3 of the previous note](cone.md),
$$
 \begin{aligned}
 v&\ge J(b)/2+8b/3,\\
 v&\ge (r+2)b-2^r b/q-F(b) \qquad(r=0,1,\ldots).
 \end{aligned}\tag{5}
$$
The first inequality also follows from the second alone. Use the two supporting lines at $q=3b$ from that note. For each fixed $r$ the right side is nondecreasing in $q$.

By (3) every nonempty row has size at least three, and the union of any two distinct nonempty rows has size at least four. Hence $w(P)\ge3m-2$ for $m\ge3$. This starts the induction at $m=3,4$, where the maxima in (4), including $5/4$, are $7,29/3$ respectively. Check $t=0,1,2$ directly. Further increases in $t$ decrease both lines in these cases.

If $m\ge5$ and $a\le2$, then $w(A)\ge J(a)/2+2(a-1)$. Since $J(m)-J(a)-J(b)\le m$, by (5)
$$
 w(P)-J(m)/2\ \ge\ 2(a-1)+8b/3-m/2\ \ge\ 5m/4+5/4 .
$$
Both lines at $x>0$ are at most $J(x)/2+5x/4$. Indeed the tangents of $J$ at $N$ and $2N$ give
$$
 J(x)\ge t x+(x-N)/\ln 2,\qquad
 J(x)\ge (t+1)x+(x-2N)/\ln 2.
$$
Use the first on $[0,2N]$ and compare at both endpoints. On $[2N,\infty)$ use the second and compare the value at $2N$ and the slopes. The bounds $2/3\le\ln 2\le7/10$ suffice. See [MassLines](../formal/Frankl/MassLines.lean).

## 3. Outside the middle range

Now $a\ge3$, so we have the induction bounds at all scales on $A$. Fix the target scale $t$.

**If $2b\ge N$**, then $\log b\ge t-1$. By (5), $v\ge(t/2+13/6)b$, enough for the increase of either line over length $b$.

**If $4b\le N$**, then $2F(b)\le(t-2)b$ by the [binary edge estimates](../stability/README.md#3-binary-edge-counts). Take $r=t$ in (5), giving
$$
 v\ge(t/2+2)b+(1-N/q)b .
$$
For $q\ge N$ this suffices to pass from $L_t(a)$ to $L_t(m)$. For $q\le N$, use $3b\le q$ and $a\le q$ to see that
$$
 (1-N/q)b\ge(a-N)/3,\qquad
 L_t(m)-R_{t-1}(a)=(t/2+2)b+(a-N)/3 .
$$
Here $t\ge1$. Thus the left line holds in both cases. The right one only needs separate treatment if $m\ge11N/8$. Then $q\ge a\ge9N/8$ and $r=t+1$ gives $v\ge(t/2+4-16/9)b\ge(t/2+13/6)b$.

## 4. The middle range of the binary profile

This leaves $N/4<b<N/2$, so $t=k+2$. Put $M=2^k=N/4$ and $U=F(b)-kb/2$. For $M\le b\le2M$ we claim
$$
 \begin{aligned}
 U&\le\max(0,3b/2-2M),\\
 U&\le\max(0,4b/3-7M/4,11b/6-8M/3).
 \end{aligned}\tag{6}
$$
The first line follows from [the previous two-piece bound](cone.md#3-the-gain-at-density-one-third). Explicitly, $U\le0$ for $3b\le4M$ and $U\le3b/2-2M$ for $3b\ge4M$. This implies the second line too when $b\le3M/2$.

For $3M/2\le b\le7M/4$ write $b=M+M/2+u$. Here $k\ge1$, $0\le u\le M/4$, so $2F(u)\le(k-2)u$. Splitting twice at the leading bit gives
$$
 F(b)=F(M)+F(M/2)+F(u)+M/2+2u .
$$
This yields $U\le b-5M/4\le4b/3-7M/4$. For $7M/4\le b\le2M$ write $b=2M-u$, again with $2F(u)\le(k-2)u$. Reflection gives $F(b)=F(2M)+F(u)-(k+1)u$, so $U\le2b-3M\le11b/6-8M/3$. See [UpperProfile](../formal/Frankl/UpperProfile.lean).

## 5. Paying for the middle range

If $q\le4M$, then $3b\le4M$ and $U\le0$, equivalently $2F(b)\le(t-2)b$. Repeat the left-line argument of Section 3. This suffices since $m\le q+b\le16M/3<11N/8$.

Take $q\ge4M$. Using $r=t+1$ in (5),
$$
 v\ge(t/2+4)b-8Mb/q-U.
$$
Since $8Mb/q\le\min(2b,8M/3)$, splitting at $3b=4M$ in the first bound in (6) gives $8Mb/q+U\le2b$. This proves the left line.

Choosing the larger line at $a$ gives
$$
 w(A)\ge R_t(a)+5/4+\max(0,(11M/2-a)/6).
$$
To reach $R_t(m)+5/4$, it remains to show
$$
 U\le Z:=11b/6-8Mb/q+\max(0,(11M/2-a)/6).
$$
Check the three entries in the second maximum of (6).

1. $Z\ge11b/6-8M/3$ follows from $q\ge3b$.
2. $Z\ge4b/3-7M/4$. If $q\ge16M$, use $8Mb/q\le b/2$. Otherwise $8Mb/q\le8M/3-(q-3b)/6$, and substitution with $q\ge a$ gives the result.
3. $Z\ge0$. For $q\ge6M$ use $8Mb/q\le4b/3$. For $b\ge3M/2$ use item 1. Otherwise $4M\le q\le6M$ and $M\le b\le3M/2$. From $(q-4M)(12b-q)\ge0$ we get $8Mb/q\le2b-(q-4M)/6$, giving $Z\ge M/4-b/6\ge0$.

This completes the induction. See [LineCosts](../formal/Frankl/LineCosts.lean), [SplitLines](../formal/Frankl/SplitLines.lean) and [BinaryGrowth](../formal/Frankl/BinaryGrowth.lean).

## 6. Limits of this recurrence

The following comparison concerns the method of proof. The average size of actual counterexamples could obey stronger constraints.

Let $D$ be real-valued on integers $m\ge3$. Suppose that at every split $a\ge3,b>0$ we allow the best lower bound in (5), rounded up. Relax this by allowing an entire unit of rounding error, so we only require
$$
 D(a+b)-D(a)\le C(a,b)+1,\qquad
 C(a,b)=(r+2)b-2^r b/q-F(b),
 \tag{7}
$$
where $q=\max(a,3b)$ and $r=\lceil\log q\rceil$. The rank can be chosen independently at each split. The change in the cost between consecutive ranks $i,i+1$ is $b(1-2^i/q)$, giving the displayed maximizing choice. Suppose $D(m)\ge J(m)/2+cm-O(1)$. Then **$c\le53/48$ if $D$ is discretely convex**. Even without convexity, **$c\le281/252$**.

For $u=2^k$, splitting off the lowest $k$ bits gives $F(bu)=uF(b)+kbu/2$, so
$$
 C(au,bu)=u\big(C(a,b)+kb/2\big).
$$
In the convex case use $D(9u)\le(D(8u)+D(10u))/2$. The costs $C$ of going from $8u$ to $10u$, from $9u$ to $12u$, and from $12u$ to $16u$, at $u=1$, are $7,32/3,44/3$. Take the first with coefficient $1/2$, the others once each. Thus
$$
 D(16u)-D(8u)\le(4k+173/6)u+5/2 .
$$
Subtracting $[J(16u)-J(8u)]/2=(4k+20)u$ leaves $(53/48)8u+5/2$. Sum over $u=1,2,4,\ldots$ to obtain the first bound since the accumulated error is logarithmic. Taking the supremum over scales in (4) gives a convex function. The proof of the increment uses only (5), so this function attains the constant in this class.

Without convexity, follow the five steps along
$$
 16u,\ 21u,\ 28u,\ 36u,\ 48u,\ 64u .
$$
At $u=1$ the five costs $20,88/3,244/7,164/3,224/3$ sum to $4484/21$. Thus
$$
 D(64u)-D(16u)-[J(64u)-J(16u)]/2\le(281/252)48u+5 .
$$
Sum over $u=1,4,16,\ldots$ to get the second bound. Both restrictions come from allowing all cardinality splits. Information on the structure of the two faces may change the conclusion.

**Verification.** Both theorems, the linear test, the [two rate bounds](../formal/Frankl/LimitRates.lean) and [attainment in the convex class](../formal/Frankl/SharpSplit.lean) have full Lean proofs. See the [verification record](verification.md#limits-of-the-recurrence) for the exact formal hypotheses. For Reimer's and Rodaro's work on rising, and the relative inequality used here, see the [previous note](README.md#5-sources-and-verification).
