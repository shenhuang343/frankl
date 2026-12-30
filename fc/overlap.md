# Two triples sharing a pair, with a sharp finite correction

**AI research draft without independent human peer review.** [中文](overlap-zh.md) · [Ground size and Blok's question](overlap-size.md) · [Exterior frequencies](overlap-exterior.md) · [Lean](../formal/Frankl/OverlapWitness.lean) · [Checks](verification.md#two-overlapping-triples)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-two-triples.html) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1) · [PDF](../docs/fc-two-triples-v1.pdf)

Write $abc$ for $\{a,b,c\}$ and similarly for other sets. A row is one member of a finite union-closed family $H$ of distinct finite sets. Suppose $abc,abd\in H$ for four distinct marks, put $V=abcd$, $N=|H|$, and let $d_i$ count the rows containing $i$. All other points are exterior.

## 1. Results

If $N-2d_i\ge k$ for each mark, with an integer $k\ge1$, then
$$
 N\ge 82+55k.
$$
Equality is possible for every $k$, with all four counts $41+27k$. In particular the first failure of a marked half occurs at **137 rows**, and
$$
 \max_{i\in V}\frac{d_i}{N}\ \ge\
 \min\left(\frac12,\frac{27}{55}+\frac{41}{55N}\right).
$$
The statement for $k=0$ requires the exact internal rows
$H\cap 2^V=P=\{\varnothing,abc,abd,abcd\}$. It gives **82 rows** with all counts 41. This is the last case of the [quarter-density classification](endpoint.md).

If $H$ omits the empty set, the lower bound becomes $136+55k$ for every $k\ge0$, without prescribing the internal rows. Equality is possible with counts $68+27k$. In this setting the first strict failure of all four marked halves needs **191 rows**.

These are statements about four specified marks. Every equality example for the first bound has a strict majority on an exterior point. In fact the [exact exterior minimum](overlap-exterior.md) encodes the general Frankl problem.

**Earlier bounds.** [Thomas Blok's 2025 question](https://mathoverflow.net/q/490226) gives the weights $31,31,24,24$, the $27/55$ bound and local obstructions. [His answer](https://mathoverflow.net/a/490227) constructs a 153-row example on eleven points and discusses minimality. [Christopher D. Long, *Frankl-complete triple systems and sharp marked frequencies*, v2](https://hexagonmath.org/2612.06648v2), Theorem 1 and Tables 1, 3 and 4, gives strictness, weights and limiting constructions for seven paths, including this case $D_2$. Long also credits Project Zeta, *Two overlapping three-element members*, for the two-triple infima. We know that attribution through Long's reference [10]. We give a direct proof of the finite correction and classify the minimizers below. No certificate from those sources is needed.

## 2. Local counting

For an outside tag $X$ let $B_X=\{T\subseteq V:X\cup T\in H\}$. Here $X$ is disjoint from $V$. All these sections are closed under unions and under adjoining any row of $P$. The latter holds even when the empty set is missing. Rows from two sections combine by union in the section at the union of their tags.

For one section $B$, let $b_i=2d_i(B)-|B|$ and define
$$
 C=\frac{b_a+b_b}{2},\qquad D=\frac{b_a+b_b+b_c+b_d}{2},\qquad
 s=|B|+7C+24D.
$$
Thus $s=31(d_a+d_b)+24(d_c+d_d)-54|B|$ using local counts. Both $C$ and $D$ are integers. The half-sum of biases on a pair counts rows containing both points minus rows missing both.

Use $J=\{abc,abd,abcd\}$, and write
$$
 M=J\cup2^{cd},\quad L=J\cup2^{abc},\quad R=J\cup2^{abd},\quad F=2^V.
$$

| Section | Size | $(b_a,b_b,b_c,b_d)$ | $C$ | $D$ | $s$ |
| --- | ---: | --- | ---: | ---: | ---: |
| $P$ | 4 | $(2,2,0,0)$ | 2 | 2 | 66 |
| $M$ | 7 | $(-1,-1,1,1)$ | −1 | 0 | 0 |
| $L$ | 10 | $(2,2,0,-6)$ | 2 | −1 | 0 |
| $R$ | 10 | $(2,2,-6,0)$ | 2 | −1 | 0 |
| $F$ | 16 | $(0,0,0,0)$ | 0 | 0 | 16 |

We claim the following for **every** section.

* $C<0$ forces $C=-1$, $M\subseteq B$ and $D\ge0$.
* $D<0$ forces $B=L$ or $R$.

Let $E,G$ be the rows missing both, respectively containing both, of $a,b$. Let $h,\ell$ be the corresponding counts for $c,d$. Then $C=|G|-|E|$ and $D=C+\ell-h$. When $h=0$, each row in $E$ can be extended by $ab$ by adjoining a suitable triple, so $C,D\ge0$. Otherwise joining a row on $ab$ with the triples forces $J\subseteq B$.

If $C<0$, we must have $|E|=4$ and $G=J$. In particular $cd\in B$ and $ab\notin B$. Adjoining $cd$ to the $h$ rows missing both tips gives $h$ distinct rows counted by $\ell$. The full row is one more, since the only possible preimage would be $ab$. Thus $D\ge0$.

If $D<0$, then $C\ge0$ and $cd\notin B$, as otherwise the same injection gives $\ell\ge h$. So $|E|\le2$ since the two singleton tips cannot both occur. Now $|G|\ge3$ and $\ell\ge1$ imply $h\ge3$. This forces $ab\in B$, since otherwise $a,b$ would both occur as singletons. Thus $|G|=4$ and negativity forces $h=4$, $\ell=1$, $|E|=2$. One singleton tip, say $c$, occurs and generates $2^{abc}$ with the four rows on $ab$. Any row containing $d$ and missing $c$ must be $abd$ since adjoining $c$ gives the unique row containing both tips. This proves the claim.

Consequently $s\ge0$, with equality precisely for the empty family and $M,L,R$. See [central deficit](../formal/Frankl/OverlapSigns.lean), [tip deficit](../formal/Frankl/OverlapWings.lean) and [zero scores](../formal/Frankl/OverlapCost.lean).

## 3. Where the 82 comes from

First suppose the empty tag has section $P$. The global sums of $C,D$ are at most $-k,-2k$. The empty tag contributes $2,2$, so sections with negative $C$ and with negative $D$ must both exist, even when $k=0$. The former contains every subset of $cd$ and the latter every subset of $ab$. Their unions force **all sixteen** rows at the union of the tags. This tag is different from the empty one since $P\ne F$. Hence
$$
 82=66+16\le\sum_X s(B_X)
   \le N-7k-48k=N-55k.
$$
In particular $31(d_a+d_b)+24(d_c+d_d)\ge54N+82$. This also proves the displayed frequency bound when the four marks are strictly below half.

Suppose now that $k>0$ and $\varnothing\in H$. Some section has $D<0$. It is $L$ or $R$ and contains the empty row, so it contains the entire empty-tag section. Every additional internal row beyond $P$ would therefore be a singleton or pair. A singleton forces its point to reach half by adjoining it. A pair forces at least one endpoint to reach half by injecting rows missing both endpoints into rows containing both. Thus the internal rows are exactly $P$. This argument uses no general density bound.

Finally, if $\varnothing\notin H$, insert it. Each deficit increases by one. The previous bound gives $N+1\ge82+55(k+1)$, even for $k=0$. Removing the empty set from the examples for $k+1$ attains equality. [Lean lower bound](../formal/Frankl/OverlapLower.lean) · [Reduction](../formal/Frankl/OverlapReduction.lean) · [Frequency](../formal/Frankl/OverlapFrequency.lean)

## 4. All minimizers

Take $N=82+55k$, including $k=0$ under the exact internal condition. The inequality in Section 3 forces every bias to be $-k$. There is exactly one full section. All remaining active sections after $P,F$ have score zero. If $m,u,v$ are the numbers of $M,L,R$ respectively, the total $D$, the total $C$ and equality of the tip degrees give
$$
 2-u-v=-2k,\qquad 2-m+2(u+v)=-k,\qquad u=v.
$$
Hence $m=5k+6$ and $u=v=k+1$.

Let $Z$ be the set of exterior points used. Every active section contains the empty row. Joining the full section with any other tag therefore forces a full section again, so the unique full tag is $Z$. For each remaining nonempty proper tag $X$ use the **omission** $Z\setminus X$.

* Make three groups of distinct nonempty proper omissions, of sizes $5k+6,k+1,k+1$, carrying $M,L,R$ respectively. Within each group any intersection must be empty or belong to that group.
* Omissions from different groups have disjoint supports, meaning no exterior point occurs in two groups.
* Use $P$ at the empty tag and $F$ at $Z$.

These rules are necessary. Indeed an inclusion of tags implies inclusion of sections. The three nontrivial types are pairwise incomparable, so joining different types must give $F$ and joining a type to itself gives itself or $F$. Conversely these same conditions guarantee union closure, since each section is union-closed and contains $P$. All such layouts attain the bound. See the [multiplicity calculation](../formal/Frankl/OverlapNumbers.lean) and [two-way classification](../formal/Frankl/OverlapInverse.lean).

The minimum number of exterior points at equality is
$$
 b(k)=\lceil\log_2(5k+7)\rceil+2\lceil\log_2(k+2)\rceil .
$$
A group of $m$ omissions needs at least $\lceil\log_2(m+1)\rceil$ points of its own. On that many points use the binary masks $1,\ldots,m$, closed under nonempty intersection. Since the three supports are disjoint, no such omission is the entire set $Z$. This proves sharpness simultaneously in rows and columns. The [Lean construction](../formal/Frankl/OverlapSharp.lean) chooses a suitable upward family of tags on each block instead.

For $k\ge1$, every nonempty tag contains at least four points. It contains the other two groups' supports and each has size at least two. Thus the only three-sets are the two prescribed triples. This also applies at $k=1$, when $b(1)=8$. See [the short-row statement](../formal/Frankl/OverlapClean.lean).

[The next sixteen rows](overlap-size.md) give a stronger restriction when fewer exterior points are available. [The outer frequency formula](overlap-exterior.md) shows exactly how the unconstrained Frankl problem reappears on the exterior points.
