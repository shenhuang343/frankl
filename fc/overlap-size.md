# Blok's two triples on a bounded ground

**AI research draft without independent human peer review.** [中文](overlap-size-zh.md) · [Notation and finite bound](overlap.md) · [Lean theorem](../formal/Frankl/NearFrontier.lean) · [Checks](verification.md#two-overlapping-triples)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-two-triples.html) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1) · [PDF](../docs/fc-two-triples-v1.pdf)

[Thomas Blok](https://mathoverflow.net/q/490226) asked in 2025 for a union-closed family whose only three-sets are $abc,abd$ and in which each of $a,b,c,d$ occurs in strictly fewer than half the rows. His [own construction](https://mathoverflow.net/a/490227) has 153 rows on eleven points. He suggested that 153 might be smallest. It is smallest **with that ground budget**.

| Maximum number of points | Minimum rows | Count at each mark in the examples |
| ---: | ---: | ---: |
| 9 or fewer | impossible | |
| 10 | 201 | 100 |
| 11 | 153 | 76 |
| 12 or more | 137 | 68 |

The points count includes the four marks. All bounds refer to distinct rows. These families have exterior points above half. The question concerns the four specified points.

## 1. What a small increase in row count permits

We retain the [notation](overlap.md#2-local-counting) $P,M,L,R,F,C,D,s$ there. Allow any $k\ge0$, assume the internal rows are exactly $P$ and suppose that each mark has deficit $N-2d_i\ge k$. Pick one full section as in the [finite bound](overlap.md#3-where-the-82-comes-from). Omit that section and the empty tag from all sums below. Write $m$ for the number of sections with $C<0$, $u,v$ for the numbers of $L,R$, and $w=u+v$.

In a section let $I,A,B$ be the indicators of $C<0$, type $L$ and type $R$ respectively. Set
$$
 x=D+A+B,\qquad y=C+I-2(A+B),\qquad
 z=d_c-d_d-3(A-B).
$$
The local sign rules give
$$
 x,y\ge0,\qquad 24x+8y\le s,\qquad
 x=0\ \Longrightarrow\ |z|\le3y.
$$
Indeed $L,R$ have all three remainders zero. Off these types the score inequality reduces to $|B_X|\ge C+8I$, immediate for $C\ge0$ and true for $C=-1$ since the section contains $M$.

Here is a proof of the last implication off $L,R$. We may assume $D=0$ and the section nonempty. Some row lies in $2^{ab}$, since otherwise $C\ge0$ and the full row gives $D>0$. Hence $abc,abd,abcd$ are present. There are between one and four rows containing just one specified tip of $c,d$ and missing the other. This gives the claim for $C>0$. For $C\le0$ we show that both numbers coincide.

At least three rows miss $a,b$, so $cd$ is present by union closure. Adjoining it to rows in $2^{ab}$ accounts for all rows containing both tips, with at most one exception. For $C=-1$ the sole exception is $abcd$, since $ab$ is missing and $D=0$. For $C=0$ there are no exceptions, so $ab$ must occur. In either case every subset of $cd$ occurs, by the count of rows containing both $a,b$. Thus the rows containing $c$ but missing $d$ are precisely the rows on $ab$ with $c$ adjoined, together with $abc$. To see the reverse inclusion, adjoin $cd$ to a proposed row and use the preceding description of all rows containing both tips. The description for $d$ is identical. [Lean symmetry](../formal/Frankl/NearNeutral.lean) · [Remainders](../formal/Frankl/NearCharge.lean)

Summing gives
$$
 w\ge 2k+2+\sum x,\qquad
 m\ge k+2+2w+\sum y\ge5k+6,\qquad
 \sum s\le N-82-55k.
$$
If $w=2k+2$ and $\sum y\le1$, then $\sum x=0$ and the global total $D$ equals $-2k$. Each bias must equal $-k$, so the two tip counts agree. Consequently $3|u-v|\le3\sum y\le3$. Since $w$ is even, $u=v=k+1$. This applies whenever $m\le5k+7$.

It also applies whenever $N<98+55k$. In fact $\sum s<16$ implies $\sum x=0$ and $\sum y\le1$. Any excess in $w$ above $2k+2$ would make the global $D$ at most $-2k-1$, reducing the score budget by at least 24. [Lean counts](../formal/Frankl/NearDemand.lean) · [Balance](../formal/Frankl/NearBalance.lean)

In this range there is only one full section, since a second costs 16. Any two tags from different groups among the negative-$C$ sections, $L$ and $R$ have a full section at their union. This follows respectively from the powersets on $cd$ and $ab$, or those on $abc$ and $abd$. All three groups are nonempty, so every one of their tags lies strictly inside the unique full tag. Their omissions relative to that tag have disjoint supports across groups. Counting their possible nonempty subsets now requires at least
$$
 b(k)=\lceil\log_2(5k+7)\rceil+2\lceil\log_2(k+2)\rceil
$$
exterior points, just as at equality.

Hence using fewer than $b(k)$ exterior points forces **at least $98+55k$ rows**. For $k>0$ the same conclusion holds assuming only that the two triples occur. If the empty row occurs we already proved that the internal rows must be $P$. If it is missing we have the stronger bound $136+55k$. Since $b(1)=8$, this proves the eleven-point lower bound of 153. [Cross-unions](../formal/Frankl/NearMeets.lean) · [Gap theorem](../formal/Frankl/NearGap.lean)

## 2. Ten points require at least five full sections

Now exclude all other three-sets, take $k=1$ and let the set $S$ of exterior points have size at most six. Assume first that the empty row occurs. Use the three groups of Section 1, and take omissions relative to **all of $S$**. Denote their collections by $\mathcal A,\mathcal L,\mathcal R$ in the same order, of sizes $m,u,v$.

Every tag of these groups contains at least four points. It is nonempty and its section contains a row of each size $0,1,2$. A tag of size one, two or three therefore gives a forbidden third triple. No tag is $S$ because its union with a tag in a different group must have a full section. Thus all omissions are distinct singletons or pairs. We have
$$
 m\ge 3+2w\ge11,\qquad w\ge4,\qquad
 m\le12\ \Longrightarrow\ u=v=2 .
$$
With at most five exterior points all omissions would be singletons, contradicting $m\ge11$. Hence $|S|=6$.

Call a point shared if it belongs to omissions of at least two groups. Two such omissions from different groups meeting at $i$ intersect exactly in $\{i\}$. So $S\setminus\{i\}$ has a full section and $\{i\}$ cannot itself be a group omission.

**At least four points are shared.** Suppose at most three are shared. Let $U$ be the union of $\mathcal A$, let $T$ be the union of $\mathcal L\cup\mathcal R$ and put $J=U\cap T$. We have $|U|\ge5$, since four points support only ten singletons and pairs. If every point of $T$ is shared, all $w$ omissions of the last two groups are pairs on at most three points, impossible. Choose a point $p\in T$ that is not shared. Then $|U|=5$ and $T=J\cup\{p\}$.

Inside $U$ there are at most $10+5-|J|$ allowed omissions. Those outside $U$ must contain $p$ and number at most $1+|J|$. Thus $m+w\le16$, giving $m\le12$ and $u=v=2$. One of the last two groups avoids $p$, so both its omissions are pairs on $J$. Hence $|J|\ge3$. But then $U$ supports at most twelve omissions and already contains at least $m+2\ge13$. This is the desired contradiction. [Packing lemma](../formal/Frankl/NearShared.lean) · [Application](../formal/Frankl/NearPack.lean)

Each shared point forces a different full section. Joining any two of these forces another at $S$. The base costs 66 and the five full sections cost at least 80, so $N\ge55+66+80=201$.

When the empty row is absent, insert it. No three-set or exterior point changes, so the ground lower bound still applies. For the row bound use Section 1 at deficit two, since $b(2)=9$. This gives $N+1\ge208$. [Counting full sections](../formal/Frankl/NearPayment.lean) · [All lower bounds](../formal/Frankl/NearSix.lean)

## 3. Three constructions

Use exterior labels in order, with binary values $1,2,4,\ldots$. A number in the table denotes an omission, the sum of the values of its points. Attach the indicated section to the complement of every listed omission. Also attach $P$ to the empty tag. All unlisted tags are inactive.

| Points | $M$ | $L$ | $R$ | $F$ |
| ---: | --- | --- | --- | --- |
| 10 | $8,16$ and all sums of two distinct values from $1,2,4,8,16$ except the sum $3$ | $33,34$ | $36,3$ | $0,32,1,2,4$ |
| 11 | $1,\ldots,15$ with at most two set bits, and $7$ | $16,80$ | $32,96$ | $0,64$ |
| 12 | $16j$ for $1\le j\le11$ | $1,2$ | $4,8$ | $0$ |

Each row of the table gives eleven $M$ sections and two each of $L,R$. With $f$ full sections the total is $121+16f$ and all four biases are $-1$. All nonempty tags have size at least four. For closure, intersect any two listed omissions. If both come from the same group the result belongs to that group or to $F$. Across groups, or when either belongs to $F$, the result belongs to $F$. These rules suffice because each section contains $P$ and is closed under unions. [Ten points](../formal/Frankl/NearEx6.lean) · [Eleven points](../formal/Frankl/NearEx7.lean) · [Twelve points](../formal/Frankl/OverlapClean.lean)

The [independent checker](check_overlap.py) expands the rows and tests every pair. Run `python3 -IBS fc/check_overlap.py --rows 10` to print the first family with $a,b,c,d$ numbered 1 through 4. Arguments `11` and `12` give the others. It also checks Blok's construction separately, interpreting his fourth type by the indicated exchange of 3 and 4.

The prohibition on other triples matters for the ten-point result. If further triples are allowed, 153 rows suffice on ten points. Use $1,\ldots,7,33,\ldots,36$ for $M$, $8,40$ for $L$, $16,48$ for $R$ and $0,32$ for $F$. This last example has four triples and is checked in Python.
