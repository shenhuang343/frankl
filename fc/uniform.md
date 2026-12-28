# The restricted tests fail at every uniformity from four onward

**AI research draft without independent human peer review.** [中文](uniform-zh.md) · [Full criterion](README.md) · [Lean](../formal/Frankl/UniformFailure.lean) · [Scope and reproduction](verification.md#uniform-generators)

For any positive integer $k$, take a nonempty collection $P$ of distinct $k$-sets on $V=\bigcup P$. Consider finite union-closed extensions containing those sets. They may use new points. We ask for an abundant point in $V$ in every extension, the property of being Frankl-complete (FC).

Put $n=|V|$. For each $i\in V$ let $H_i$ consist of every subset omitting $i$, together with every superset of a generator containing $i$. Set
$$
 h_i=|H_i|,\qquad Q_{ij}=2|\{X\in H_i:j\in X\}|-h_i .
$$
Taking the union closure of the generators and adjoining $\varnothing$ does not change the $H_i$. Indeed a union containing $i$ uses a generator containing $i$. Each $H_i$ is precisely the family of unions of a set omitting $i$ with a member of that closure.

The two restricted tests are [Questions 1 and 2 in Pulaj, page 17](https://arxiv.org/pdf/1702.05947v2#page=17).

* Morris asks whether a nonzero nonnegative **integer** vector $w$ with $Qw\ge0$ implies FC.
* Vaughan asks whether a nonnegative real vector $y$ of sum at most one satisfying
  $$
  \sum_j y_j |\{X\in H_i:j\in X\}|=h_i/2\qquad (i\in V)
  $$
  implies FC. Equivalently $Qy=(1-\sum_j y_j)h$.

Pulaj gave a negative answer for generators of mixed sizes in [Corollaries 6 and 7](https://arxiv.org/pdf/1702.05947v2#page=19). For triples, [Long, Proposition 3](https://hexagonmath.org/pdf/2612.06648v2) proves sufficiency of the Morris test. This covers Vaughan's condition as well, since a nonempty rational polytope contains a rational point and one can clear denominators. [Long, Section 4 of the linear systems paper](https://hexagonmath.org/pdf/2612.01186v1#page=4) already gives a Morris counterexample using twelve quadruples with a common point on 37 marks. Its generalization to the two tests is described below. Singletons and pairs themselves force FC. For a pair, adjoining it injects the rows avoiding both points into the rows containing both.

**Theorem.** For every $k\ge4$ there is a non-FC $k$-uniform system passing **both** tests. There is a positive rational solution with $\sum y_j<1$, hence an integer solution with $Qw>0$ in every component. Seven points and six generators suffice at $k=4$. For $k>4$ the construction uses $3k+20$ points. Every point occurs.

Thus both questions have the same dividing line in uniformity. The [full face criterion](README.md) allows larger increasing upper faces. The construction below uses only one extra triple to obtain such tests in the base case. Failure of FC alone does not contradict Frankl's conjecture.

### Comparison with the star in Long's paper

A star also explains why simultaneous counterexamples exist, with a larger support. Let $r=k-1\ge3$, $D=2^r-1$ and take $t$ disjoint petals of size $r$ attached to one common center. Deleting the center projects onto disjoint $r$-sets, a non-FC system. Indeed every point occurs in just one generator there. The restricted matrix has negative row sums proportional to $r-1-D'$ with $D'=2^{r-1}-1>r-1$. By the positive potential argument of Section 1 this rules out FC. The projection lemma in Section 2 therefore applies.

Let $a$ be the center weight and $b$ the weight on each other point. The equations $Qx=h$ for a leaf and the center reduce to
$$
 a-(D-r+1)b=2^r+1,\qquad
 -Da+rt b=(2^{1+rt}-D^t)/D^{t-1}.
$$
The leaf test has one petal of size $r$. The center test deletes exactly $D^t$ sets from the upper face, with imbalance $D^{t-1}$ at each leaf. When $rt>D(D-r+1)$ the equations have a positive rational solution, so both tests pass. With $r=3$ one can take $t=12$, recovering Long's configuration. This argument uses a number of points exponential in $k$. The construction below gives linear support and the smallest number of generators among uniform examples.

## 1. Six quadruples

Write strings for sets. Take
$$
 P=\{1245,1356,2356,3456,1237,1247\}.
$$
Direct counting gives the augmented matrix
$$
 [Q\mid h]=
 \begin{pmatrix}
 -43&13&9&7&9&5&7&85\\
 13&-43&9&7&9&5&7&85\\
 8&8&-44&2&12&12&6&84\\
 10&10&6&-46&10&6&4&82\\
 8&8&12&8&-44&12&0&84\\
 2&2&14&2&14&-50&0&78\\
 12&12&4&4&0&0&-52&76
 \end{pmatrix}.
$$
At $w=(62,62,56,55,58,39,37)^\top$ the scores are $(5,5,24,8,20,4,8)^\top$. For the equalities let
$$
 v=(72376046,72376046,65818647,64264016,68078427,45597843,43172736)^\top.
$$
Then $Qv=162809h$ and $y=v/431846570$ works since $431846570=162809+\sum v_j$.

Now use $P^+=P\cup\{356\}$. Its restricted matrix $R$ agrees with $Q$ except for rows $3,5,6$, which become
$$
 \begin{pmatrix}
 6&6&-42&0&14&14&6\\
 6&6&14&6&-42&14&0\\
 0&0&16&0&16&-48&0
 \end{pmatrix}.
$$
For instance the upper face at 6 now consists of sets containing $356$. There are 16 such sets, forcing the entries $16,-48,16$ in columns $3,6,5$. With $z=(29,29,44,16,44,34,15)^\top$,
$$
 z^\top R=(-2,-2,-10,-6,-6,-14,-46).
$$
All these tests contain $P$. No nonzero nonnegative weights can have nonnegative score on all of them.

For an explicit extension use eleven exterior points. At exterior trace $\varnothing$ use the closure of $P$ under unions including the empty union. These 16 rows have balances $(8,8,8,4,8,2,-2)$. Choose 343 distinct traces of size five out of $\binom{11}5=462$. Assign to them the seven tests for $P^+$ with multiplicities $(47,47,72,26,72,56,23)$. At every trace of size at least six use the full seven-cube. Use no other rows. This is union-closed. Each test contains the initial closure and two distinct size-five traces unite to a larger trace. The resulting 159,822 rows on 18 points have balances $(-2,-2,-18,-10,-6,-44,-4)$ on the first seven points.

A [smaller extension](witness.md#5-a-17-point-extension-for-six-quadruples) uses ten new points. In its 42,201 rows the seven marks each occur 21,100 times.

Alternatively $u=(36,36,32,32,33,22,22)^\top$ satisfies
$$
 Ru=(-7,-7,-10,-10,-6,-16,-24)^\top.
$$
If $q\ge0$ were a common nonzero solution, choose $i$ maximizing $q_i/u_i$. The off-diagonal entries are nonnegative, giving $(Rq)_i\le(q_i/u_i)(Ru)_i<0$. The [Lean proof](../formal/Frankl/MorrisTests.lean) uses this argument and the [extension theorem](../formal/Frankl/CompleteTest.lean). [Exact integer data](../formal/Frankl/SixBlocks.lean) · [Vaughan's equalities](../formal/Frankl/Vaughan.lean)

## 2. Lifting without creating an abundant marked point

**Projection lemma.** Suppose $P$ is non-FC on $V$ and every member of $P$ is nonempty. Take a disjoint finite block $W$. Any collection on $V\cup W$ all of whose traces on $V$ belong to $P$ is non-FC on $V\cup W$.

Choose a witnessing extension $F$ for $P$ and rename any outside points so that it avoids $W$. Include the empty set if absent, which preserves strict deficits. Use
$$
 \{\varnothing\}\ \cup\
 \{X\cup Y:X\in F\setminus\{\varnothing\},\ Y\subseteq W\}.
$$
This is union-closed and contains every prescribed lift. A point of $W$ has balance $-1$. An old marked point of balance $b\le-1$ now has balance $2^{|W|}(b+1)-1\le-1$. This proves the lemma. [TraceFC](../formal/Frankl/TraceFC.lean) proves the contrapositive using common weights.

Let $s=k-4\ge1$, $m=3s+25$ and $|W|=m$. Use the family
$$
 P_s=\{X\cup T:X\in P,\ T\subseteq W,\ |T|=s\}.
$$
The projection lemma applies. All its members have size $k$ and its support has size $7+m=3k+20$.

## 3. An elementary proof for Morris's inequalities

Extend $w$ by zeros on $W$. Put $p=2^{-m}\sum_{t<s}\binom mt$ with the sum over nonnegative $t$. In an old test, a trace on $W$ of size at least $s$ leaves exactly $H_i$. A smaller trace leaves just the 64 sets omitting $i$. Consequently the score divided by $2^m$ is
$$
 (1-p)(Qw)_i-64p w_i .
$$
Counting a trace with weight $2^{-t}$ gives $p\le 2^s(3/4)^m\le 1/1024$, since $2(3/4)^3<1$ and $(3/4)^{25}<1/1024$. The data satisfy $64w_i\le1023(Qw)_i$. In every new direction the diagonal weight is zero and all other balances are nonnegative. This proves the Morris assertion. [Exact margin formula](../formal/Frankl/UniformMargins.lean) · [Counting](../formal/Frankl/EnoughChoices.lean) · [All uniformities in Lean](../formal/Frankl/UniformFailure.lean)

## 4. Simultaneous strict solutions for the equalities

We solve $Q_s x=h_s$ for the restricted matrix and test sizes of $P_s$, taking one common value $u$ on $W$ and writing $v'$ for the seven old values. A positive solution gives $y=x/(1+\sum x_j)$. All solutions constructed here are rational.

In the seven-cube, 27 sets contain at least one member of $P$. On those 27 sets the balances are
$$
 a=(15,15,15,9,15,11,7).
$$
Set
$$
 r=2^{1-m}\sum_{0\le t<s-1}\binom{m-1}t,\qquad
 g=\frac{m\binom{m-1}{s-1}}{2^m},\qquad
 f=\frac{(m-1)\binom{m-2}{s-2}}{2^{m-1}},
$$
with a negative lower index giving zero. The eight equations are
$$
 \begin{aligned}
 (1-p)(Qv')_i-64p v'_i+(h_i-64)g u&=(1-p)h_i+64p,\\
 (1-r)av'+(-101-27r+27f)u&=155-27r .
 \end{aligned} \tag{1}
$$
For the first line divide by $2^m$ and use the same traces as in Section 3. Each of the $h_i-64$ old upper rows allows the new traces of size at least $s$. Along each of the $m$ directions their balance is $\binom{m-1}{s-1}$, by pairing traces.

For a new mark divide by $2^{m-1}$. Its lower face allows all 128 old rows and all other new bits. Its upper face allows precisely the 27 old rows just counted, together with at least $s-1$ of the remaining new bits. This gives the diagonal $-128+27(1-r)$, the other new contributions $27f$, and the test size $128+27(1-r)$. Symmetry covers every new mark.

Write (1) as $(B+E)x=b+d$, with $x=(v',u)$, where
$$
 B=\begin{pmatrix}Q&0\\a&-101\end{pmatrix},\qquad b=\binom{h}{155}.
$$
All norms below are sup norms and the corresponding maximum absolute row sum norms. Exact elimination gives
$$
 \|B^{-1}\|_\infty=\frac{6997175}{1302472}<6,\qquad
 B^{-1}b=\left(\frac{v}{162809},\frac{5536663664}{16443709}\right).
$$
Each coordinate of $x_0=B^{-1}b$ lies strictly between 265 and 445. These rational identities are reproduced in [uniform.py](uniform.py).

We have $r\le p$ by exposing one additional bit, and $g,f\le mp$ by the binomial formulas. Put $\eta=mp$. Since $\|Q\|_\infty\le100$ and $\sum a_i=87$, each old row of $E$ has absolute sum at most $(100+64+64)\eta$, and the new row at most $(87+27+27)\eta$. Thus
$$
 \|E\|_\infty\le228\eta,\qquad \|d\|_\infty\le27\eta.
$$
Weight a new trace of size $t$ by $4^{-t}$. On the exceptional traces $t<s$ this is at least $4^{1-s}$. Hence
$$
 \eta\le(3s+25)4^{s-1}(5/8)^{3s+25}.
$$
The ratio of successive right sides is $125(3s+28)/(128(3s+25))$, at least one through $s=33$ and below one thereafter. At $s=34$ the bound is $127\cdot4^{33}(5/8)^{127}<1/8192$.

Now $\|B^{-1}E\|_\infty<1$. The Neumann series proves invertibility, and
$$
 \|x-x_0\|_\infty\le
 \frac{6(27+228\cdot445)}{8192-6\cdot228}
 =\frac{304461}{3412}<90 .
$$
Thus every coordinate is positive. This gives the desired simultaneous strict solution for all $k>4$. Section 1 covers $k=4$.

## 5. The smallest four-uniform cases

The [orbit check](seven.py) finds no counterexample to the Morris implication on at most six points, and none on seven with fewer than six quadruples. On seven points the 1,623,160 labelled six-generator systems have 509 orbits. Of these, 108 fail the restricted test, 398 are FC, and the following three pass while being non-FC.

| Generators | Extra triple giving negative tests |
| --- | --- |
| 1245 1356 2356 3456 1237 1247 | 356 |
| 1345 1236 3456 1237 1247 1257 | 127 |
| 1346 1256 3456 1237 1247 1257 | 127 |

Each of the three also passes Vaughan's test with strict slack in the budget. In each case $Q$ is invertible and $Q^{-1}h>0$, as checked using fractions in [uniform.py](uniform.py). Positive multipliers on the augmented tests for the second and third examples are $(225,181,114,69,69,55,122)$ and $(78,63,25,25,23,37,42)$, respectively.

There is also no four-uniform counterexample with five or fewer generators on **any** support. To see this it suffices to consider connected systems, joining two sets when they intersect. The restricted matrix is block diagonal across components, with each block multiplied by a positive power of two or by one. Thus a nonzero solution restricts to a nonzero solution on some component. A single FC component suffices for the whole family.

[An independent enumeration by incidence columns](five.py) gives the following counts. Each failing case has a directly verified integer combination of the restricted rows with all entries negative. Each FC case has a checked weight and flow certificate.

| Number of quadruples | Connected classes | Fail the restricted test | FC |
| --- | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 |
| 2 | 3 | 3 | 0 |
| 3 | 21 | 21 | 0 |
| 4 | 247 | 247 | 0 |
| 5 | 5,191 | 5,170 | 21 |

The 21 FC classes have supports of sizes 5, 6, 7 and 8, with counts 1, 1, 9 and 10 respectively. [Point enumeration](seven.txt) · [Generator enumeration](five.txt) · [Scope and reproduction](verification.md#uniform-generators)

## 6. A necessary inequality for any uniformity

**Proposition.** Suppose the restricted inequalities pass for $b$ distinct $k$-sets. There is an $E\in P$ such that, writing $t_A=|A\cap E|$,
$$
 2^{k-1}\le k+\sum_{A\in P\setminus\{E\}} t_A(1-2^{t_A-k}). \tag{2}
$$
In particular every FC system must satisfy (2). If $k\ge5$, even passing the restricted inequalities requires at least seven generators.

Take a nonzero solution $w\ge0$. Let $E$ maximize $M=w(E)>0$ with $w(A)=\sum_{j\in A}w_j$. For each $i$ sample a uniform subset $Y$ of $V$ conditional on $i\in Y$. Write $p_i$ for the probability that $Y$ contains a generator through $i$. We claim
$$
 w_i\le M p_i .
$$
The lower half of $H_i$ contributes $-w_i$ to the score after division by $2^{n-1}$. To bound the upper half, partition the event by the **first** contained generator through $i$ in a fixed order. On the part assigned to $A$ all its points are present. The allowed choices on $V\setminus A$ form a decreasing family, since deleting such a point preserves $A$ and cannot create an earlier generator. Each outside point therefore contributes a nonpositive balance by pairing, giving at most $w(A)\le M$ per set on average. The claim follows.

Sum over $i\in E$ to obtain $\sum_{i\in E}p_i\ge1$. For each such $i$ count the event $E\subseteq Y$ first, of probability $2^{1-k}$. Every other $A$ through $i$ contributes at most
$$
 \Pr(A\subseteq Y,\ E\nsubseteq Y\mid i\in Y)=2^{1-k}(1-2^{t_A-k}).
$$
Summing this union bound proves (2).

For $k\ge6$ and $b\le6$ its right side is at most $k+5(k-1)=6k-5<2^{k-1}$. For $k=5$ the possible summands for intersections of sizes $0,1,2,3,4$ are respectively $0,15/16,7/4,9/4,2$. To reach 16 with at most five summands requires five of them and at least four intersections of size three. Even then the right side is at most $65/4$.

We account for repeated counting in the last union bound. For $j\in E$, let $d_j$ count those size-three intersections missing $j$. Restrict to the slice $Y\cap E=E\setminus\{j\}$. Among these $d_j$ generators, each after the first shares at least two points of $E$ with the first, since both intersections are triples on four points. For each shared $i$, the slice has probability $1/16$ conditional on $i\in Y$. Within it both generators occur with probability at least $1/16$ because at most four outside bits are required. The later occurrence has been counted twice there. Charging each later occurrence separately is valid even when several occur, since their union counts the first occurrence just once.

After multiplication by 16 in (2) this removes at least $2/16$ per later generator. The slices for different $j$ are disjoint. There are at least $\sum_j(d_j-1)_+\ge 2\cdot4-5=3$ later occurrences, as each triple misses two points. Thus $16\le65/4-3/8<16$, a contradiction.

Combining Sections 5 and 6 with the triple case of Long, **among all uniform counterexamples the fewest generators possible is six**. This holds for each of the two restricted tests. The four-uniform minimality uses finite computations. The all-rank necessary inequality is a written proof.
