# Three marked points with an exterior degree gap of four

**AI research draft without independent human peer review.** [中文证明](three-marks-zh.md) · [Lean theorem](../formal/Frankl/ThreeMarks.lean) · [Checks and reproduction](verification.md#three-mark-completion)

**Theorem.** Let $G$ be a finite union-closed family containing $\varnothing$, with $m\ge10$ distinct members. Mark three distinct points $a,b,c$ of the ground and write $T=\{a,b,c\}$. Suppose
$$
 2d_x\le m\quad(x\in T),\qquad 2d_x+8\le m\quad(x\notin T).
$$
There is a union-closed family on the same ground or a subset, with at least two and at most $m+7$ members, in which every degree is strictly below half. No condition on generators is needed. If some point outside $T$ occurs, the size assumption follows from the second inequality.

[Long's three-mark theorem](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/ideals.md) proves the conclusion with $12$ in place of $8$. His proof already gives $8$ when all bare rows occur, and identifies two types of missing traces where the cost can exceed seven. We show how to finish both types by **adding a second trace at a possibly larger base**. The two additions, including closure and any final one-mark step, use at most seven new rows altogether. The choice of the second base matters even on five points.

**Projection consequence.** Let $F$ be a strict counterexample minimized first by the number of rows and then by the size of its ground, with $\varnothing\in F$. Drop at least one point and identify repeats, and let $G$ be the resulting family, or a union-closed subfamily on the remaining points containing $\varnothing$. Suppose $|G|=2h\ge10$ and $|G|+7\le |F|$. Given three distinct remaining points of degrees at most $h$, there must be a **fourth** point of degree at least $h-3$. In particular this applies when all three are at half. Otherwise the theorem gives a smaller strict failure, or one of the same size as $F$ on fewer points. The tie is essential when exactly seven rows have been lost.

Using the separate [701-member result](bridge.md), the same fourth-point conclusion holds for any such even-sized $G$ through 692 rows, whether or not it comes from a projection. This finite example is independent of the proof of the theorem. The result does not resolve Frankl's conjecture.

## 1. Deficits, smaller sets of marks and the cost of a change

Put $f_x=m-2d_x$. Each insertion costs at most one unit of deficit at each exterior point, as does each deletion. An insertion increases $f_x$ by one for an omitted point and decreases it by one for an included point. A deletion reverses those signs. We may stop as soon as all deficits are positive.

We give the [one- and two-mark arguments](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/completion.md) for the precise scope needed below. With $k=1,2$ marks and nonnegative marked deficits, exterior deficits at least $2^k$ suffice to produce strict failure with size increase at most $2^k-1$. We require at least three rows for one mark, and at least five for two.

* A mark $i$ at half with $\{i\}$ present is a cube factor. The map $X\mapsto X\cup\{i\}$ injects the absent side into the present side and the sizes agree. Keep the rows omitting $i$. All other degrees and the size are halved. The remaining exterior deficits are at least $2^{k-1}$. This reduction works also for $k=3$.
* If $i$ is at half without a singleton, some $W$ through $i$ has $W\setminus\{i\}$ absent. Otherwise erasing $i$ injects the present side into the absent side while missing the empty row. For one mark choose such a missing erasure $U$ maximal under inclusion. Adjoining $U$ preserves closure. For an old row $X$ through $i$ the union is old, and for other $X$ any missing $U\cup X$ would be another missing erasure. Thus one addition suffices.
* For two marks at half without singletons, choose a maximal missing bare row $B$ as in Section 2 if one exists. Adjoining $B$ adds itself and possibly one or both of $B\cup\{i\}$ for the two marks. With one or three additions all deficits are positive. With two additions, at most one mark remains at half and every other deficit is at least two. Apply the one-mark result. If all bare rows are present, any row $W$ with a missing erasure at one mark must contain the other. A smallest subrow of $W$ through the other must contain both, since otherwise adjoining it to the bare row gives the missing erasure. This subrow is a generator, so delete it. If initially only one mark was at half, every other positive deficit was even, so the one-mark step applies directly.

In the three-mark argument, if we have made $t$ changes and the marked deficits have increased by at least the entries of a nonnegative vector $v$, let $j$ count its zero entries. If $j\le2$, the positive entries are at least $2^j$, and $t+2^j\le8$, we may finish. Indeed the exterior deficits are at least $8-t\ge2^j$, and at most $2^j-1$ more rows are needed. All applications below have at least six rows left before invoking the smaller cases.

## 2. The first addition

For a row $X$, its **base** is $X\setminus T$ and its **trace** is $X\cap T$. A base is occupied if it occurs this way. It is bare if it is also a row. We write traces as $0,a,b,ab,\ldots$ and $Bt$ for $B\cup t$.

Suppose some occupied base is missing as a bare row. Choose an inclusion-maximal such $B$. Put
$$
 K_B=\{X\cap T:X\in G,\ X\setminus T\subseteq B\},\qquad
 L_B=\{t:Bt\in G\},\qquad D=K_B\setminus L_B .
$$
The empty trace belongs to $D$. The full trace cannot belong to $D$, since a witness below $B$ could be joined to any row at $B$. Adjoining $B$ and closing under unions gives exactly
$$
 H=G\cup\{B\cup X:X\in G\},\qquad H\setminus G=\{Bt:t\in D\}.
$$
In fact any larger exterior part $C$ of $B\cup X$ is occupied, by joining $X$ to an old row at $B$. Hence $C$ is bare by maximality and $C\cup X=B\cup X$ is old. Every occupied base containing $B$ is now bare. The same step applies to any set of marks.

A generator is a nonempty row that is not a union of two proper subrows. Call a pair $ij\in D$ selected if $i$ or $j$ is missing from $D$ as a singleton. Say $j\notin D$. Then $j\notin K_B$ as a singleton. Indeed if it were available, $Bj$ would already be present, and joining it to a witness for $ij$ would give the absent $Bij$. A smallest row through $j$ inside that witness therefore has trace $ij$ and is a generator. Its exterior is strictly contained in $B$, since $Bij$ is absent. It remains a generator after the addition as none of the new rows is a subset of it. Distinct selected pairs have distinct generators, and we may remove them simultaneously.

## 3. The ordinary cases

If all three pairs are selected, skip the addition and remove a generator of each of the three pair types from $G$. This increases each marked deficit by one.

Otherwise write $S=\{i\in T:i\in D\text{ as a singleton}\}$ and let $p$ count selected pairs. Except for Section 4, make the addition and remove one generator for each selected pair. The net marked increment is exactly the contribution of the unselected part $D_0$ of $D$, since each selected trace cancels with its deletion. The number of changes is $t=|D_0|+2p$.

Here is the complete check up to relabelling. The column headed $t$ gives upper bounds.

| $S$ | $D_0$ | increment on $a,b,c$ | $t$ | $j$ |
| --- | --- | --- | ---: | ---: |
| $0$ | $0$ | $1,1,1$ | 5 | 0 |
| $a$ | $0,a$ | $0,2,2$ | 6 | 1 |
| $ab$ | $0,a,b$ | $1,1,3$ | 7 | 0 |
| $ab$ | $0,a,b,ab$ with $p=0$ | $0,0,4$ | 4 | 2 |
| $abc$ | $0,a,b,c$ | $2,2,2$ | 4 | 0 |
| $abc$ | $0,a,b,c,ab$ | $1,1,3$ | 5 | 0 |
| $abc$ | $0,a,b,c,ab,ac$ | $0,2,2$ | 6 | 1 |
| $abc$ | $0,a,b,c,ab,ac,bc$ | $1,1,1$ | 7 | 0 |

Each row meets the test in Section 1.

## 4. Moving the second addition

The remaining types have $S=\{a,b\}$, $ab\in D$ and at least one selected pair, which we take to be $ac$. Thus
$$
 D=\{0,a,b,ab,ac\}\quad\text{or}\quad D=\{0,a,b,ab,ac,bc\}.
$$
Perform the first addition and **keep** all the original generators. In $H$ the rows $Bac$ and $Babc$ are present, the second by taking a union with $Bb$. The row $Bc$ is still absent, since the trace $c$ is unavailable below $B$ by the selected-pair argument.

Choose an inclusion-maximal occupied base $V\supseteq B$ in $H$ for which $Vc$ is missing. It exists and is bare. Adjoin $Vc$ and close under unions. For any $X\in H$ the exterior part $W$ of $Vc\cup X$ is occupied, since $V\cup X\in H$. If $W$ strictly contains $V$, then $Wc$ is present by maximality, and $Wc\cup X=Vc\cup X$ is old. Thus all new rows have base $V$ and contain $c$.

At $V$ the traces $ac,abc$ already occur, by joining $V$ with the corresponding rows at $B$. The only possible new rows are therefore $Vc$ and $Vbc$. The first is new. In the six-trace case $Bbc$ is present as well, so only the first can be new. The increments are

| first addition | second addition | total marked increment | changes | further additions needed at most |
| --- | --- | --- | ---: | ---: |
| five traces | $c$ | $0,2,2$ | 6 | 1 |
| five traces | $c,bc$ | $1,1,1$ | 7 | 0 |
| six traces | $c$ | $1,1,1$ | 7 | 0 |

This meets the same test. In these two cases adding at a second base replaces the cost-nine and cost-eleven operations in [Long's table](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/ideals.md#2-all-local-cases).

**Why the base may have to move.** Use two exterior points $x,y$. Put the six traces $0,a,b,ab,ac,abc$ at each of $0,xy$ and put only $abc$ at $x$. This gives 13 union-closed rows. The first addition at $x$ gives 18 rows. Forcing the two remaining traces at $x$ would fail, since $xc\cup xy=xyc$ is absent. The second addition at $xy$ gives the two rows $xyc,xybc$ instead. The result has 20 rows and each marked deficit has increased by one. This example tests the change of base without imposing the frequency assumptions.

## 5. If every occupied base is bare

We give a short variant of [Long's all-bare argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/ideals.md#3-when-every-bare-row-is-present). Remove a singleton factor if available at half, as in Section 1. Assume henceforth that no mark at half has a singleton. If every deficit is positive, stop.

Every mark $i$ at half occurs with another mark on some generator. To see this, take a row $W$ with missing $i$-erasure. Start with the bare part of $W$ and join to it all subrows of $W$ omitting $i$. The result misses a second mark $j$ in $W$, since the erasure is absent. A smallest subrow of $W$ through $j$ is a generator containing both.

Take such a generator $X$. If it covers all marks at half, remove it and finish. Every positive deficit was even. Otherwise choose a mark at half missed by $X$ and a generator $Y$ containing that mark and a second one. The union of the two generators covers the three marks and their intersection contains at least one. Delete both. The marked deficits do not decrease, and their sum increases by at least two. Every bare row survives. No new mark can reach half, and no singleton can appear. The same argument can therefore be used a second time.

After two such rounds the exterior deficits are at least four and the sum of the marked deficits is at least four. If just one mark remains at half, use evenness and the one-mark step. If two remain at half, the third has deficit at least four, so use the two-mark step. The argument starts with at least ten rows and deletes at most four before this last step. This completes the proof.

**Verification scope.** [ThreeMarks.complete](../formal/Frankl/ThreeMarks.lean) proves the general theorem in Lean. [ThreeMarks.on_smaller_ground](../formal/Frankl/ThreeMarks.lean) and `projected` include transport to a ground omitting a given point and the equal-size case. The [finite 701-row application](bridge.md) uses additional written and computational inputs. The [small tests](verification.md#three-mark-completion) are separate from the proof.
