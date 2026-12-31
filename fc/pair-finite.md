# Counting the extremal pair projections through eleven marks

**AI research draft without independent human peer review.** [中文](pair-finite-zh.md) · [Threshold](pair-optimum.md) · [General form](pair-models.md) · [Lean](../formal/Frankl/PairAll.lean) · [Independent checks](check_pair_models.py)

Fix the labelled set of $n=m+2$ marks and the pair. We count distinct projections onto the other $m$ marks $W$ at the largest possible number of rows in a failure of Frankl-completeness. Different extensions giving the same projection count once.

| $n$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|---|---|---|
| $M_m$ | 0 | 1 | 3 | 6 | 13 | 27 | 54 | 108 | 216 | 432 |
| Projections | 1 | 1 | 1 | 3 | 6 | 30 | 300 | 1,575 | 5,880 | 17,640 |

## 1. At most six marks

In every dimension a failing pure prescription $P_A$ requires $\varnothing\notin A$, since prescribing the pair itself gives completeness. Also $A$ has at most two singleton rows. Otherwise on the three corresponding coordinates it generates all seven nonempty subsets above the pair, enough by the [433/512 criterion](pair-433.md) on those five marks. Applying completeness to fewer marks is legitimate since the conclusion then still names a mark in the original set.

For $m\le4$ the count $M_m=2^m-1-m+\min(m,2)$ forces all subsets of size at least two and exactly $\min(m,2)$ singleton rows. Conversely every such choice gives a failure. For $m\le2$ use the [short transversal test](../formal/Frankl/PairSharpSmall.lean). For $m=3,4$ take the two singletons as $J$, any $i\notin J$, and all nonempty subsets of $W\setminus\{i\}$ as the upper family $E$. In the [general form](pair-models.md) this gives exactly the stated rows. In particular for $m=4$ the pair outside $J$ is present. Here $b_{m-1}=1$ and $24(m-1)+2<100$. There are $\binom m{\min(m,2)}$ choices.

[Singletons](../formal/Frankl/PairSingletons.lean) · [Construction](../formal/Frankl/PairSmallModel.lean) · [Counting](../formal/Frankl/PairSmallList.lean)

## 2. Seven to eleven marks

For $5\le m\le9$ the exact maximum is $27\cdot2^{m-5}$. Choose $i\in W$, then a two-set $J$ and a four-set $R$ in $S=W\setminus\{i\}$. They may intersect. The complete list is
$$
 A_{i0}=\{X\subseteq S:X\cap J\ne\varnothing\},\qquad
 A_{i1}=\{X\subseteq S:X\cap R\ne\varnothing\}. \tag{1}
$$
Each has the correct size since the two sections have densities $3/4$ and $15/16$. In the upper section every nonzero imbalance is $1/16$, on the four coordinates in $R$. Thus the cost in the [strict test](pair-models.md) divided by the number of omissions is $96+|J\cap R|<100$. This proves failure. The [uniqueness proof](../formal/Frankl/PairPivot.lean) recovers $i,J$ and the upper section, whose singleton rows recover $R$. Hence the number of projections is $m\binom{m-1}{2}\binom{m-1}{4}$.

The nontrivial point is that (1) exhausts the list. Here the fraction $27/32$ is below the $865/1024$ needed for the earlier three-coordinate argument. We give an independent integer reduction at this size.

## 3. Integer tests for a minimal violation

Assume a failure with $|A|/2^m\ge27/32$. Use Sections 1–3 of the [threshold proof](pair-optimum.md) with $a=5/16$ instead of $159/512$. Only the cap $2\delta\le a$ was used there. Again take a minimal violating downset $M$, its fixed zero coordinates $C$ of size $c\le3$, and the remaining downset $N$. Write $u=\Pr(M)$ and $k=512u$. This is integral because $m\le9$. All scaled counts below can equivalently be obtained by allowing unused coordinates to vary freely.

First $58\le k\le80$. The upper bound is $u\le5/32$. For the lower bound use $u>1/12$ and $K\le5/16-u<0.23$. If $u\le57/512$, the affine bound of slope $-18$, the lower bound $s(M)\ge u+1/4$, and
$$
 (25-18(5/16-u))(u+1/4)+18\mu(u,u+1/4)>75u
$$
contradict the principal violation. This quadratic is concave, so its endpoint values suffice.

Each weight is at least $B$, each on $C$ is at least $H$, and in every remaining direction $i$ the scaled size $l=256(u-d_i(M))$ of the upper section is at least $l_0$. These are direct applications of the auxiliary table using $K\le5/16-u$, $v_j\le5/16-2u$ on $C$, and the strict lower bounds for nonempty upper sections.

| $k$ | $B$ | $H$ | $l_0$ |
|---|---|---|---|
| $58,\ldots,72$ | $22$ | $24.4$ | $13$ |
| $73,\ldots,77$ | $23$ | $25$ | $14$ |
| $78,\ldots,80$ | $23.5$ | $25$ | $16$ |

Put $T=2^{9-c}$ and $Q=\lceil(75-cH)k/B\rceil$. Then $N$ has scaled size $k$ and boundary $Ts(N)<Q$. For $c=3$ this gives $k\le64$, $Q\le6$. The minimum nonzero boundary in dimension six is at least six in integer units, so $k=64$.

For $c\le2$ take a direction of maximum imbalance in $N$. Write $a=8-c$ locally so $T=2^{a+1}$. The upper and lower section sizes are $l,z=k-l$, and the imbalance is $D=k-2l$ in integer units. Define the test $P(a,k,l,Q)$ by
$$
 \begin{gathered}
 0\le 2l\le k,\qquad k-l\le 2^a,\qquad
 D+\Phi_a(l)+\Phi_a(k-l)<Q,\\
 45k(T-k)\le(9T+Q+30D)Q .
 \end{gathered} \tag{2}
$$
The first line follows by splitting the boundary. The second follows from $\mu(k/T,Q/T)\le\mu(k/T,s(N))\le (D/T)s(N)\le DQ/T^2$. For $c<2$ split the lower section again along one of its own largest directions. Its imbalance is at most $D$ in these units because the corresponding upper imbalance is nonnegative. Thus some $0\le j\le z/2$ must satisfy
$$
 z-2j\le D,\qquad P(a-1,z,j,Q-D-\Phi_a(l)). \tag{3}
$$
Use the new value of $T$ for the smaller dimension. There are only $3\cdot23\cdot41=2829$ triples $(c,k,l)$ to check, taking $0\le l\le40$. Of these, 24 pass $l\ge l_0$ and (2). Imposing (3) when $c<2$ leaves exactly
$$
 (c,k,l,Q)=(2,80,16,86).
$$
Both [Lean kernel evaluation](../formal/Frankl/PairIntegerCheck.lean) and the [integer script](check_pair_models.py) implement the finite test. In particular the second split recomputes the lower-section budget after paying for the first split and its upper section.

[Integer reduction](../formal/Frankl/PairResidualCase.lean) · [Volume range](../formal/Frankl/PairFiniteVolume.lean) · [Two possibilities](../formal/Frankl/PairFiniteFork.lean)

## 4. Determining both sections

**Two fixed columns.** Here $u=5/32$. Let $i$ be the splitting direction and $J=C$. The upper section of $M$ has density $1/16$, hence the lower section has density $1/4$. Its rows avoid $J$, so they fill the entire subcube avoiding $J$. For the complement $E$ of the upper section, minimality from Section 3 of the threshold proof gives $23.5s(E)<100/16$.

**Three fixed columns.** Here $u=1/8$ and $M$ fills the subcube avoiding $C$. Some $i\in C$ has $w_i<25$ by the principal violation. Put $J=C\setminus\{i\}$ and take a tight auxiliary test $E$ at $i$. Its missing fraction satisfies $0.05<t\le5/16-2u=1/16$. Counting the disjoint omissions as in (8) of the threshold proof gives $v_\ell\le5/16-(1/4+t)/2$ for $\ell\ne i$. Thus $K\le0.171$, so $t>0.054$ and $256t\ge14$. Substitution gives $K\le9/56$ and $t>15/256$. Integrality now gives $t=1/16$ and the tight test yields $23.5s(E)<100/16$.

In both cases $A$ is contained in the family with lower section meeting $J$ and upper section $E$. Their sizes agree. Now $256s(E)<69$, and on splitting in **any** direction the upper part of the omitted downset has scaled size $0\le l\le8$. The lower bounds $16-2l+\Phi_7(l)+\Phi_7(16-l)$, in order, are
$$
 64,\ 70,\ 72,\ 74,\ 72,\ 74,\ 72,\ 70,\ 64.
$$
Thus every direction of the omitted downset is fixed to zero or has equal sections. In the latter case the sections are identical by nesting. The omitted set is therefore exactly the cube avoiding the fixed directions. Its density $1/16$ forces four of them. They form $R$ in (1), proving exhaustiveness.

[Split bounds](../formal/Frankl/PairFourPattern.lean) · [Forced form](../formal/Frankl/PairFourForced.lean) · [Converse](../formal/Frankl/PairFourTest.lean) · [Count](../formal/Frankl/PairDifferent.lean) · [Exact list](../formal/Frankl/PairAllModels.lean)
