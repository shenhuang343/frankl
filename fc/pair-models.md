# All extremal projections above a pair

**AI research draft without independent human peer review.** [中文](pair-models-zh.md) · [Exact threshold](pair-optimum.md) · [Lean equivalence](../formal/Frankl/PairAll.lean) · [Finite cases](pair-finite.md) · [Checks](verification.md#projections-at-the-maximum)

Fix $V=W\sqcup\{p,q\}$, $n=|V|=m+2$. For an arbitrary prescription take the internal unions containing $p,q$ and delete the pair. Which families $A$ can occur this way at the maximum failure size $M_m=\lfloor L2^m\rfloor$? Failure on $V$ means that some finite union-closed extension makes every element of $V$ rare, with frequency strictly below $1/2$. We allow an infinite supply of labels for finite extensions.

## 1. A necessary and sufficient description

For $m\le2$ take all nonempty subsets of $W$. For $m\ge3$ put $d=m-1$ and $N=2^d$. Choose $i\in W$ and $J=\{j,k\}\subseteq S=W\setminus\{i\}$. Let $b_d$ be the [first strict crossing](pair-limit.md#4-computing-the-first-strict-point) of $25b>6\Phi_d(b)$. Take an increasing family $E\subseteq 2^S$ with exactly $b_d$ omissions. Set
$$
 A=\{X\subseteq S:X\cap J\ne\varnothing\}
 \ \cup\ \{\{i\}\cup X:X\in E\}. \tag{1}
$$
For $a\in S$ let $D_a$ be the number of omitted rows without $a$ minus the number with $a$, and $B=\sum_{a\in S}D_a$.

**Theorem.** These are exactly the extremal projections, subject in (1) to just one more condition
$$
 \boxed{24 B+D_j+D_k<100 b_d.} \tag{2}
$$
Each such projection is union-closed and realized by prescribing just $P_A=\{X\cup\{p,q\}:X\in A\}$. For $m\ge5$ the representation (1) is unique even before imposing (2). Thus for a given (1) in that range the pure prescription is Frankl-complete exactly when $24B+D_j+D_k\ge100b_d$. Additional prescribed rows can force completeness even if (2) holds.

In particular, every maximum failure has a three-element transversal in its projection when $m\ge3$. The only singleton rows in (1) are $\{j\},\{k\}$. At $m=3,4$ and at $5\le m\le9$ there are simpler explicit lists in the [finite case proof](pair-finite.md).

**Sufficiency.** Equation (1) has $3N/4+N-b_d=M_m$ rows. Both sections are increasing, so their indicated combination is union-closed. Every row meets $\{i,j,k\}$. The [forced-weight inequality](pair-limit.md#2-a-triple-forces-three-weights) for a complete prescription, at coordinate $i$ and test $E$, is the reverse weak inequality to (2). This proves failure. The proof for $m\le2$ is in the [threshold argument](pair-optimum.md).

**Uniqueness.** The increasing $E$ omits the empty set because $b_d>0$, so the two singleton rows determine $J$. If $d\ge4$, $b_d/2^d\le b_4/16=1/16$ by nesting of the binary intervals. The rows avoiding $J$ all contain $i$. If all also contained some $\ell\in S\setminus J$, every row of $E$ would meet $J\cup\{\ell\}$, forcing its density down to at most $7/8$. Thus $i$ is recovered as the only common element of the rows avoiding $J$. Its upper section recovers $E$.

[Sufficiency](../formal/Frankl/PairSharpModels.lean) · [Uniqueness](../formal/Frankl/PairPivot.lean) · [One test from seven marks](../formal/Frankl/PairAllModels.lean)

## 2. At least twelve marks force equality of both sections

It remains to prove necessity. A witnessing extension for any original failure is also one for $P_A$, since it contains every nonempty union used to obtain the projection. It therefore suffices to treat $P_A$, and we do not assume closure of $A$ in the argument. Here take $m\ge10$ and $|A|=M_m$. Then $|A|/2^m\ge865/1024$ by $b_9=31$ and nesting. Use the greatest weights and equations (1)–(11) of the [threshold proof](pair-optimum.md). At least one principal test fails, since the auxiliary tests hold. Thus there is a minimal violation with fixed triple $C=\{i,j,k\}$ and tight test $E$ at $i$. Keep $t,s,r,h,r_0,\lambda,\eta$ from that proof.

The conclusion $t-h/4\le \tau$ used in the threshold proof is no longer available. But we have lost less than one row. Since $|A|>2NL-1$ and $t+(1-h)/4\le2\delta$,
$$
 t-h/4-1/N<\tau=7/4-2L . \tag{3}
$$
Suppose $h>0$. The restriction to the all-zero pattern of $C$ has dimension $d-2$. Its nontrivial omitted downset has density $1-h$ and boundary $r_0$. The boundary in an $a$-cube of any nonempty proper downset is at least $a/2^a$. Indeed $\Phi_a(k)\ge a$ for $0<k<2^a$, by reflection and induction using $\Phi_a(k)=k+\Phi_{a-1}(k)$ up to the midpoint, where $2^{a-1}\ge a$. Consequently
$$
 1/N\le h/4,\qquad d/N\le r_0/4+h/2 .
$$
The left side of (3) is positive by $h\le0.0015$ and $t>15/256$. Apply the crossing bound there and use subadditivity twice, including the one-point value $\phi(1/N)=d/N$.
$$
 \begin{aligned}
 100t&\le24s+6r_0+37h+100/N+24d/N\\
 &\le24s+12r_0+74h .
 \end{aligned}
$$
By (7) and (11) of the threshold proof this implies
$$
 (39/40)\lambda\le12r_0+74h\le (12+74/7)r_0
 < (39/40)(23.5)r_0 ,
$$
contradicting $\lambda>23.5r_0$. Hence $h=0$.

Thus $M$ is the entire subcube avoiding $C$. The original $A$ lies inside the right side of (1), with $J=C\setminus\{i\}$. Furthermore $100t\ge C_w(E)+\lambda\ge24s+(39/40)\lambda>24s$, so $Nt\ge b_d$. Consequently (1) contains at most $M_m$ rows. Inclusion forces equality, $Nt=b_d$ and $\eta=0$.

[One row](../formal/Frankl/PairNonempty.lean) · [Vanishing of $h$](../formal/Frankl/PairNoExtra.lean) · [Equality](../formal/Frankl/PairCompleteStack.lean) · [Sections](../formal/Frankl/PairShape.lean)

## 3. Recovering the strict inequality

We still need the term $D_j+D_k$. Since $15/256<t\le31/512$,
$$
 100t-24s\le100t-24\phi(t)\le 1/128 .
$$
For $t\le23/384$ use $\phi(t)\ge1/4$. Above that point four doublings and reflection give $\phi(t)=4t+\phi(1-16t)/16\ge4t+5(1-16t)/16$. It follows from (7) and (11) of the threshold proof that $\lambda\le0.009$. Retaining the full first lower bound in (11) gives
$$
 1/128\ge(1-s/12)\lambda+(1-\lambda-11s/4)r,\qquad r\le0.03 .
$$
Return to the exceptional pattern $\{i\}$ in the eight sections. Its density $y$ now satisfies $y\le t+3r/2\le0.11$ since $\eta=0$. Here $74y-23.5\phi(y)\le0$ by the bounds $4y$ up to $1/12$ and $y+1/4$ thereafter. The term $66r$ in that calculation can be dropped. Each exterior weight is at least $24-\lambda/12$. Thus
$$
 100t\ge C_w(E)+\lambda
 \ge24s+r+(1-s/12-r)\lambda>24s+r.
$$
Multiplying by $N$ proves (2). Together with the [small cases](pair-finite.md), this completes the classification in every dimension.

[Small slack](../formal/Frankl/PairLowCharge.lean) · [Strict inequality](../formal/Frankl/PairExactCharge.lean) · [Classification](../formal/Frankl/PairSharpModels.lean) · [All dimensions](../formal/Frankl/PairAll.lean)
