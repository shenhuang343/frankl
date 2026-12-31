# The exact Frankl-completeness threshold above a fixed pair

**AI research draft without independent human peer review.** [中文](pair-optimum-zh.md) · [Lean theorem](../formal/Frankl/PairSharpCount.lean) · [Extremizers](pair-models.md) · [Checks](verification.md#the-exact-fixed-pair-threshold)

Let $V=W\sqcup\{p,q\}$ have $n=m+2$ marked elements. Take all unions of subfamilies of a finite prescription $P$. Of these, keep those contained in $V$ and containing both $p,q$, then delete the pair from each. Let $A\subseteq 2^W$ be the resulting family. We call $P$ a failure on $V$ if some finite union-closed extension of $P$ has every element of $V$ in fewer than half its rows. There is no limit on the number of extra labels. This does not require the extra elements to be rare.

**Theorem.** For every $n\ge2$, the possible values of $|A|$ in failures are precisely
$$
 0,1,\ldots,M_m,\qquad M_m=\lfloor L2^m\rfloor ,
 \qquad 0.844744041715625600724382725848<L<0.844744041715625600724382725849 .
$$
Here $L$ is the [binary limit](pair-limit.md#4-computing-the-first-strict-point). The first sufficient count is $M_m+1$. For example, on 18 marks the cutoff is 55,362. The maximum failure fraction tends to $L$ with error strictly between zero and $2^{-m}$.

The proof has two steps. First maximize the weights allowed by the auxiliary inequalities. A minimal violation of the remaining inequalities would have exactly three coordinates fixed at zero in its missing set. Next use all eight sections on these three coordinates to bound the other weights. The resulting inequality contradicts the definition of the first strict binary crossing.

## 1. The greatest auxiliary weights

It suffices to work with the pure prescription $P_A=\{X\cup\{p,q\}:X\in A\}$ since every union-closed extension contains it. Throughout the upper-bound argument $A$ may be arbitrary. For an increasing family $D$ on any cube use uniform probability and set
$$
 u=1-\Pr(D),\quad d_i=\Pr(D,i\in X)-\Pr(D,i\notin X),\quad
 s=\sum_i d_i,\quad T=\sum_i d_i^2,\quad C_w=\sum_i w_i d_i .
$$
The complementary downset has section densities $u+d_i,u-d_i$ on $i=0,1$. In particular $0\le d_i\le u$. We also use $d_i,s,T,C_w$ directly for the downset, with the zero-minus-one convention. For $t=k/2^a$ put $\phi(t)=2^{-a}\Phi_a(k)$, where $\Phi_a(k)=ak-2\sum_{z=0}^{k-1}\operatorname{popcount}(z)$. Doubling the numerator and denominator preserves the value. We use the [edge bound](pair-face.md) and the [second moment bound](pair-433.md)
$$
 s\ge\phi(u),\qquad T\ge \mu(u,s)=\tfrac32 u(1-u)-\tfrac3{10}s-\tfrac1{30}s^2 . \tag{1}
$$

Most of the argument only requires $|A|/2^m\ge865/1024$. Write $\delta=1-|A|/2^m$, $a=159/512$, $v_i=1-\Pr(A_{i1})$ for the missing fraction in the upper section and $K=\max(\{0\}\cup\{v_i\})$. Then $K\le2\delta\le a<1/3$. By the [two tests](pair-limit.md#1-a-smaller-weight-criterion), it suffices to find nonnegative weights on $W$ with
$$
 \begin{aligned}
 C_w(D)&\ge75u &&(D\supseteq A\text{ increasing}),\\
 (3+t)w_i&\le75(1-t)+C_w(E) &&(E\supseteq A_{i1}\text{ increasing on }W\setminus\{i\},\
 t=1-\Pr(E)).
 \end{aligned} \tag{2}
$$
Call the first tests principal and the second auxiliary. Among vectors satisfying just the auxiliary tests take the coordinatewise supremum $w$. The zero vector is allowed and the full $E$ gives $w_i\le25$. Each right hand side is nondecreasing in every weight, so $w$ is feasible. At every $i$ at least one auxiliary test is tight. Otherwise increase $w_i$ to the minimum of the finitely many upper bounds at $i$. These bounds are independent of $w_i$ and no other constraint worsens. A tight test satisfies
$$
 (3+t)(25-w_i)=100t-C_w(E). \tag{3}
$$
This construction is useful because all principal left sides are also nondecreasing. If any vector works, $w$ works.

[Supremum](../formal/Frankl/PairMaximal.lean) · [Tight tests](../formal/Frankl/PairTight.lean) · [Bounds](../formal/Frankl/PairAuxFloors.lean)

## 2. The numerical inequalities

The table gives $w_i\ge B$ whenever $K$ is at most the indicated cap. Where given, $w_i\ge25-\alpha v_i$ as well, and $B\phi(t)\ge100t$ for $0\le t\le b$.

| $K\le$ | $B$ | $\alpha$ | $b$ |
|---|---|---|---|
| $1/3$ | $75/4$ | | |
| $0.23$ | $20$ | $18$ | |
| $0.201$ | $22$ | $15$ | $0.05$ |
| $0.181$ | $22.75$ | | $0.051$ |
| $0.171$ | $23$ | $10.5$ | $0.054$ |
| $9/56$ | $23.5$ | $9.6$ | $15/256$ |

Indeed $75(1-t)+B\phi(t)\ge B(3+t)$ makes the constant vector feasible. The first row uses $\phi(t)\ge2t$ for $t\le1/3$. For an affine bound replace the last $B$ by $25-\alpha t$ and apply it at the tight test where $t\le v_i$. The same argument gives $w_i\ge24.4$ for $B=22$ and $v_i\le0.091$, and $w_i\ge24.85$ for $B=23.5$ and $v_i\le0.07$. By (3), $v_i\le b$ implies $w_i=25$.

Here is a rational verification rule for all the one-variable estimates below. Every decimal in an inequality is exact. Fold $z$ to $y=\min(z,1-z)$. The identities $\phi(z)=y+\phi(2y)/2$ and $\phi(z)\ge\min(2y,1-y)$ follow from the binary sum, the latter by applying the first identity twice and dropping the remainder. Iterate the identity nine times and use the lower bound on the remainder. This gives a continuous piecewise affine lower bound with breakpoints on the grid of step $1/3072$. Split each test interval at all such grid points. On each piece check both endpoints of the resulting quadratic and its vertex if convex with vertex inside. This works since all coefficients multiplying $\phi$ in lower bounds are nonnegative. The [exact script](check_pair_optimum.py) lists the expressions and implements this rule. The Lean proofs instead derive the needed lines directly.

## 3. A minimal violation

Suppose a principal test fails. Choose an inclusion-minimal downset $M\subseteq 2^W\setminus A$ with $75u>C_w(M)$, where $u=\Pr(M)$. By (1) and $w_i\ge75/4$,
$$
 1/12<u\le\delta,\qquad s(M)<4u,\qquad v_i\le a-u-d_i(M). \tag{4}
$$
Here $\phi(u)\ge4u$ up to $1/12$, and the lower section of $M$ and upper omissions of $A$ are disjoint portions of the missing mass. For any nonempty upper section of $M$, let $z=u-d_i(M)>0$. Keeping only the lower section gives a proper downset. Subtracting its nonpositive deficit $75u'-C_w'$ from the positive one gives $(75+w_i)z>C_w(M_{i1})\ge B\phi(z)$. Hence $z>b$ for every available $b$ in the table.

Let $C$ be the coordinates fixed to zero on $M$, $c=|C|$. They contribute $cu$ to $s(M)$, so $c\le3$. Delete them and let $N$ be the resulting downset of density $x=2^cu$. Write $s=s(N)$, $d=\max_i d_i(N)$ with empty maximum zero. Each remaining imbalance scales by $2^c$. If $w_i\ge H$ on $C$, then
$$
 Bs\le C_w(N)<(75-cH)x,\qquad
 \mu(x,s)\le T(N)\le ds,\qquad d\le 2^c(u-b). \tag{5}
$$
The last inequality is used only when $b$ is specified. The affine weight bound and (4) give
$$
 C_w(N)\ge (25-\alpha(a-u))s+2^{-c}\alpha\mu(x,s)=F_c(u,s). \tag{6}
$$
We may also apply the same formulas with no coordinates deleted, writing $c=0$ and ignoring the bound on $d$.

[Minimality](../formal/Frankl/PairFill.lean) · [Deletion](../formal/Frankl/PairSupportCounts.lean) · [Moment estimates](../formal/Frankl/PairResidual.lean)

## 4. Why three coordinates must be fixed

In the next table a dash in the $c$ column means apply (6) to $M$ without deleting any coordinates, with $x=u,c=0$. The interval bounds imply the appropriate cap on $K$ by (4). A fixed coordinate has $v_i\le a-2u$, so $H=24.4$ on the second through fourth rows, and $H=25$ on the last row. In rows where $c=0$, $H$ has no effect.

| $u$ | $c$ | $\alpha$ | $S$ | $R$ |
|---|---|---|---|---|
| $[1/12,0.11]$ | – | $18$ | $u+1/4$ | $\phi$ |
| $[0.11,0.14]$ | $0$ | $15$ | $3.18x$ | $u-0.05$ |
| $[0.11,0.14]$ | $1$ | $15$ | $2.132x$ | $2(u-0.05)$ |
| $[0.11,0.13]$ | $2$ | $15$ | $1.115x$ | $4(u-0.05)$ |
| $[0.14,9/64]$ | – | $10.5$ | $3u+1/64$ | $\phi$ |
| $[9/64,0.15]$ | – | $10.5$ | $8u/3+1/16$ | $\phi$ |
| $[0.15,39/256]$ | – | $9.6$ | $8u/3+1/16$ | $\phi$ |
| $[39/256,a/2]$ | $0$ | $9.6$ | $3u+0.01075$ | $u-15/256$ |
| $[39/256,a/2]$ | $1$ | $9.6$ | $2x+0.016$ | $0.182$ |

On each row $F_c(u,S)>(75-cH)x$ by quadratic minimization. The smallest margin is $1987039/3200000000$. Both $S$ and $s$ are at most one, the latter by (4) or (5). On this interval $F_c$ increases in its second argument since $-\partial_s\mu\le1/2$. Thus $s<S$. Rows marked $\phi$ have $\phi(x)\ge S$, impossible. On the other rows $\mu(x,S)>RS$ by the same quadratic test. As $\mu$ decreases in $s$, (5) forces $d>R$. Except on the last row this contradicts (5) immediately.

**Last row.** Split $N$ along a direction attaining $d$. The upper and lower sections have densities $x-d,x+d$ and boundaries $r,y$ with $s=d+(r+y)/2$. We have $0.182<d\le x-15/128<0.1935$. Thus $x-d\in[15/128,1/6]$, $r\ge3/8$ and $x+d\in[0.486,0.514]$. Each lower imbalance is at most $2d$ since the upper one is nonnegative. If $d\le0.19$, then $y\le0.536$. Otherwise $y\le0.52$. Both alternatives contradict $\mu(x+d,y)\le2dy$ since
$$
 \mu(0.486,0.536)>2(0.19)(0.536),\qquad
 \mu(0.486,0.52)>2(0.1935)(0.52).
$$

**Remaining cases with two fixed coordinates.** For $0.13\le u\le0.14$ use $B=22.75$ and $a-2u\le0.051$, giving $H=25$. On $[0.52,0.56]$, $22.75\phi(x)\ge25x$, contrary to (5).

For $39/256\le u\le a/2$ we have $B=23.5$, $H=25$, $39/64\le x\le159/256$, $s<50x/47<0.661$. Since $\mu(x,0.661)>0.2(0.661)$, $d>0.2$. If $d\le0.36$, the binary bounds on the two sections give
$$
 \phi(x-d)\ge1/2,\qquad \phi(x+d)=\phi(1-x-d)\ge2(1-x-d)+0.07.
$$
Then $s\ge1-x+0.25+0.035>0.661$. For $d>0.36$, the corresponding $v_i\le a-u-d/4<0.07$, hence $w_i\ge24.85$. Throughout this interval $\phi(x)\ge41/64$, so $C_w(N)\ge23.5(41/64)+1.35(0.36)>25x$, another contradiction. This exhausts $c\le2$. Therefore $c=3$.

[First intervals](../formal/Frankl/PairOptLower.lean) · [Second split](../formal/Frankl/PairOptOne.lean) · [Exactly three](../formal/Frankl/PairOptFinal.lean)

## 5. Quantitative bounds on the three fixed columns

Write $x=8u=1-h$ and $r_0=s(N)$. Thus $0\le h\le0.12$ and $r_0\ge\phi(h)$ by reflection. Set $\lambda=\sum_{j\in C}(25-w_j)$ and choose $i\in C$ of least weight, with a tight auxiliary family $E$. Write $t=1-\Pr(E)$, $s=s(E)$. Since $u>0.11$, $B=22$ and $w_j\ge24.4$ on $C$. Equations (3)–(5) give
$$
 Br_0<\lambda x\le\lambda\le1.8,\qquad
 \lambda\le 3(25-w_i)\le100t-C_w(E),\qquad
 0.05<t\le v_i\le31/512+h/4 . \tag{7}
$$
First $\phi(h)\ge3h$ gives $h<1/24$, so $\phi(h)\ge5h$ gives $h\le9/550$. This implies $t\le0.065$, $\phi(t)\ge4t$, and $\lambda\le12t\le0.78$. Now $\phi(h)\ge6h$ gives $h\le0.006$.

The missing rows contain two disjoint parts, $M$ in $i=0$ and the complement of $E$ in $i=1$. Their union has density $((1-h)/4+t)/2$ in the whole cube and is decreasing in each direction other than $i$. For every $\ell\ne i$, the conditional density of this union at $\ell=0$ is therefore at least its overall density. Hence
$$
 t+(1-h)/4\le2\delta,\qquad v_\ell\le a-\big((1-h)/4+t\big)/2. \tag{8}
$$
This gives $K\le0.171$, hence $B=23$ and $t>0.054$ by (3). Repeating yields $K\le9/56$, $B=23.5$ and $15/256<t\le1/16$. In this interval $\phi(t)\ge1/4$. Also $\phi(h)\ge7h$. Thus
$$
 23.5(7h)\le23.5r_0<\lambda\le100(31/512+h/4)-47/8 .
$$
Consequently $h\le0.0015$, $\lambda\le0.23$ and $s\le100t/23.5\le0.26$. Let $\eta=16(\delta-((1-h)/4+t)/2)$, sixteen times the density of all remaining omissions. We have
$$
 0\le\eta\le1/48,\qquad t+\eta\le1/12,\qquad 4t+\eta\le0.265 . \tag{9}
$$

[Choosing a tight test](../formal/Frankl/PairThreeChoice.lean) · [Two disjoint parts](../formal/Frankl/PairThreeStack.lean) · [Bounds](../formal/Frankl/PairThreeNarrow.lean)

## 6. The eight sections

Put $C=\{i,j,k\}$ and $r=d_j(E)+d_k(E)$. For $\ell\notin C$, consider **any** auxiliary test at $\ell$. Let its omitted downset be $F$ with density $v$. For each $X\subseteq C$ let $y_X,s_X$ denote the density and boundary within the section having pattern $X$. Separating the contributions from $C$ in $C_w(F)$ gives
$$
 \begin{aligned}
 8\big((99-\lambda)v-C_w(F)\big)
 &=\sum_{X\subseteq C}\left[\left(24+2\sum_{a\in X} w_a\right)y_X-C_w(F_X)\right]\\
 &\le\sum_{X\subseteq C}\big[(24+50|X|)y_X-23.5s_X\big].
 \end{aligned} \tag{10}
$$
The empty pattern contributes at most 24. On $i=0$ every pattern with $j$ or $k$ present uses only the remaining omissions. Conditioning on $\ell=1$ and on the pattern costs a factor of 16. Thus $y_X\le\eta$ there, and by downward closure also for the corresponding patterns with $i$ present. For these six sections $s_X\ge6y_X$. Their total contribution is nonpositive. The two singletons have negative coefficients, the three pairs have coefficient $-17$ and their densities are at least the triple density, whose coefficient is 33.

For $X=\{i\}$ put $y=y_X$. Let $t_{ab}$ be the missing density of $E$ at $(j,k)=(a,b)$. Conditioning further on $\ell=1$ cannot increase $t_{00}$, so $y\le t_{00}+\eta$. Since $r=(t_{00}-t_{11})/2$ and the other three densities are at least $t_{11}$, $t_{00}\le t+3r/2$ and also $t_{00}\le4t$. By (9), $y\le1/12+3r/2$ and $y\le0.265$. On that interval
$$
 74y-23.5\phi(y)\le44\max(0,y-1/12)\le66r.
$$
Apply (10) at a tight test. Since $v\le1/4$, we have $8(3+v)(24-w_\ell)\le66r+8v\lambda\le66r+2\lambda$. Thus $w_\ell\ge24-\lambda/12-11r/4$. On $j,k$ the weights are at least $25-\lambda$. Combining and using $s\le0.26$ and $\lambda\le0.23$ gives
$$
 C_w(E)\ge (24-\lambda/12-11r/4)s+(1-\lambda)r
 \ge24s-\lambda/40. \tag{11}
$$

[Section identities](../formal/Frankl/PairThreeExpand.lean) · [The exceptional section](../formal/Frankl/PairThreePartCost.lean) · [Summation](../formal/Frankl/PairThreeCharge.lean) · [Final weights](../formal/Frankl/PairThreePayment.lean)

## 7. The binary crossing and the exact counts

Now assume $|A|/2^m\ge L$, so the earlier lower bound $865/1024$ holds. By (8),
$$
 0\le t-h/4\le2\delta-1/4\le\tau,\qquad \tau=7/4-2L .
$$
For any dyadic $z=k/2^d\le\tau$ in $[0,1]$, $100z\le24\phi(z)$. Indeed the first integer $b_d$ with $25b_d>6\Phi_d(b_d)$ satisfies $(b_d-1)/2^d<\tau<b_d/2^d$ by the [strict brackets](pair-limit.md#4-computing-the-first-strict-point). Thus $k<b_d$. Also $\phi(y-z)\le\phi(y)+\phi(z)$ for $0\le z\le y\le1$. This follows termwise from $\phi(y)=\sum_{a\ge0}2^{-a}\operatorname{dist}(2^ay,\mathbb Z)$, obtained by iterating the doubling identity. The sum terminates on dyadics. Finally $\phi(h/4)=(\phi(h)+2h)/4$. Consequently
$$
 100t\le24\phi(t-h/4)+25h\le24s+6r_0+37h .
$$
Equations (7) and (11) imply $(39/40)\lambda\le6r_0+37h$. But $7h\le r_0$ and $23.5r_0<\lambda$. This contradicts $6+37/7<(39/40)23.5$ even when $r_0=0$, since $\lambda>0$. There is no principal violation. The tests give completeness.

If $m\ge3$, the [binary construction](pair-limit.md#3-failures-on-a-binary-segment) attains $\lfloor L2^m\rfloor=7\cdot2^{m-3}-b_{m-1}$ in a failure. For $m\le2$ take all nonempty subsets of $W$. Testing (2) with this increasing family forces $\sum_{j\in W}w_j\ge75$, impossible since each $w_j\le25$. This gives $2^m-1=\lfloor L2^m\rfloor$. In all cases deleting a row of minimum cardinality from a nonempty union-closed $A$ keeps it union-closed, since no union of the remaining rows can equal the deleted row. Failure persists under deleting prescriptions. Repeating produces every smaller count with no unintended unions above the pair.

The result also gives the stronger conclusion with $|H\cup\{\varnothing\}|$ in the denominator for every union-closed extension $H$. Apply completeness to $H\cup\{\varnothing\}$. If $H$ has no singleton or pair inside $V$, the [strict margin argument](atoms.md) applied to the positive weights in the rescaled certificate gives a strict majority. These results concern the marked part of a family. The general Frankl conjecture remains open here.

[Crossing](../formal/Frankl/PairProfileTarget.lean) · [All principal tests](../formal/Frankl/PairPrincipal.lean) · [Strict version](../formal/Frankl/PairSharpDensity.lean) · [Limit](../formal/Frankl/PairSharpLimit.lean) · [All counts](../formal/Frankl/PairSharpRange.lean) · [Extremal structure](pair-models.md)
