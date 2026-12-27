# A boundary estimate for Frankl’s conjecture at density 1/18

> The [delayed estimate](../layers/README.md) improves the sufficient density to $3497/67500<1/19$. The exit lemma proved here is used in that argument.

[中文证明](proof-zh.md) · [Prerequisite proofs](../audit/density-zh.md) · [Lean files](../formal/README.md) · [Certificates](sections/) · [Two checkers](verify.py) and [unrounded replay](check_fraction.py)

OpenAI Codex, 27 December 2026. Research draft, awaiting independent human review. All comparisons below are to specified versions. No priority claim is intended.

## Result

Put $I=\bigcup\mathcal F$, $1\le n=|I|<\infty$, for a union-closed family of distinct sets. A partition algebra consists of all unions of the blocks of a partition of $I$, including the empty union. Set

$$
 \rho=\frac{31079}{560000}=0.0554982142857\ldots <\frac1{18}.
$$

**Theorem.** If $|\mathcal F\cup\{\varnothing\}|\ge\rho 2^n$, some point occurs in strictly more than half of $\mathcal F$, unless $\mathcal F$ is a partition algebra. In a partition algebra all frequencies equal $1/2$.

**Weighted version.** Let $V>0$ on $\mathcal F$ be nondecreasing under inclusion with $V(I)=1$. If $2^{-n}\sum_{X\in\mathcal F}V(X)\ge\rho$, some point has weighted frequency strictly above half, unless $\mathcal F$ is a partition algebra with constant weight.

The argument continues the work of [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and [Long v2](https://hexagonmath.org/pdf/2612.08301v2) (density $3/50$) and the [previous note](../density/README.md) ($3293/56000<1/17$). We reuse the ordering, the stopping argument and the same combination of signs as in the previous note. We prove a refinement of cube edge isoperimetry for downsets with vertices having few exits. We then reserve a disjoint set of edges in the transfer inequality to use this refinement. Four tables suffice without a case distinction involving later shadows.

## 1. Isoperimetry with a penalty for too few exits

An exit from $y$ in a downset $H$ of the $d$-cube is an edge from $y$ to an upper neighbour outside $H$. Let $e_H(y)$ count these exits. Put $z=|H|/2^d$, let $\partial H$ count all boundary edges divided by $2^d$, and write $u_+=\max(0,u)$. For integers $m\ge0$ put

$$
 D_m(H)=2^{-d}\sum_{y\in H}(m-e_H(y))_+,\qquad
 G_m(z)=2\sum_{i=1}^m(z-2^{-i})_+ .
$$

The minimum normalized boundary at $z=k/2^d$ is $\phi(z)=(dk-2f(k))/2^d$, where $f(k)$ counts the ones in the binary expansions of $0,\ldots,k-1$. The [edge proof](../audit/density-zh.md) derives this by splitting the cube and using $f(a+b)\ge f(a)+f(b)+\min(a,b)$.

**Lemma 1.** For every such $H$ and every integer $m\ge0$,

$$
 \partial H\ \ge\ \phi(z)+D_m(H)-G_m(z). \tag{1}
$$

For example, at density at most $1/4$ every vertex with no exits costs two extra boundary units, and each vertex with just one exit costs one, in unnormalized counts. At a subcube of codimension $m$ equality holds in (1).

**Proof.** Write $L_m(H)=2^d D_m(H)$, $g_m(N,k)=N G_m(k/N)$ and $U(H)=f(|H|)-e_{\rm int}(H)$, with $e_{\rm int}$ the number of internal edges. Thus (1) asks for $L_m(H)\le2U(H)+g_m(2^d,|H|)$. At $m=0$ this is ordinary isoperimetry. In dimension zero the nonempty case follows from $G_m(1)=2m-2+2^{1-m}\ge m$ for $m\ge1$.

Induct on dimension, proving all orders together. Split $H$ into a lower face $A$ and an upper face $B\subseteq A$, each in a cube of size $N=2^{d-1}$. Let $a=|A|$, $b=|B|$. Then

$$
 \begin{aligned}
 \Delta&=f(a+b)-f(a)-f(b)-b\ge0,\\
 U(H)&=U(A)+U(B)+\Delta,\\
 L_m(H)&\le \min\{L_m(A),L_{m-1}(A)+b\}+L_m(B).
 \end{aligned}
$$

Indeed every vertex in $A\setminus B$ gains one exit, and at each of the $b$ remaining lower vertices the shortfalls at orders $m$ and $m-1$ differ by at most one. It remains to show

$$
 \min\{g_m(N,a),g_{m-1}(N,a)+b\}+g_m(N,b)
 \le g_m(2N,a+b)+2\Delta . \tag{2}
$$

Set $M=N/2^m$ and let $r$ run through $M,2M,\ldots,N/2$. Since
$(a-r)_++(b-r)_+-(a+b-2r)_+=\min\{(a-r)_+,(r-b)_+\}$, (2) is equivalent to

$$
 T=\sum_r\min\{(a-r)_+,(r-b)_+\}\le \Delta+(a-M-b/2)_+ . \tag{3}
$$

If $a\le M$ the sum vanishes. If $a\ge2M$, bound each summand by $(a-r)_+-(a-2r)_+$. For $b\le2M$ the first summand saves $\min(M,b)\ge b/2$ over this bound, and the bounds telescope to $a-M$. For $b>2M$ start the telescoping at the first $r>b$, if one exists. This gives at most $(a-r)_+\le(a-M-b/2)_+$.

It remains to consider $M<a<2M$. Now $M$ must be an integral power of two. We may assume $b<M$, since otherwise $T=0$. Put $s=a-M$, so $T=\min(s,M-b)$. If $s+b\le M$, then $f(M+t)=f(M)+f(t)+t$ for $0\le t\le M$ gives $\Delta=f(s+b)-f(s)-f(b)\ge\min(s,b)$. This proves (3). If $s+b>M$, apply the same argument to $(2M-b,2M-a)$. Complementing in a cube of size $2M$ and swapping preserves $\Delta$, by $f(2M-t)+t\log_2(2M)=f(2M)+f(t)$. Hence $\Delta\ge\min(M-s,M-b)$. For $s\le b$ this covers $T$ by itself, and for $s>b$ add $s-b\le(s-b/2)_+$. This proves (3), completing the induction.

Only $m=1,2$ will be used. [Shortfall.lean](../formal/Frankl/Shortfall.lean) proves the precise integer formula up to $m=d+1$, and for all orders the linear continuation from $\min(m,d)$. Above dimension $d$, each new term in $G_m$ is at least $z$, so this implies (1). For any $m$ one may also replace $G_m(z)$ by $\min_{0\le i\le m}(G_i(z)+(m-i)z)$, since $D_m-D_i\le(m-i)z$.

## 2. Signs, shadows and transfer

Complement all rows to get the intersection-closed family $\mathcal D$ with nonincreasing weights $W(X)=V(I\setminus X)$, $\varnothing\in\mathcal D$, $W(\varnothing)=1$. Define

$$
 \alpha=2^{-n}\sum_{X\in\mathcal D}W(X),\qquad
 t_i=2^{-n}\sum_{X\in\mathcal D} W(X)(2\mathbf1_{i\in X}-1).
$$

We assume all $t_i\ge0$, which is equivalent to absence of a strict majority in $\mathcal F$. For a chosen prefix $A$ and $i\notin A$ use the downset

$$
 K_i^A=\{y\subseteq I\setminus(A\cup\{i\}):
 A\cup y\subseteq X\text{ for some }X\in\mathcal D,\ i\notin X\}.
$$

Choose a minimizing point for the density of $K_i^A$ in its own cube while the minimum is less than $1/3$, stopping otherwise. Number the points in the order chosen. If $A=[s-1]$ and $s$ is chosen, put

$$
 \mathcal E_s=\{x\subseteq I\setminus[s]: A\cup x\in\mathcal D\},\qquad
 \kappa_s=|\downarrow\mathcal E_s|/2^{n-s}.
$$

This is the minimum just used. Every nonempty section contains the empty tail. Indeed, if $i>s$ is in the intersection of the section, a row containing $A$ and omitting $i$ could be intersected with a section row to give a contradiction. Thus $K_i^A$ would be empty while $\kappa_s>0$.

We bound the score $S(a)=a\,\alpha_s+\sum_{i>s}t_i^{(s)}$, using mass and signs in the section's own cube of dimension $d=n-s$. For weighted sections integrate over the ideals $\mathcal E$ cut out by $W\ge u$, $0<u\le1$. Each ideal is intersection-closed and closed downward within its section. Work with one nonempty ideal, with unit weights.

Every $y\in K=\downarrow\mathcal E$ generates $X=x(y)$, the intersection of the rows of $\mathcal E$ containing it. Put $J_X=|\{y:x(y)=X\}|$, $J(y)=J_{x(y)}$, $v(y)=1/J(y)$, $O(y)=x(y)\setminus y$. Extend $v$ by zero and $J$ by infinity outside $K$. Adjoining $Z\setminus X$ injects generators of $X$ into those of $Z$ for $X\subseteq Z$. Thus $J$ is nondecreasing and $v$ nonincreasing. Define

$$
 H_r=\{J\le r\},\quad z_r=\mu(H_r),\quad x_j=\mu\{J=j\},\quad
 p_r=\frac1{r(r+1)},\quad r_j=\frac{2f(j)}j ,
$$

where $\mu$ denotes uniform measure. In particular $H_r$ is a downset. Variation $\partial v$ is the sum of absolute edge differences divided by $2^d$. Summing signs first at the generator and then at its closure gives

$$
 S(a)=a\sum_j x_j/j +2\mathbb E_\mu[v|O|]-\partial v . \tag{4}
$$

Here and below products involving $O$ outside $K$ are zero. Each missing coordinate counts one edge internal to the class, so at size $j$ the middle term contributes at most $x_j r_j/j$.

Take $b\le\kappa_s$, $b\ge0$ and $0\le c\le1$ with $\phi(z)\ge cz$ at all dyadic $z\le1-b$. A lower bound on the next shadow may also be used for $b$, as proved in [the audit, section 4](../audit/density-zh.md). For integers $1\le\ell\le q<2\ell$ let

$$
 u=(v-1/\ell)_+,\quad
 \tau_j=\mathbf1_{j\le q}\min(1,2-j/\ell),\quad
 w=v\tau_{J}\quad\text{on }K
$$

with $w=0$ elsewhere. Then the part of $\partial u$ on edges with **upper endpoint in $H_q$** satisfies

$$
 \partial_{\rm in}u\ge 2c\,\mathbb E_\mu[w|O|]. \tag{5}
$$

Here is how the cutoff fits the transfer proof. Equation (A3) of [the audit](../audit/density-zh.md) groups edges in each direction by the closure $Z$ of the upper endpoint. For each $Z$ it proves the full inequality for that group, possibly summing several sources. Keep just the groups with $J_Z\le q$. The right side is now twice the sum over directed edges of the upper $w$ times the number of omitted coordinates lost from the closure upon stepping down, normalized by $2^d$. For a given omitted coordinate $i$, work in its zero face. The event forcing $i$ on $K$ agrees there with the complement of the zero face at $s$ of $K_i^A$. To see this, intersect any witness omitting $i$ with a section row above the generator. The closure is unchanged on restriction to the ideal. This increasing event has measure at most $1-b$. Since $w$ is still nonincreasing, the positive variation of $w$ times its indicator counts precisely these entrances. The cut bound (A2) gives at least $c$ times its mean. Summing proves (5), with the same factor $1/2$ on both sides when converting from a face to the full cube.

## 3. Disjoint edges and the improved score

Put $b_j=\min\{1/q,(1/j-1/\ell)_+\}$. The variation of $u$ on the unused edges is at least

$$
 \partial_{\rm out}u\ \ge\
 2^{-d}\sum_{y\in H_q} b_{J(y)}e_{H_q}(y).
$$

In fact the upper endpoint of each such exit has $u=0$, and the lower endpoint has $u\ge b_{J(y)}$. No edge here was used in (5). The other part of $v$ is $\min(v,1/\ell)=\sum_{r\ge\ell}p_r\mathbf1_{H_r}$. Its entire variation adds to that of $u$ edge by edge, because both functions are decreasing. By (1) this second variation is at least

$$
 \sum_{r\ge\ell}p_r\big(\phi(z_r)-G_m(z_r)+D_m(H_r)\big).
$$

For each $y\in H_q$, $j=J(y)$, the sets $H_r$ for $r\ge q$ contain $y$ and have $e_{H_r}(y)\le e_{H_q}(y)$. Therefore

$$
 \begin{aligned}
 b_j e_{H_q}(y)+\sum_{r\ge q}p_r(m-e_{H_r}(y))_+
 &\ge b_j e_{H_q}(y)+\frac1q(m-e_{H_q}(y))_+\\
 &\ge m b_j .
 \end{aligned} \tag{6}
$$

All shortfalls unused in this estimate are nonnegative. Outside $H_q$ the coefficient $b_j$ is zero. Thus the extra deduction from (4) is at least $m\sum_j b_j x_j$. Using (5) on actual omissions before bounding internal edges and expanding $\sum_{r\ge\ell}p_r z_r=\sum_j x_j/\max(j,\ell)$ proves the following.

**Lemma 2.** For all cuts $(\ell,q)$ as above and all integers $m\ge0$,

$$
 \begin{aligned}
 A_{\ell q j}&=\frac{a+(1-c\tau_j)r_j}{j}-\frac2{\max(j,\ell)}-m b_j ,\\
 S(a)&\le\sum_{j\ge1}x_j A_{\ell q j}
       -\sum_{r\ge\ell}p_r\big(\phi(z_r)-2z_r-G_m(z_r)\big).
 \end{aligned} \tag{7}
$$

The terms inside the last parentheses can have either sign. We only drop terms when their sign has been checked. [Reserve.lean](../formal/Frankl/Reserve.lean) proves the accounting with a separate order for each layer if desired. After grouping the final constant tail, assign $q b_{J(y)}p_r$ at $y\in H_q$ for $r\ge q$ and zero on other layers. Each assignment is at most $p_r$ and the sum at $y$ is at most $u(y)$, as required by the Lean statement. All series converge, with $H_r=K$ beyond the last class. At $m=0,\ell=q=1$, using $\phi(z)\ge2z$ for $z\le1/3$ and $r_j\le j-1$ gives $S(a)\le(a-2)\kappa_s$ whenever $a\ge3$. Integrating the uniform estimates over the weight levels gives the same inequalities for weighted scores.

## 4. The finite bounds

The following bounds hold for the full range $0\le\kappa_s\le1/3$ without conditions on later shadows. Terminating decimals are exact.

| Table | $a$ | Score cap | Shadow intervals | Leaves |
|---|---:|---:|---:|---:|
| [P](sections/P.json) | $4/3$ | 0.0275 | 13 | 478 |
| [Q](sections/Q.json) | $1/3$ | 0.0092 | 8 | 47 |
| [U](sections/U.json) | $1$ | 0.0185 | 8 | 203 |
| [B](sections/B.json) | $2$ | 0.0755 | 9 | 147 |

Here are the reduction and reproducibility details. For a certified interval $[b,h]$ of the **section's** shadow, all its ideals have $z_r\le h$ and the event in (5) still permits the same $b$. Write $x=\min(z,1-z)$ and use

$$
 \psi_0(z)=\min(2x,1-x),\qquad \psi_{t+1}(z)=x+\psi_t(2x)/2.
$$

These minorize $\phi$ by the elementary recurrences and bounds in [the audit, section 1](../audit/density-zh.md). At depth $t$ the knots lie among $(i+u)/2^t$, $0\le i<2^t$ and $u\in\{0,1/3,1/2,2/3,1\}$. Use the smaller of $1$ and the minimum of $\psi_t(z)/z$ on $(0,1-b]$ for $c$. The knots and right endpoint suffice. The checkers require

$$
 R(z)=\psi_t(z)-2z-G_m(z)\ge0\qquad (0\le z\le h)
$$

at every interval used. For $m=1$ the extra loss vanishes there. For $m=2$ the loss is $2(z-1/4)_+$ and the mesh includes $1/4$ whenever necessary.

A leaf gives positive integer weights on pairs $(\ell,q)$ to be normalized by their sum. Average (7), put $A_j=\mathbb E A_{\ell q j}$ and $C_j=p_j\Pr(\ell\le j)$, and truncate the corrections at $H<512$. Bound all rewards beyond $H$ by one $M\ge0$. Such a cap is finite to check. The cuts have $\ell\le512$, so at $j>512$ the expression $(a+\log_2 j-2)/j$ dominates every reward and decreases, using $r_j\le\log_2 j$. Setting $A_{H+1}=M$, it suffices to maximize

$$
 Mh+\sum_{j=1}^H\big((A_j-A_{j+1})z_j-C_jR(z_j)\big),
 \qquad 0\le z_1\le\cdots\le z_H\le h . \tag{8}
$$

Internal nodes split at one knot, with equality included on both sides. On a product of consecutive knot intervals the objective is affine. At a vertex of this ordered polytope, every coordinate is a knot, since an equal block at a non-knot could move slightly in both directions. Include $0,h$ among the knots. This reduces (8) to a recurrence taking the best prefix value up to each available knot, or the best suffix value above it.

Run from the repository root with Python 3.10 or later.

```sh
python3 -IBS boundary/verify.py
python3 -IBS boundary/check_fraction.py
```

The [first checker](check_bounds.py) uses the [common grid routines](../density/check_sections.py) and rounds the original rewards up and charges down to units of $10^{-12}$ **before** telescoping. This is safe because $x_j,R(z_j)\ge0$. The [second](check_fraction.py) shares only the four JSON inputs. It uses an unrounded backwards recurrence, counts binary digits by periods, constructs $\psi_t$ via distances to integers and checks rewards out to 1024. Both verify the small case below and the final sums. See the [rounded](verify.txt) and [unrounded](unrounded.txt) transcripts.

## 5. Summing sections and the small cases

Let $\lambda=7/6$ and $T=\lambda\alpha+(5/6)t_2+\sum_{i=3}^n t_i$. Suppose the order is complete and $n\ge7$. Each row except possibly $I$ occurs in the section indexed by its first missing point. The last two sections are empty because their shadow densities are below $1/3$.

In section 1, replacing the missing sixth of the second sign by one sixth of the mass gives an upper bound $S(4/3)/2$. In section 2 the parameter is $\lambda-5/6=1/3$. In section $s\ge3$ it is $\lambda+5/6+(s-3)-1=s-2$. The section normalization contributes a factor $2^{-s}$. The top row contributes at most $n2^{-n}$. For $s\ge5$ use $(s-4)\kappa_s$. The full infinite sum of caps is

$$
 \frac{0.0275}2+\frac{0.0092}4+\frac{0.0185}8+\frac{0.0755}{16}
 +\sum_{s\ge5}\frac{s-4}{3\cdot 2^s}
 =\frac{31079}{480000}=\lambda\rho.
$$

For $5\le s\le n-2$, use $\kappa_s\le 2^{s-n}\lfloor2^{n-s}/3\rfloor$. The missing infinite tail starting at $n-1$ costs $(4n-16)/3$ in units of $2^{-n}$. Thus

$$
 2^nT\le \lambda\rho 2^n+\frac{16-n-R_n}{3},\qquad
 R_n=\sum_{s=5}^{n-2}(s-4)(2^{n-s}\bmod 3). \tag{9}
$$

For $n\ge9$ the correction is strictly negative, by direct calculation for $9\le n\le16$ and $R_n\ge0$ thereafter.

**Seven points.** We work in unnormalized counts. In the first section each nonempty ideal contains the empty set, a class of size one. For every nondecreasing list $1=j_1\le\cdots\le j_t$ with $k=\sum j_i\le21$, put $Z_i=\sum_{l\le i}j_l$, $Z_0=0$, $P(u)=6u-2f(u)$, and take $c=\min(1,\min_{1\le u\le64-k}P(u)/u)$. This uses $b=k/64\le\kappa_1$ on the six-dimensional cube, with the same profile on the five-dimensional faces. Put $P_m(u)=P(u)-2(m-1)(u-16)_+$ for $m=1,2$ and $u\le21$. Removing the mass term from (7) and telescoping the **whole** adjusted profile gives the following upper bound on the unnormalized sum of signs,

$$
 \sum_{i=1}^t\left((1-c\tau_{j_i})r_{j_i}-m j_i b_{j_i}
 -\frac{P_m(Z_i)-P_m(Z_{i-1})}{\max(j_i,\ell)}\right).
$$

Here $z_r$ changes only at actual class sizes. Equal sizes have the same denominator, so they may be processed one at a time. This formula discards no negative correction. Round down to an even integer since every $2|x|-6$ is even. Add $4t/3$. For every one of the 2,714 lists, some choice $\ell\in\{1,\ldots,7\}$, $q\in\{\ell,2\ell-1\}$ and $m\in\{1,2\}$ gives at most zero.

The next three sections have shadows of size at most $10,5,2$. Their coefficients per row are $2|x|-14/3,2|x|-3,2|x|-1$. Each downset of size at most ten has at most one triple and no larger set. A downset of size at most five has at most one pair and no larger set. At size two there is at most one singleton. The empty row in each nonempty ideal offsets any positive term. Section 5 contributes at most one. Hence $2^7T\le7+1<2^7\lambda\rho$.

**Eight points.** Use P and Q in the first two sections. Sections 3 and 4 have shadow sizes at most $10,5$ and coefficients $2|x|-4,2|x|-2$, giving at most zero by the same argument. Sections 5 and 6 each contribute at most two. Thus $2^8T\le8+128(0.0275)+64(0.0092)+4<2^8\lambda\rho$.

Since $T\ge\lambda\alpha$, these estimates exclude a complete order at $\alpha\ge\rho$ for every $n\ge7$.

## 6. Stopping and rigidity

We give the argument to specify exactly where the density hypothesis enters. Induct on dimension on the complemented side, starting with the trivial zero-dimensional family. At any stop with a nonempty remaining set $S$ after prefix $A$, the transfer at zero truncation gives

$$
 0\le\sum_{i\in S}t_i\le -2\sum_{i\in S,\,j\in A}B_{ij}(0).
$$

Here $B_{ij}(0)$ counts entrances forcing $j$ along direction $i$, weighted by the upper generator mass $W(x(y))/J(y)$. This follows from (A3)–(A4) of [the audit, sections 3–4](../audit/density-zh.md), since the stopping rule permits $c=1$ on each fixed-prefix face for the remaining columns. All remaining signs and all cross terms vanish.

If $I$ is missing, adding it with sufficiently small positive weight makes every sign positive, so the order must be complete. This is impossible for $n\ge7$ by section 5. In dimensions at most six, a row missing only one or two points precludes strict positivity by intersection with it, pairing 1 with 0 or 11 with 00. Without such rows every nonempty proper row has size at most $n-3\le n/2$, and the empty row offsets the top row in the sum of signs. Thus $I$ is present.

Identify any two identical columns. The density doubles, inclusion is reflected and signs stay nonnegative, so induction lifts by placing the columns in the same block. Assume henceforth distinct columns. A row missing exactly $i$ forces the two $i$-faces and their weights to coincide by the pairing just given and $t_i\ge0$. Project away $i$ and use induction.

For a row missing exactly $i,j$, the sum $t_i+t_j$ forces faces 11 and 00 to coincide with equal weights. The two single-one faces are ideals of 00 by intersection with 11. Average the four weights over each trace, using zero for missing rows, and normalize at the empty trace. The four summands are decreasing on 00. The normalization cannot reduce density, and remaining signs are nonnegative. All traces occur in 00 and remaining columns are distinct. Induction forces a full cube with constant average, hence constant summands. A single-one face is then full, giving a row missing one point, or both vanish and the two columns coincide. This finishes $n\le6$ too, since otherwise equality in the total sign allows only top and bottom and possibly disjoint triples at $n=6$, forcing duplicate columns for $n\ge2$.

For $n\ge7$ the order has stopped. All generator masses are positive because $I$ is present. If $A$ is nonempty, vanishing cross terms mean that adding a bit of $S$ cannot force a new bit of $A$ in the closure. Consequently every trace $a$ on $A$ occurs with all of $S$ present. Intersecting with $a\cup S$ shows the fibres of tails are nested in reverse order of traces. Average their weights over $S$, using zero for missing rows, normalize at the empty trace, and apply induction as before. The full trace cube gives a row missing one point.

If $A$ is empty, equality holds throughout the entrance estimates for every column $j$. The increasing complement of $K_j^\varnothing$ in its face is nonempty because no row misses just $j$. The generator mass is positive there, so the equality clause of (A2) gives boundary equal to measure for this complement. Since $\phi(z)\ge z$ up to $2/3$ and $\phi(z)>z$ for $0<z<1/2$, the downset $K_j^\varnothing$ has minimum boundary and measure at most $1/2$. By (1) with $m=1$ it has no interior vertex. It must miss a coordinate $i$, since otherwise the empty set and all its neighbours belong to it. Every row containing $i$ then contains $j$. Both weighted frequencies are exactly half, forcing equal columns. This completes the induction. The only density-dependent input was the complete-order exclusion in section 5 and its preservation under the projections.

In the unweighted case, adjoining a missing empty set would make all complemented signs strictly positive if originally there were no strict majority. The weighted conclusion only permits zero signs. This proves the stated exception as well.

## 7. A consequence for strict counterexamples

If every frequency is strictly below half, put $N=|\mathcal F\cup\{\varnothing\}|$ and $\epsilon=1$ for odd $N$, $2$ for even $N$. All complemented signs satisfy $2^nt_i\ge\epsilon$. The order is complete. For $n\ge9$ (9) gives

$$
 N\le\rho 2^n+\frac1\lambda\left(\frac{16-n-R_n}3-\epsilon(n-\lambda)\right).
$$

For $n=16$, $R_{16}=80$ and the bounds after parity rounding are **3,601** for odd size and **3,588** for even size. They concern sets counted with the empty set. These estimates leave the general conjecture open.


## 8. Finite counterexample search

A [separate program](explore.cpp) builds actual generators, exit counts and edge drops, without reading any certificate. It filters all nonempty intersection-closed families through dimension five for shadow density at most $1/3$. It uses the actual forcing sets on the zero faces to compute $c$. For each retained family of shadow size $k$ it checks the transfer, exit compensation and score through all $1\le\ell\le k+1$, $\ell\le q<2\ell$, $0\le m\le d+1$. It also tests (1) on every downset in dimensions one through six up to $m=d+1$. The [transcript](explore.txt) includes 9,062 small-shadow families and 3,571,267 cut and order tests in dimension five, and all 7,828,354 downsets in dimension six. These finite tests supplement the proof.

```sh
g++ -std=c++20 -O3 -fsanitize=undefined -fno-sanitize-recover=undefined \
  boundary/explore.cpp -o /tmp/frankl-exits
/tmp/frankl-exits
```
