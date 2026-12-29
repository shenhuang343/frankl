# Sharp average degrees for a class of linear set systems

[Preprint · Hexagon 2612.10848v1](https://hexagonmath.org/2612.10848v1)

**AI research draft without independent human peer review.** [中文](central-zh.md) · [Sufficiency in Lean](../formal/Frankl/CentralArithmetic.lean) · [The 13,575 sets](seven_uniform.txt) · [Verification](verification.md#exact-averages)

[Tighter intervals for four, five, six and eight](quad.md) include three explicit systems with integer point weights.

[The direct construction](lift.md) gives another proof of sharpness with a [Lean theorem on the least upper bound](../formal/Frankl/ExactAverage.lean).

## 1. The threshold and the smallest examples

A system $P$ is a nonempty collection of distinct $k$-sets called edges. It is **linear** if any two edges have at most one point in common. Its support is $V=\bigcup P$. It is **Frankl-complete** (FC) if every finite union-closed family containing $P$, possibly on more points, has a point of $V$ occurring in at least half its members. A minimal FC system loses this property on deleting any nonempty collection of edges, with the remaining system tested on its own support.

Write $n=|V|$, $m=|P|$ and let $\tau_k$ be the supremum of $km/n$ over non-FC linear systems. A witness to failure of FC may have an abundant point outside $V$, so such systems give no counterexample to Frankl's conjecture.

**Theorem 1.** Let $k\ge7$, $r=k-1$ and $D=2^r-1$. Suppose
$$
 \binom{k}{2}\mid D.
$$
Then
$$
 \boxed{\displaystyle
 \tau_k=\frac{D}{k-1}-\frac{k-1}{k+1}\frac{kD}{4D^2-k}.} \tag{1}
$$
Every linear system of average degree at least $\tau_k$ is FC. Write $\tau_k/k=m_0/n_0$ in lowest terms. For **every** positive integer $t$ there is a connected linear minimal FC system with $tn_0$ points and $tm_0$ edges. Removing any one edge leaves the support unchanged and gives a non-FC system of average degree $\tau_k-k/(tn_0)$.

For $k=7$ this says $9068m\ge13575n$ suffices. The first two values are
$$
 \tau_7=\frac{95025}{9068},\qquad
 \tau_{19}=\frac{1053461539790709}{72335739415}.
$$
The [admissible uniformities up to 3000](central.txt) are $7,19,43,127,163,379,487,883,1459,2647$. The divisibility hypothesis is essential to the argument below. For other uniformities see the [general estimates](second.md). [Long, Theorem 2](https://hexagonmath.org/pdf/2612.01186v1#page=2) proves sufficiency of $D/r$ and treats fractional pair packings as well.

The two sources of rounding are the number of higher-degree points on an edge and the number of edges of each kind at a point. The proof uses four point weights. Both integer inequalities giving the upper bound can be made equalities, and the resulting counts admit a positive eigenvector.

## 2. Four weights

For this section let $k\ge4$ and take any nonnegative integers $a,h$. Write $j_i$ for the degree of point $i$. Define
$$
 s_i=\mathbf 1_{j_i>a},\quad u_E=\sum_{i\in E}s_i-h,\quad t(i)=\sum_{E\ni i}u_E .
$$
Choose reals $0<x\le y$ with $3(y+1)\le4x$, and integers $t_0,t_1,L_0,L_1$. Use the affine interpolants $x_s=x+(y-x)s$, $L(u)=L_0+(L_1-L_0)u$. At point $i$ put
$$
 z_i=\mathbf 1_{t(i)>t_{s_i}},\qquad Y_i=x_{s_i}+z_i .
$$
For edge and point accounts set
$$
\begin{aligned}
 T(u)&=kx+(h+u)(y-x), &G(u)&=2(T(u)+L(u))+1,\\
 A(u)&=T(u)^2-L(u)(L(u)+1), &g&=G(1)-G(0),\\
 U_s&=(a+s)G(0)-(D+a+s)(2x_s+1)+g(t_s+1),\\
 C_s&=-(D+a+s)x_s^2-U_s t_s,\\
 W&=A(1)-A(0)+(k-h-1)U_0+(h+1)U_1,\\
 p&=C_1-C_0+(a+1)W,\\
 R&=A(0)-hW+kp, & B&=ap-C_0 .
\end{aligned} \tag{2}
$$

**Lemma 2.** Assume
$$
\begin{gathered}
 0\le U_s\le g,\quad G(0)\ge2y+1,\quad
 p+x^2\ge G(0)-2x-1,\quad p+y^2\le W,\\
 H=(y-x)^2-(L_1-L_0)^2+U_1-U_0\ge0 .
\end{gathered} \tag{3}
$$
Then
$$
 \mathcal Q(Y):=\sum_{E\in P}
 \left[\left(\sum_{i\in E}Y_i\right)^2-\sum_{i\in E}Y_i^2\right]
 -D\sum_iY_i^2\ \ge\ Rm-Bn . \tag{4}
$$
In a linear system $Rm\ge Bn$ therefore implies FC by the [quadratic criterion](threshold.md#2-a-quadratic-test). It applies to every nonzero nonnegative vector of ratio at most $4/3$ on each edge.

**Proof.** Give incidence $(i,E)$ the value
$$
 G(u_E) z_i+W s_i-U_{s_i}u_E-Y_i^2.
$$
At a point write $s=s_i$, $z=z_i$, $t=t(i)$. After subtracting $DY_i^2$ and $j_i p-B$, the sum of these values has the following remainder. At degree $j_i=a+s$ it is
$$
 \begin{cases}
 U_s(t_s-t), & z=0,\\
 (g-U_s)(t-t_s-1), & z=1 .
 \end{cases}
$$
Both signs use integrality of $t$. For $s=0$ add $(a-j_i)[p+x^2-(G(0)-2x-1)z]$. For $s=1$ add $(j_i-a-1)[W-p-y^2+(G(0)-2y-1)z]$. These terms are nonnegative by (3).

On an edge write $u=u_E$ and $Z=\sum_{i\in E}z_i$. Subtract its incidence sum from
$$
 \left(\sum_{i\in E}Y_i\right)^2-\sum_{i\in E}Y_i^2-A(0)+hW .
$$
Using $\sum Y_i=T(u)+Z$ gives precisely
$$
 (Z-L(u))(Z-L(u)-1)+H u(u-1).
$$
Both $Z-L(u)$ and $u$ are integers, even when $u$ is negative. Summation and $\sum j_i=km$ prove (4). [Local calculations](../formal/Frankl/FourLevels.lean) · [Summation](../formal/Frankl/FourSums.lean)

## 3. The arithmetic of equality

Under the hypothesis of Theorem 1 one can write
$$
 k=2h+1,\qquad D=kh(2u+1),\qquad h\ge3\text{ odd},\quad u\ge1. \tag{5}
$$
Indeed $r$ cannot divide $2^r-1$ by the [least prime divisor argument](critical.md#3-two-degree-classes-at-every-rank). Thus $k$ must be odd. The other parity conditions follow from oddness of $D$, and $2^{k-1}-1>\binom{k}{2}$ from $k=7$ onwards by induction.

Now set
$$
\begin{aligned}
 A&=h(2u+1),& F&=(k+1)A,& a&=ku+h,& D&=2ha+h,\\
 \ell&=(A-1)/2,& J&=4kA^2-1,& X&=(F+1)(a+\ell/h).
\end{aligned}
$$
Use $x=X$, $y=X+F$, $L_0=L_1=h$, $t_0=\ell$, $t_1=\ell+u+1$ in Lemma 2. Here $A$ without an argument denotes $D/k$. Since $F\ge72$ and $X\ge10(F+1)$, the ratio condition and $G(0)\ge2y+1$ hold. Substitution into (2) gives
$$
\begin{aligned}
 g&=2F,\quad U_s=F+1-2s,\quad H=F^2-2,\\
 p+x^2-G(0)+2x+1&=(F-1)^2(F+1),\qquad W-p-y^2=F^2(F-1),\\
 2h R&=(h+1)^2(F^2-1)J,\\
 4h B&=(h+1)(F^2-1)\big[(h+1)(2u+1)J-2hA\big].
\end{aligned} \tag{6}
$$
Thus (3) holds and $R>0$. Since $4D^2-k=kJ$, $kB/R$ is the right side of (1), denoted by $\theta$ until sharpness is proved. This proves sufficiency, including the endpoint. [Identities](../formal/Frankl/CentralLevels.lean) · [Validity](../formal/Frankl/CentralValidity.lean) · [Divisibility and application](../formal/Frankl/CentralArithmetic.lean)

## 4. Local structure at equality

Give points types $(s,z)$ and edges types $(j,o)$ in $\{0,1\}^2$. Require the following counts.

| Object | Total incidences | Opposite first bit 1 | Opposite second bit 1 |
|:--|--:|--:|--:|
| point $(s,z)$ | $a+s$ | $\ell+(u+1)s+z$ | $\ell+s+(u+s)z$ |
| edge $(j,o)$ | $k$ | $h+j$ | $h+o$ |

The first two point columns and both edge bits are exactly the equality conditions from Lemma 2. The last point column ensures that the weights $Y=X+Fs+z$ solve
$$
 \sum_{E\ni i}\sum_{v\in E\setminus\{i\}}Y_v=D Y_i . \tag{7}
$$
Indeed the weight on a whole edge is $T_*+Fj+o$, where $T_*=kX+hF+h$. Expand
$$
 (a+s)T_*+F(\ell+(u+1)s+z)+\ell+s+(u+s)z
 =(D+a+s)(X+Fs+z).
$$
As a consequence every connected component has $\mathcal Q(Y)=0$. All point and edge remainders in Lemma 2 vanish there, so $Rm=Bn$ on **each component**. This argument determines the mean without any assumption on the relative frequencies of the types.

Every linear realization is FC. Every connected one is minimal FC, by [the equality argument](critical.md#1-classification-at-equality). To recall the key step, FC of a subcollection implies existence of nonnegative nonzero weights $q$ satisfying the inequality with $\ge$ in (7) on that subcollection. Extend by zero and take a point maximizing $q_i/Y_i$. Equality must hold throughout the comparison with (7). Thus every edge through it survives and all neighbors attain the same ratio. Connectivity forces all edges to survive. [Formal minimality criterion](../formal/Frankl/CriticalSystem.lean)

## 5. Counts at the smallest possible scale

Order both lists of types as $00,01,10,11$. Put $B_\pm=2D\pm(h+1)$. The raw point and edge populations $N_i,M_c$ are
$$
\begin{aligned}
 N_{00}&=(F+h-1)B_+,& N_{01}&=(h+1)(2A+1)B_-,\\
 N_{10}&=(F-h+1)B_-,& N_{11}&=(h+1)(2A-1)B_+,\\
 M_{00}&=(h+1)[h(2u+1)(2u+3)-u-1]B_+,\\
 M_{01}&=[h(h+1)(4u^2-1)-h(u+1)+u-1]B_-,\\
 M_{10}&=(h+1)[h(2u-1)(2u+1)+u]B_-,\\
 M_{11}&=[h(h+1)(2u+1)(2u+3)+hu-u-2]B_+ .
\end{aligned}
$$
Their sums are
$$
 N=4(h+1)J,\qquad M=2[(h+1)(2u+1)J-2hA],\qquad M/N=B/R . \tag{8}
$$
For point type $i=(s,z)$ with the three requirements $(d_i,t'_i,w_i)$ from Section 4, put
$$
 b_i=\left(\frac{h+1}{2}-s(1-z)\right)M_{01}.
$$
Use the following row of incidence counts $C_{ic}$ across the edge types
$$
 \left((d_i-t'_i)N_i-b_i,\quad b_i,\quad
 (t'_i-w_i)N_i+b_i,\quad w_iN_i-b_i\right). \tag{9}
$$
Adding gives the point requirements multiplied by $N_i$. Down column $c=(j,o)$ the same three sums (total, last two, second and fourth) are $M_c(k,h+j,h+o)$ by substitution.

For a short way to verify the signs, substitute $h=3+H$, $u=1+V$ and expand in $H,V$. Each node polynomial has all 15 coefficients in bidegree $(4,2)$ positive with minimum across the list 32. The four edge polynomials have all 20 in $(4,3)$ positive with minimum 32. The 16 incidence polynomials have all 24 in $(5,3)$ positive with minimum 16. The entries are integers since $h$ is odd. [Algebra in Lean](../formal/Frankl/CentralTable.lean) · [Integrality and positivity](../formal/Frankl/CentralEntries.lean) · [Reproduce expansions](central_coefficients.py)

**Common divisor.** Put $v=(h+1)/2$ and $c_*=\gcd(v,2u+1)$. Then
$$
 g_*=\gcd(N,M)=
 \begin{cases}
 4c_*, &v\text{ even},\\
 8c_*, &v\text{ odd}.
 \end{cases} \tag{10}
$$
In fact $g_*/4=\gcd(2vJ,v(2u+1)J-hA)$. The second argument is coprime to $J$ since $J=4kA^2-1$ and $h\mid A$. Its gcd with $v$ is $c_*$ because $\gcd(v,h)=1$. Its parity gives (10). Both $B_\pm=2(kA\pm v)$ are divisible by $2c_*$ and by $4c_*$ if $v$ is odd, since $c_*$ is odd. Every multiplier of $B_\pm$ in the populations is even. Consequently $g_*$ divides all $N_i,M_c,C_{ic}$. Divide them all by $g_*$, obtaining counts $n_i,m_c,C'_{ic}$ with totals $n_0,m_0$ in lowest terms. Any system at the proposed mean has a positive multiple of $n_0$ points.

**From counts to slots.** To split a $2\times2$ table among $L$ objects having identical required margins $(d,t,w)$, divide its $01$ entry by $L$. Assign its floor and ceiling in numbers giving the exact original sum. The assigned integer $b$ lies in
$$
 \max(0,w-t)\le b\le\min(w,d-t)
$$
because both endpoints are integers and the average is in this interval. Give the object the four counts $(d-t-b,b,t-w+b,w-b)$. These are nonnegative, have the prescribed margins, and in **every** cell round the average up or down. Apply this to each row and each column of $C'$. Match the point and edge slots in each cell arbitrarily. At this stage repetitions are allowed.

## 6. Removing repetitions

We give a switching argument at this very scale. Set $d=a+1$. Each point occurs at most $d$ times and each edge has $k$ positions. The closed neighborhood of a point comprises itself and all points sharing an edge with it. Its size is at most $1+rd$, even before repetitions are removed.

Choose an occurrence of point $x$ in edge $E$ from a cell $(i,c)$. Exchange it with another occurrence $y$ in $E'$ from the same cell. All per-object counts by type are preserved. Forbid choices where

* $y$ belongs to the closed neighborhood of any of the other positions of $E$, or
* any other position of $E'$ is in the closed neighborhood of $x$.

These exclusions also rule out $E'=E$ and $x=y$. At most $rd(1+rd)$ choices are excluded by the first rule. For the second there are at most $(1+rd)d$ occurrences of a neighbor and at most $r$ other positions per occurrence. It thus suffices to have
$$
 C'_{ic}>2rd(1+rd) . \tag{11}
$$
First choose $x$ repeated in $E$. A permitted exchange strictly increases the sum of the numbers of distinct points in the edges. After no repetition remains, choose $x$ in a pair that occurs in two or more edges. A permitted exchange decreases the total excess of pair multiplicities above one. Indeed, no new pair existed before the exchange. Nor can the two lists of new pairs overlap, since $x$ was unique in $E$ and $y$ in $E'$. The two procedures terminate and the resulting edges are distinct linear $k$-sets.

For $k\ge19$ in (5) we have $h\ge9$ and $u\ge766$, by monotonicity of $(2^{k-1}-1)/\binom{k}{2}$ and its value 1533 at 19. Since $g_*\le4(h+1)$, check (11) by substituting $h=9+H$, $u=766+V$ in
$$
 C_{ic}-4(h+1)\,2rd(1+rd) .
$$
All 24 coefficients in bidegree $(5,3)$ are positive in each of the 16 expansions, with overall minimum 16. [Expansion code](central_coefficients.py) · [Output](central_coefficients.txt)

**Seven points per edge.** The only smaller admissible $k$ is 7. Here $n_i=(2405,2318,2135,2210)$, $m_c=(5590,915,1220,5850)$ and
$$
 C'=\begin{pmatrix}
 12600&1830&1830&7790\\
 9760&1830&1830&9760\\
 9760&915&3050&9760\\
 7010&1830&1830&13640
 \end{pmatrix}.
$$
Every edge has at most three points of any one type, counting positions, since $\lceil C'_{ic}/m_c\rceil\le3$. Each point has at most $L_c$ positions of type $c$, where $L_c=2$ in the middle columns and 7 in the outer columns, by $\lceil C'_{ic}/n_i\rceil$. For the first exclusion count only neighbors of type $i$, at most $1+3d$ per position. For the second, each neighbor occurs at most $L_c$ times on edges of type $c$, with at most three possible partners per occurrence. The number excluded is at most
$$
 L_c\big[r(1+3d)+3(1+rd)\big]=405L_c.
$$
This is at most 810 in the middle columns, whose minimum is 915, and at most 2835 elsewhere, with minimum 7010. The same proof therefore works. The [actual sets](seven_uniform.txt) have weights $3Y$ in $\{2482,2485,2698,2701\}$. A [separate check](check_seven.py) reconstructs these from the sets.

**Connectivity and multiples.** Every component has mean $\theta$ by Section 4 and hence at least $n_0$ points. Thus our realization on $n_0$ points is connected. Its bipartite incidence graph has minimum degree at least two. Pick one incidence on a cycle, so deleting it preserves connectivity. Take $t$ copies and reconnect this incidence from each edge copy to the point in the next copy cyclically. All copies of the graph with the one link removed remain connected internally, and the new links join them together. Two lifted edges projecting to distinct original edges can meet in at most one point. Distinct copies of one edge are disjoint because each slot acts by a permutation of the copies. This proves linearity and preserves the table of Section 4.

Minimality now follows from (7). Every point has degree at least ten, so deleting one edge leaves all points present. The resulting non-FC averages tend to $\theta$. This proves Theorem 1.


## 7. Rigidity and stability

The table is also forced by a spectral condition at equality. There is a quantitative version on the non-FC side. Use the definitions of Section 2 at the parameters of Section 3. Put
$$
 \rho_i=\sum_{E\ni i}\sum_{v\in E\setminus\{i\}}Y_v-DY_i,\qquad
 \eta=\frac{1}{h(D+a+1)},\qquad \Delta=Bn-Rm .
$$
Let $S$ be the sum of the nonnegative point and edge remainders in Lemma 2. Thus $\mathcal Q(Y)=S-\Delta$.

**Theorem 3.** For every non-FC linear system,
$$
 \frac12 S+\eta\sum_i|\rho_i|<\Delta . \tag{12}
$$
For fixed admissible $k$, all but $O_k(\Delta)$ points and edges obey the table of Section 4 with the types defined below. The total degree of the exceptional points is $O_k(\Delta)$. The point counts are $n N_i/N+O_k(\Delta)$ and the edge counts $n M_c/N+O_k(\Delta)$.

If the matrix counting edges through distinct point pairs, with diagonal zero, has largest eigenvalue at most $D$, then the mean is at most $\theta$. Equality holds in this class exactly for systems admitting the table of Section 4. All their point and edge type counts are forced in the proportions of (8).

**Proof.** The quantities $hY_i$ are integral. Hence each nonzero $|\rho_i|$ is at least $1/h$. Take $v_i=\eta\,\operatorname{sgn}(\rho_i)$, zero at a zero residual. The vector $Y+v$ is positive and still has ratio at most $4/3$ since $X\ge10(F+1)$ and $\eta\le1$. Dropping the edge squares in $\mathcal Q(v)$ gives
$$
 \mathcal Q(v)\ge-\eta^2\sum_{\rho_i\ne0}(D+j_i)
 \ge-\eta\sum_i|\rho_i|-\eta^2\sum_i|j_i-a-s_i|.
$$
The degree remainder from (6) is at least $(F-1)^2(F+1)|j_i-a-s_i|$, so the last loss is at most $S/2$. Expanding $\mathcal Q(Y+v)$ and using the strict negativity required by the quadratic criterion proves (12).

Use point bits $s_i,z_i$. For an edge use $u_E,Z_E-h$ as its two bits when both are bits, and $00$ otherwise. Each such replacement costs at least 2 in $S$. Degrees outside the prescribed pair cost at least one per unit of deviation, which also bounds their total degree by $O_k(\Delta)$. At other points a wrong first-bit total costs at least $F-1$ in the point remainder unless there is an incident replacement. There are at most $k$ affected points per replaced edge. At a point with correct degree and first-bit total and with no incident replacement, $\rho_i$ is exactly the difference between the actual and required second-bit totals by (7). This proves the local statements.

For the global proportions let $s,z,b$ now count points with first, second and both bits equal to one. Use $j,o,c$ for the corresponding edge counts. Up to additive errors $O_k(\Delta)$, the following relations determine all six counts in order.
$$
\begin{aligned}
 s&=km-an,& j&=(a+1)s-hm,\\
 z&=kj-\ell n-(u+1)s,& b&=(h+1)j-(\ell+u+1)s,\\
 o&=az+b-hm,& c&=(\ell+1)s+(u+1)b-ho .
\end{aligned}
$$
For instance the fourth counts incidences with both first bits one, and the last counts incidences with point first bit and edge second bit one. Exceptional incidences contribute at most the stated errors. Replacing $m$ by $nM/N$ costs $O_k(\Delta)$, and the populations from Section 5 scaled by $n/N$ solve the resulting exact equations. This proves the estimates.

Under the eigenvalue assumption $\mathcal Q$ is nonpositive on all vectors. Apply (4) and repeat the perturbation with weak inequality. At mean $\theta$ all remainders and residuals vanish, forcing the entire table. Conversely, the table gives (7), and for any vector $v$
$$
 \mathcal Q(v)=-\sum_E\sum_{\{i,j\}\subset E}
 Y_iY_j(v_i/Y_i-v_j/Y_j)^2\le0 .
$$
Section 4 gives the mean and the exact equations give the proportions. This last spectral statement does not classify all minimal FC systems.
