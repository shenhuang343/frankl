# An asymptotic formula for the average degree threshold in linear systems

**AI research draft without independent human peer review.** [中文](integer-zh.md) · [Earlier bounds and notation](threshold.md) · [Lean upper bound](../formal/Frankl/OptimalPlan.lean) · [Verification](verification.md#integer-correction)

**[A second correction](second.md)** retains the edge square and reduces the remaining interval to $O(k^2/32^k)$.

Let $\tau_k$ denote the supremum of the average degree of a nonempty non-FC linear $k$-uniform system on its support. Here linear means two distinct edges meet in at most one point. Non-FC means there is a union-closed extension in which every point of the original support occurs in strictly fewer than half the rows.

## 1. The correction from integrality

The theorems use $k\ge5$. Section 8 also gives an example for $k=4$. Use
$$
 r=k-1,\quad D=2^r-1=ra+h,\quad 0<h<r,\quad b=r-h,\quad d=a+1.
$$
Let $z$ be the positive root of $kz^2+Dz=a(a+1)$. Write
$$
 x=a+z,\quad p_*=\frac{hx}{rx+b},\quad U_k=a+p_*,\qquad
 K=rx^2-\frac{h(h+1)}k+D+2bz .
$$
The [quadratic criterion](threshold.md#2-a-quadratic-test) gives $\tau_k\le U_k$, with examples within $O(k^2/4^k)$ of that bound. We estimate the distance of the actual threshold from that sufficient average.

Put $j_0=a$, $j_1=d$, and set
$$
 \ell_0=hz,\quad \ell_1=d-bz,\quad f_s=\ell_s-\lfloor\ell_s\rfloor,\quad
 v_s=f_s(1-f_s),\qquad V=(1-p_*)v_0+p_* v_1 .
$$
For a random integer of mean $\ell_s$, the smallest possible variance is $v_s$. Only the two adjacent integers are needed to attain it.

**Theorem 1 (asymptotic).** As $k\to\infty$ we have
$$
 U_k-\tau_k=\frac{V}{D K}\big(1+O(1/k)\big). \tag{1}
$$
The error in parentheses is relative, even when $V$ tends to zero. In particular $U_k-\tau_k=O(k/8^k)$. The constructions for the lower bound can be taken $k$-partite, with arbitrarily large incidence girth, using only degrees $a,d$.

Here $V>0$ for every $k\ge5$. Indeed $0<p_*<1$ and $a/k<z<d/k$ by substitution in the quadratic. If $hz,bz$ were integers, so would be $rz,Dz$ and $kz^2$. The reduced denominator of $z$ would divide both $r$ and $k$, so would be one. But the interval $(a/k,d/k)$ contains no integer. The order assertion follows from $V\le1/4$, $a\sim D/k$ and $K\sim D^2/k$.

We also give an explicit strict improvement at every $k\ge5$. Define
$$
 B_s=\frac{1-2f_s}{D+j_s},\quad A_s=\frac{v_s}{D+j_s}-B_s\ell_s,\quad
 W=bB_0+(h+1)B_1,\quad C=A_1-A_0+(d-h/k)W ,
$$
$$
 V_D=(1-p_*)\frac{v_0}{D+a}+p_*\frac{v_1}{D+d}.
$$

**Theorem 2 (all uniformities from five onward).** Every nonempty finite linear system of $k$-sets of average degree at least
$$
 U_k-\frac{V_D}{K+C} \tag{2}
$$
is FC.

**Theorem 3 (error after the correction).** Let $U'_k$ denote (2) and $Z=\min(1,kV)$. Then
$$
 0\le U'_k-\tau_k=O\left(\frac{Z}{k^2 D K}\right)=O\left(\frac{1}{k8^k}\right).
$$
In particular on any subsequence with $V$ bounded below by a positive constant we have
$$
 U_k-\tau_k=\frac{V}{DK}\big(1-1/k+O(1/k^2)\big).
$$

**Corollary 4 (size of the correction).** We have
$$
 \limsup_{k\to\infty}\frac{8^k}{k}(U_k-\tau_k)=2,\qquad
 \liminf_{k\to\infty}\frac{8^k}{k}(U_k-\tau_k)=0 .
$$
Thus the order $k/8^k$ of the uniform error in the earlier sufficient average is sharp. The new bound (2) incorporates its leading term.

For the earlier threshold see [Long, Theorem 2](https://hexagonmath.org/pdf/2612.01186v1#page=2) and the [first refinement](threshold.md#1-the-interval). Two integrality restrictions matter here. Each edge has an integer number of high points. Each point has an integer number of incident edges of each type. Ignoring the latter gives $U_k$. Its effect in (1) is measured by $V$.

## 2. The two degree classes

Let $n$ be the number of points, $m$ the number of edges and $km/n=a+p$. Point $i$ has degree $J_i$. Let $\sigma_i$ be 1 if $J_i\ge d$ and 0 otherwise. The high points are those with $\sigma_i=1$. Define
$$
 \delta_i=J_i-j_{\sigma_i},\quad
 \Delta_s=\sum_{\sigma_i=s}\delta_i,\quad
 L=\sum_i|\delta_i|,\qquad H=|\{i:\sigma_i=1\}|=np-\Delta_0-\Delta_1 .
$$
Let $B$ be the point by edge incidence matrix and $A=BB^\top-\operatorname{diag}(J_i)$ the adjacency matrix counting common edges, with zero diagonal. Set $\mathcal Q(c)=c^\top(A-DI)c$. By the [quadratic criterion](threshold.md#2-a-quadratic-test), non-completeness implies $\mathcal Q(c)<0$ whenever $c>0$ has maximum to minimum ratio at most $4/3$.

On each edge $e$ put $u_e=\sum_{i\in e}\sigma_i-h$. Write
$$
 E=\sum_e u_e(u_e-1),\qquad R=\sum_e u_e=dH+\Delta_1-hm,\qquad
 t_i=\sum_{e\ni i}u_e.
$$
We have $E\ge0$ and
$$
 \sum_{\sigma_i=0}t_i=bR-E,\qquad
 \sum_{\sigma_i=1}t_i=(h+1)R+E. \tag{3}
$$
Indeed an edge contributes $(h+u_e)u_e$ to the second sum, and the two sums together equal $kR$.

For $w_i=x+\sigma_i$, the [degree calculation](threshold.md#4-from-weights-to-average-degree), keeping all its slack, gives
$$
 \mathcal Q(w)=nK(p-p_*)+E+(D+2bz)|\Delta_0|+(D+2hz)|\Delta_1|. \tag{4}
$$
In fact $e$ contributes $(kx+h+u_e)^2$ to $\|B^\top w\|^2$. Subtracting $\sum_i(D+J_i)w_i^2$ and using the equation for $z$ gives (4). The residual at point $i$ in class $s$ is
$$
 ((A-DI)w)_i=t_i-\ell_s+(rx+h-s)\delta_i . \tag{5}
$$
This follows by adding the contributions of the $J_i$ edges there.

In the ideal proportions $p=p_*$ with $L=E=0$, the means of $t_i$ in (3) would be $\ell_0,\ell_1$. More explicitly, putting $q(p)=dp-h(a+p)/k$, we have
$$
 bq(p_*)=(1-p_*)\ell_0,\qquad (h+1)q(p_*)=p_*\ell_1 . \tag{6}
$$
These identities follow by inserting $p_*$ and $kz^2+Dz=a(a+1)$. No integer realization of those proportions is assumed.

## 3. A second choice of weights

We prove Theorem 2. For each $i$ in class $s$ set
$$
 g_i=\begin{cases}
 -f_s & t_i\le\lfloor\ell_s\rfloor,\\
 1-f_s & t_i>\lfloor\ell_s\rfloor .
 \end{cases}
$$
Integrality of $t_i$ gives
$$
 2g_i(t_i-\ell_s)-g_i^2\ \ge\ v_s+(1-2f_s)(t_i-\ell_s).
$$
The slack is the distance of $t_i$ from the interval $[\lfloor\ell_s\rfloor,\lfloor\ell_s\rfloor+1]$.

For clarity, $x\ge18/5$ follows from $a=3$ and $z>3/5$ at $k=5$, and $a\ge k$ for $k\ge6$ by induction on $2^r-1\ge r(r+1)$. Use $c_i=w_i+\eta_i$, $\eta_i=g_i/(D+j_s)$. These weights are positive and have ratio at most $4/3$ since $x\ge 3+3/5$ and $|\eta_i|\le1/18$. Expand $\mathcal Q(c)$ and drop the nonnegative term $\|B^\top\eta\|^2$. Equations (4) and (5) give
$$
 \mathcal Q(c)\ \ge\ \mathcal Q(w)+\sum_i (A_{\sigma_i}+B_{\sigma_i} t_i)-4L . \tag{7}
$$
Indeed the effect of the degree errors on the linear and square corrections is bounded at each $i$ by
$$
 |\delta_i|\left(\frac{2(rx+h)}{D+j_s}+\frac{1}{(D+j_s)^2}\right)\le4|\delta_i|,
$$
using $rx+h=D+rz<D+d$.

By (3) and (6) the sum in (7) is exactly
$$
 n\big[V_D+C(p-p_*)\big]+(B_1-B_0)E
 +(A_0-A_1-dW)\Delta_0+(A_0-A_1-aW)\Delta_1 . \tag{8}
$$
Here $0<\ell_s<d$ since $rz<d$. We have $|A_s|\le(d+1)/D$, $|B_s|\le1/D$ and $|W|\le k/D$. Thus $|C|$ and the two absolute coefficients of $\Delta_s$ in (8) are bounded by
$$
 (2(d+1)+dk)/D\le4
$$
using $d\le4a/3$, $D\ge ra$ and $k\ge5$. Since $D\ge15$, all losses involving $L,E$ are covered by (4). Consequently
$$
 \mathcal Q(c)\ \ge\ n\big[(K+C)(p-p_*)+V_D\big].
$$
We have $K>4$. This proves (2). Also $V_D=(V/D)(1+O(1/k))$ and $C=O(1)$, giving one side of (1).


## 4. An incidence model with integer degrees

We now prove Theorem 3 and the construction in Theorem 1. All implicit constants below are absolute and all estimates hold for sufficiently large $k$. First let $p$ be **any rational** with
$$
 0<p_*-p\le\frac{2V}{DK}.
 \tag{9}
$$
We shall make a more specific choice at the end. We prescribe proportions of two classes of points and two types of edges, labelled by $s,\theta\in\{0,1\}$ respectively. Take $n$ sufficiently divisible. Use $(1-p)n,pn$ points of degrees $a,d$, and $m=(a+p)n/k$ edges. An edge of type $\theta$ has $h+\theta$ high slots and $k-h-\theta$ low slots. Use $q(p)n$ edges of type 1 and all others of type 0. These choices are forced by counting all high slots.

For a point in class $s$, the mean number of incident edges of type 1 must be
$$
 \mu_0=\frac{b q(p)}{1-p},\qquad
 \mu_1=\frac{(h+1)q(p)}p.
$$
We use $\lfloor\mu_s\rfloor,\lceil\mu_s\rceil$ in the proportions giving this mean, and assign that many type 1 slots to each point, writing $t_i$ for the number assigned. Every other slot there is of type 0. The prescribed counts agree on the two sides for each class and type by the formulas for $q(p)$ and $m$.

Here are useful uniform estimates justifying the choices. At $p=p_*$ we have $\mu_s=\ell_s$ by (6). Both $p_*$ and $1-p_*$ are at least $1/(2k)$ by their formulas. Also $|p_*-h/r|=hb/(r(rx+b))=O(1/a)$. These estimates and (9) give $p,1-p\ge1/(3k)$. Since $q'(p)=d-h/k$ and $\mu_s(p_*)\le d$, direct subtraction gives
$$
 |\mu_s-\ell_s|=O(k^2 a |p-p_*|)=O(V/a^2). \tag{10}
$$
Each of $\ell_s$ and $j_s-\ell_s$ is at least $a/k$. For the low complement use $a-hz>a-(k-2)(a+1)/k\ge a/k$ for large $k$, and the other three follow from $a/k<z<d/k$. Thus both slot counts per point are at least $a/(2k)$. In particular both edge populations are positive. All required counts are rational multiples of $n$ and can be made integral at once.

We impose a second balance condition on each edge. Fix a class $s$ and type $\theta$. Let $c$ be the number of class $s$ positions per edge of this type. Inside class $s$, split the points by the actual value of $t_i$ into at most two groups. Let $\xi$ be the fraction of the class $s$, type $\theta$ slots coming from the group with $t_i=\lfloor\mu_s\rfloor+1$, zero if absent. Give each edge of type $\theta$ either $\lfloor c\xi\rfloor$ or $\lceil c\xi\rceil$ positions for this group. The total is prescribed and integral, so this is possible. All remaining class $s$ positions are for the other group.

For each combination of class, type and group, pair the point slots with the edge slots by a uniform random bijection, independently across the at most eight categories. Ignore empty categories. At present repeated incidences are allowed. Let $B$ count the incidences with multiplicity, and still set $A=BB^\top-\operatorname{diag}(J_i)$. Then $A$ is symmetric nonnegative, possibly with a diagonal, and has row sums $rJ_i$. Equations (4) and (5) hold counting slots rather than distinct neighbors, with $E=L=0$. Put
$$
 e=(A-DI)w,\quad e_i=t_i-\ell_{\sigma_i}.
$$
We write $e$ for this vector in the rest of the proof. It is fixed before the bijections are chosen. We have $|e_i|\le2$ and
$$
 \|e\|^2=n V\big(1+O(1/a^2)\big). \tag{11}
$$
Indeed the mean square in class $s$ is $\{\mu_s\}(1-\{\mu_s\})+(\mu_s-\ell_s)^2$, where braces denote fractional part. The periodic function $t\mapsto\{t\}(1-\{t\})$ is 1-Lipschitz. Now apply (9) and (10).

## 5. Two properties of the same matching

**Small sums on edges.** Set $\eta_i=e_i/(D+J_i)$. For every matching as above,
$$
 \|B^\top\eta\|^2=O(mZ/D^2)=O\big(nZ/(k^2D)\big). \tag{12}
$$
To see this, consider $D\eta$ on slots. In one class and type it has at most two values differing by at most one. The average of $e_i$ on type 1 slots in class $s$ is
$$
 \mu_s-\ell_s+\frac{\{\mu_s\}(1-\{\mu_s\})}{\mu_s}.
$$
Indeed a point occurs proportionally to $t_i$. For type 0 replace the last term by its negative with denominator $j_s-\mu_s$, using weights $j_s-t_i$. This slot mean is $O(k^2 V/a)$ since $v_s=O(kV)$ by $p_*,1-p_*\ge1/(2k)$, (10) applies and both denominators are at least $a/(2k)$. Multiplying by $D/(D+j_s)$ preserves this estimate. Thus the squares of the means of the whole edge sums of $D\eta$, each mean taken over edges of its type, contribute $O(m k^6 V^2/a^2)=O(mZ)$, using $V\le Z$ and exponential growth of $a$.

For the deviations from the means, keep one class and type fixed. The number of positions from the upper group on a uniformly chosen edge of that type has mean $c\xi$. Its variance is at most both $1/4$ and $c\xi(1-\xi)$. Indeed its support consists of adjacent integers, which minimizes variance at the prescribed mean, and the binomial distribution with parameters $c,\xi$ is another choice of that mean. For a single group the variance is zero. For two groups the class sum of $D\eta$ on an edge is affine in this count, with slope $D/(D+j_s)$. Its variance is thus at most $1/4$ and at most $c$ times the variance of one class slot. Multiplying by the number of edges of the type and summing over classes and types bounds the sum of squared deviations by both $O(m)$ and $O(\sum_i J_i e_i^2)=O(anV)$. In combining classes use $(x+y)^2\le 2x^2+2y^2$. Since $an=O(km)$, we get $O(mZ)$, proving (12).

**Every cut has sufficient weight.** With positive probability the following holds simultaneously for all point sets $S$ with $1\le |S|=s\le n/2$.
$$
 \sum_{i\in S,\ j\notin S} A_{ij}\ \ge\ \frac{k a s}{2000}. \tag{13}
$$
We include the probability estimate because the bijections have prescribed group sizes.

Fix $S$ and put $\alpha=s/n$. Write $\alpha_0,\alpha_1$ for its fractions within the two point classes. In class $i$ and type $\theta$, its fraction of slots is at most $(1+2k/a)\alpha_i$. Indeed the number of such slots per point differs from its class mean by at most one, and the mean is at least $a/(2k)$. To handle the division into groups, on each edge keep for counting only the floor of the mean number of positions of each group on edges of that type. At most one position per class is discarded, hence at most two per edge. Fix these positions before matching. Treat discarded positions as empty in the probability bound. In each group a kept position is occupied by $S$ with probability equal to the fraction of that group's slots from $S$. Multiplying by the floor instead of the mean can only decrease the expected count. Dividing by $k$, the resulting mean fraction of occupied positions on a fixed edge of type $\theta$ is therefore at most
$$
 (1+2k/a)\big((1-\rho)\alpha_0+\rho\alpha_1\big),\qquad \rho=(h+\theta)/k .
$$
We have $|\rho-p|=O(1/k)$ and
$$
 \max\{\rho/p,(1-\rho)/(1-p)\}\le2+O(k/a).
$$
For the ratio estimate compare first with $h/r,b/r$, then use $p=h/r+O(1/a)$. Thus the displayed bound on the occupied fraction is at most both $3\alpha$ and $\alpha+1/50$ for large $k$. In particular it is at most $\alpha^{2/3}$. Use $3\alpha$ up to $1/27$, and concavity of $\alpha^{2/3}-\alpha$ on $[1/27,1/2]$ beyond that.

Count all slots for the next deterministic step. Call an edge dense if at least $19k/20$ of its slots are occupied by $S$. An edge with $u$ occupied slots contributes $u(k-u)$ to the left side of (13). If (13) fails, fewer than $as/100$ occupied slots are on edges that are not dense. Thus more than $0.99as$ occupied slots lie among at most
$$
 \frac{20ds}{19k}\le 1.06as/k
$$
dense edges. Discard at most two positions per dense edge as above. For large $k$ at least $0.98as$ occupied positions remain.

For a fixed choice of at most $1.06as/k$ edges, let $N$ be its number of slots including the discarded ones and $l=\lceil0.98as\rceil$. If $N<l$ this choice cannot work. Otherwise write $p_j$ for the marginal occupancy probabilities, with zeros on discarded positions. The probability of simultaneous occupancy of any $l$ specified slots is at most the product of their marginals, by sampling without replacement within each bijection. Summing these products and using the arithmetic mean bound for elementary symmetric means gives
$$
 \Pr(\text{at least } l\text{ occupied})\ \le\
 \binom Nl \left(\frac{\sum_j p_j}{N}\right)^l
 \ \le\ \exp(0.29as)\alpha^{0.65as}.
$$
For the mean bound one may average two coordinates at a time. With fixed sum the elementary symmetric polynomial cannot decrease under this operation. Averaging the largest and smallest repeatedly converges to equal coordinates since the sum of squares drops by half the square of their difference at each step. For the binomial estimate, $N-l\le0.08as$, so use $\binom Nl\le(\mathrm e N/(N-l))^{N-l}$, interpreted as 1 if $N=l$. The numerical bound follows from $0.08\log(1.06\mathrm e/0.08)<0.29$.

There are at most $(\mathrm e/\alpha)^s$ choices of $S$ and at most $(\mathrm e/\alpha)^{1.06as/k}$ choices of the edges. For the latter use $\sum_{j\le t}\binom mj\le(\mathrm e m/t)^t$ with $t=1.06as/k\le m$ and $m/t\le1/\alpha$, by evaluating $(1+t/m)^m$. The combined bound for each $s$ is at most $\alpha^{0.2as}$ for sufficiently large $k$. Indeed the loss in the exponent $0.65as$, divided by $as$, is at most
$$
 0.29/\log 2+(1/a+1.06/k)(1+1/\log 2)<0.45
$$
using $\alpha\le1/2$ and natural logarithms. Summing $2^{-0.2as}$ over $s\ge1$ proves (13).

We can therefore fix one matching for which (12) and (13) both hold.


## 6. A spectral gap and completion of the construction

We need a gap away from the nearly constant vector. Let $L_A=\operatorname{diag}(rJ_i)-A$. For every vector $y$ with arithmetic mean $\bar y$, (13) implies
$$
 y^\top L_A y\ \ge\ \frac{(ka/2000)^2}{2rd}\sum_i(y_i-\bar y)^2 . \tag{14}
$$
To see this first take $f\ge0$ supported on at most $n/2$ points. Integrate (13) over positive level sets of $f_i^2$. Then
$$
 (ka/2000)\|f\|^2
 \le\sum_{i<j} A_{ij}|f_i^2-f_j^2|
 \le (f^\top L_A f)^{1/2}(2rd\|f\|^2)^{1/2}
$$
by Cauchy's inequality and the row sums. Apply this to the positive and negative parts of $y$ after subtracting a median. Their two energies sum to at most the original energy, and centering at the mean minimizes the squared norm. This proves (14).

Use $v=w+\eta$ with the correction from (12). For $y\perp v$, we have
$$
 n\bar y^2\le \frac{\|v-x\mathbf 1\|^2}{n x^2}\|y\|^2=O(1/a^2)\|y\|^2 .
$$
Since $rd-D=b=O(k)$ and the coefficient in (14) is bounded below by a positive constant times $D$, there is an absolute $c>0$ with
$$
 \mathcal Q(y)\le-c D\|y\|^2\qquad(y\perp v) . \tag{15}
$$

From $\eta_i=e_i/(D+J_i)$ we get the exact identities
$$
 (A-DI)v=BB^\top\eta,\qquad
 \mathcal Q(v)=\mathcal Q(w)+\sum_i\frac{e_i^2}{D+J_i}+\|B^\top\eta\|^2 .
$$
The class calculation for (11) gives $\sum_i e_i^2/(D+J_i)=nV_D+O(nV/(a^2D))$. From (12), since $\|B\|^2\le kd$ by Cauchy on each row and the column sums $k$, we have
$$
 \begin{aligned}
 \mathcal Q(v)&=n\big[(K+C)(p-p_*)+V_D+O(Z/(k^2D))\big],\\
 \|(A-DI)v\|^2&\le kd\|B^\top\eta\|^2=O(nZ/k^2).
 \end{aligned}
$$
Here we absorbed $C(p-p_*)$ in the error using (9), $|C|\le4$, $V\le Z$ and $K\gg k^2$.
For any $t\in\mathbb R$ and $y\perp v$, completing the square in (15) gives
$$
 \mathcal Q(tv+y)
 \le t^2\left[\mathcal Q(v)+\frac{\|(A-DI)v\|^2}{cD}\right].
$$
All estimates are uniform over rational choices (9). Choose an absolute constant $C_0>0$ sufficiently large and then a rational $p$ such that
$$
 C_0 < \frac{k^2D}{Z}\big[(K+C)(p_*-p)-V_D\big]<C_0+1 .
$$
For sufficiently large $k$ this is possible and implies (9), since $Z\le kV$, $V_D\le V/D$ and $(K+C)/K\to1$. The bracket in the bound on $\mathcal Q(tv+y)$ is strictly negative. For $t=0$ use (15) itself. Thus the largest eigenvalue of $A$ is less than $D$.

**From slots to sets.** Use the [incidence lifts](critical.md#4-realizing-the-slots-by-linear-partite-systems) to make the system linear and $k$-partite. First clone both sides $k$ times, shifting cyclically by distinct residues on the $k$ slots at each edge. This removes repeated incidences. Then lift to remove four-cycles and, if desired, to any prescribed incidence girth. Keep every component at every step, using a common number of copies across the components. Equivalently assign cyclic shifts greedily to forbid zero signed sum on all cycles of the current shortest length. A closed walk of that length without immediate reversal is a cycle. The projections of shortest cycles in a lift would have zero signed sum, so the shortest length increases. The degree proportions are unchanged.

If the resulting system were FC it would have a nonzero common vector $q\ge0$ with $A' q\ge Dq$ for its new adjacency matrix $A'$, by the [necessary degree inequality](sparse.md#1-a-bound-on-the-contributions-of-overlapping-sets). Sum this inequality over all copies of each point and let $y_i$ be the corresponding sum of its weights. This gives $Ay\ge Dy$. Indeed every copy of point $j$ has exactly $A_{ji}=A_{ij}$ neighbors above label $i$, including contributions from distinct slots with the same original label. But $y$ is nonnegative and nonzero, contradicting $\mathcal Q(y)<0$. This proves $0\le U'_k-\tau_k=O(Z/(k^2 D K))$. Since $D=ra+h$,
$$
 \frac{D}{D+j_s}=1-\frac1k+O(1/D)
$$
for both $s$. Hence $V_D/(K+C)=(V/(DK))(1-1/k+O(1/D))$. Using $Z\le kV$ proves (1), and using $Z\le1$ proves the second assertion of Theorem 3.


## 7. Two different subsequences

We prove Corollary 4. Since $D=2^{k-1}-1$ and $K=(D^2/k)(1+O(1/k))$ by the formulas in Section 1, (1) implies that the normalized gap is $8V+O(1/k)$. We show both endpoints of $[0,1/4]$ are limit points of $V$.

Take $r=2^t$, $k=r+1$. Now $h=r-1$, $b=1$, $a=2^{r-t}-1$, and $p_*\to1$. Thus $V$ differs by $o(1)$ from $\{z\}(1-\{z\})$ since $\ell_1=d-z$. Also $a/k<z<(a+1)/k$. We only need $a$ modulo $k$. Throughout $2^t\equiv-1\bmod k$.

* Let $t=2^j$ with $j\ge1$. Then $2t$ divides $r$, so $r-t\equiv t\bmod 2t$. Consequently $a\equiv-2\bmod k$ and $\{z\}\to1$. This gives $V\to0$.
* Let $t=3^j$. Then $t$ divides $2^t+1$. This follows by induction because if $y=2^t\equiv-1\bmod 3$ then $y^3+1=(y+1)(y^2-y+1)$ acquires an extra factor of three. Both $t$ and $(2^t+1)/t$ are odd. Thus $r+1\equiv t\bmod 2t$. It follows that $2^{r-t+1}\equiv1\bmod k$ and $a\equiv(k-1)/2\bmod k$. Hence $\{z\}\to1/2$ and $V\to1/4$.

## 8. Finite examples with integer certificates

For fixed small $k$ we use specific matchings. In the table $n,m$ refer to the base incidence multigraph. Both sides are copied $N$ times. Each linear system after copying has the stated average and is non-FC. Thus the first numerical column after $N$ is a lower bound for $\tau_k$. The sufficient average is (2) rounded **up** to twelve decimal places for $k\ge5$, and $34/15$ for $k=4$ from the [earlier proof](threshold.md). The four-uniform example is included here separately from Theorems 1 and 2.

| $k$ | $n$ | $m$ | $N$ | Non-FC average | Sufficient average | Steps |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 574 | 325 | 8 | $650/287$ | $34/15$ | 56 |
| 5 | 1298 | 961 | 10 | $4805/1298$ | 3.701870471542 | 34 |
| 6 | 6308 | 6497 | 12 | $19491/3154$ | 6.179772149407 | 17 |
| 7 | 11251 | 16843 | 14 | $117901/11251$ | 10.479157557373 | 10 |
| 8 | 30449 | 69032 | 32 | $552256/30449$ | 18.137081687430 | 11 |

The [first program](integer_degree.py) checks the upper averages exactly in the quadratic field generated by $z$. The following instructions reconstruct the lower examples using integer arithmetic. Two independent implementations are available. All indices start at zero.

* Use the two degree classes of Section 4 with $H=km-an$ high points at the end. Use $dH-hm$ edges of type 1. In each class distribute its slots of type 1 evenly, using the ceiling at the last labels when necessary.
* For each edge type $\theta$ and each point class, list the contributing labels in two groups. First use the labels with the extra type 1 slot, and then the remaining labels. Each group consists of consecutive labels starting at $i_0$, say $s$ in number. Skip empty groups. If each label in this group has $u$ slots of the current type, use $u$ passes. In pass $j=0,\ldots,u-1$ list
$$
 i_0+((v t+j^2+2\theta)\bmod s),\qquad 0\le t<s,
$$
where $v$ is the least integer at least $2j+6$ coprime to $s$. Concatenate the passes and groups. Deal the low list cyclically to the edges of this type in reverse index order starting at the last, and then the high list in forward order starting at zero. Append each label to its edge. Process type 0 before type 1.
* Start at $y$ equal to the vector of point degrees. Replace $y$ by $(A+dI)y$ the number of times in the last column. Check $y>0$ and $Dy-Ay>0$ at every label. [Exact least margins](integer_degree.txt)
* On the cyclic group of order $N$ assign an offset $s$ to each slot. At position $j$ use the least $s\in[0,N)$ congruent to $j\bmod k$ that keeps all triples
$$
 (i,i',s'-s\bmod N)
$$
distinct over ordered pairs of different slots in a common edge. Here $i,i'$ are the labels at those slots. Process edges and slots in order, checking both directions immediately. In all five cases the [second program](integer_lifts.py) finds such an offset at every step.

For $0\le t<N$ replace each edge by the set of pairs $(i,t+s\bmod N)$ from its slots. The $k$ parts are indexed by the second coordinate modulo $k$. If two points occur together they determine the ordered slot pair by the difference condition, then determine $t$. This proves linearity and excludes repeated edges. The same strict inequality $Ay<Dy$ holds on the lifted system with the value $y_i$ on all copies of $i$. This excludes FC. The [reconstructed sizes and integer margins](integer_lifts.txt) agree with the first program.

[中文证明](integer-zh.md) · [Lean upper bound](../formal/Frankl/OptimalPlan.lean) · [Strict improvement](../formal/Frankl/DegreeCorrection.lean) · [Conditional lower criterion](../formal/Frankl/ExpansionGap.lean) · [Verification scope](verification.md#integer-correction)
