# Average degree and Frankl-completeness of linear set systems

**AI research draft without independent human peer review.** [中文](threshold-zh.md) · [Quadratic criterion in Lean](../formal/Frankl/RayleighPrice.lean) · [Verification](verification.md#average-degree) · [Code and examples](average_degree.py)

[Tighter intervals for four, five, six and eight](quad.md) include three explicit systems with integer point weights.

**[The next refinement](integer.md)** identifies the leading error in $U_k$, proves a strictly stronger upper bound at every $k\ge5$ and reduces its gap to the supremum to $O(1/(k8^k))$.

A system $P$ is **linear** if any two distinct edges meet in at most one point. It is **Frankl-complete** (FC) if every finite union-closed extension has a point of $V=\bigcup P$ in at least half its rows. Such an extension must contain all the edges of $P$ and can use new points. We assume $P$ nonempty.

## 1. The interval

For each $k\ge4$ let $\tau_k$ be the supremum of the average degrees $k|P|/|V|$ of non-FC linear systems of $k$-sets. Put
$$
 r=k-1,\quad D=2^r-1=ra+h,\quad 0<h<r,\quad b=r-h,\quad d=a+1 .
$$
The residue is nonzero and $a\ge2$ by the [degree arithmetic](critical.md#3-two-degree-classes-at-every-rank). Write
$$
 T(z)=r(a+z)+b,\qquad M(z)=a+\frac{h(a+z)}{T(z)},\qquad
 G(z)=a(a+1)-Dz-kz^2 .
$$
Let $z_*$ be the positive root of $G$ and $z_0=\lfloor a/k\rfloor$.

**Theorem 1.** Every linear system of $k$-sets with average degree at least $U_k$ is FC, where
$$
 U_4=\frac{34}{15},\qquad U_k=M(z_*)\quad(k\ge5).
$$
There are arbitrarily large linear $k$-partite minimal FC systems of average degree $L_k=M(z_0)$ and maximum degree $d$. Removing one edge gives non-FC systems with averages tending to $L_k$. Hence
$$
 L_k\le\tau_k\le U_k < D/r,\qquad
 U_k-L_k<\frac{hb}{T(z_0)^2},\qquad
 a(U_k-L_k)<D/r-U_k. \tag{1}
$$
In particular the remaining interval has length $O(k^2 4^{-k})$. The average degree condition $D/r$ is due to [C. D. Long, Theorem 2](https://hexagonmath.org/pdf/2612.01186v1#page=2). That theorem also treats fractional pair packings. The improvement here concerns linear systems.

| $k$ | $L_k$ | Sufficient average, rounded up | $D/r$ |
|---:|---:|---:|---:|
| 4 | $9/4$ | $34/15$ | $7/3$ |
| 5 | $48/13$ | 3.702001670 | $15/4$ |
| 6 | $241/39$ | 6.179783817 | $31/5$ |
| 7 | $241/23$ | 10.479161498 | $21/2$ |
| 8 | $1324/73$ | 18.137082151 | $127/7$ |
| 9 | $1243/39$ | 31.871838066 | $255/8$ |

For example, $17|V|\le30|P|$ suffices for quadruples. In the other direction a seven-uniform example has 206,241 points and 308,721 edges, with all edges essential. [Calculations](average_degree.txt) · [Formal upper bound](../formal/Frankl/OptimalShift.lean) · [Formal interval estimates](../formal/Frankl/DegreeWindow.lean)

## 2. A quadratic test

For $W$ a set of points write $c(W)=\sum_{i\in W}c_i$ and $Q_c(W)=c(W)^2-\sum_{i\in W}c_i^2$. Put $D_s=2^s-1$.

**Theorem 2.** Suppose $P$ is linear and its edges have sizes at least three. Suppose $c$ is a nonzero vector with $c_i\ge0$ and $3c_i\le4c_j$ for all $i,j$ on each edge of size at least four. On edges of size three there is no local restriction. If
$$
 \sum_{X\in P}\frac{Q_c(X)}{D_{|X|-1}}\ \ge\ \sum_{i\in V} c_i^2, \tag{2}
$$
then $P$ is FC. The certificate $c$ in (2) need not itself be a feasible point weight in the FC criterion.

**A potential at all vertices.** Suppose the system is non-FC. There are positive $y_i$ such that
$$
 B_i(X)=\min_{\varnothing\ne W\subseteq X\setminus\{i\}}\frac{y(W)}{D_{|W|}},
 \qquad \sum_{X\ni i}B_i(X)<y_i\quad(i\in V). \tag{3}
$$
In particular $B_i(X)<y_i$ on each edge. Indeed, the [single-face alternative](README.md#4-a-common-certificate-or-one-obstruction-per-point) gives a nonnegative weight and one strictly negative lower-face test at each point. The weight at that point must be positive since all the other balances in this test are nonnegative. In a linear link the petals are disjoint. If that point's inequality in (3) failed, the [petal payment bound](../formal/Frankl/PackedLinks.lean) would cover every such test, a contradiction. This is the local formula of [Long, Theorem 1](https://hexagonmath.org/pdf/2612.01186v1) applied to the negative alternative. [Derivation in Lean](../formal/Frankl/PetalDeficit.lean)

**Key estimate.** On a single edge $X$ of size $r+1$, suppress the argument $X$. We claim
$$
 D_r\sum_{i\in X} c_i^2\,B_i/y_i\ \ge\ Q_c(X). \tag{4}
$$
Summing after division by $D_r$ contradicts (2), by (3) and $c\ne0$. This proves Theorem 2 once (4) is known. For $r\ge3$ it suffices to treat $1\le c_i\le4/3$ on the edge, by scaling or the all-zero case.

## 3. The edge estimate

Order $y_1\le\cdots\le y_{r+1}$. Following the lemma in [Long, Section 3](https://hexagonmath.org/pdf/2612.01186v1#page=3), take $s$ the smallest size attaining any $B_i$, let $q=s+1$, $I=[s]$, $A=y(I)$, and $C=c(I)$. Then
$$
 B_q=A/D_s,\qquad
 D_rB_i+y_i\ge D_rB_q+y_q\quad(i\in I). \tag{5}
$$
To see the first assertion, for each size take the smallest allowed weights. Start with any center attaining size $s$. If the center is at least $q$, excluding $q$ instead preserves the numerator at $s$ and cannot decrease it at any larger size. If the center is $i<q$, the numerator decreases by $y_q-y_i$ at every size at least $s$, giving the largest decrease in the quotient at $s$. No smaller size can improve it. For the second assertion, the optimal size at $i\in I$ is at least $s$. Its numerator exceeds the one for $q$ at that size by $y_q-y_i$. This proves (5), including ties. If $s=1$ we get $B_1\ge B_2=y_1$, contradicting (3). Hence $s\ge2$. [Choice without sorting](../formal/Frankl/ShortestPetal.lean) · [Exchange proof](../formal/Frankl/PetalComparison.lean)

Put $\lambda=\sqrt{D_r/D_s}$. On adding $\sum_{i\in X}c_i^2$ to the left side of (4), the contribution of $I\cup\{q\}$ is at least
$$
 (\lambda^2 A+y_q)\left(\sum_{i\in I} c_i^2/y_i+c_q^2/y_q\right)
 \ \ge\ (\lambda C+c_q)^2 \tag{6}
$$
by (5) and Cauchy's inequality. When $s=r$, this gives (4) for arbitrary $c$, covering all triples. Otherwise put $m=r-s$. Each remaining vertex contributes at least its square. It suffices that
$$
 s(\lambda-1)\ge 4m/3 , \tag{7}
$$
since $C\ge s$ and the remaining $m$ weights total at most $4m/3$.

Here is a check of (7) outside two short cases. Squaring gives $(3s+4m)^2D_s\le (3s)^2 D_{s+m}$. When $m$ increases by one, the left side grows by a factor at most $(14/10)^2<2$ if $m\ge1$ and $s\ge2$, while the right side more than doubles. At $m=1,s=3$ use $13^2\cdot7\le9^2\cdot15$. At $m=1,s\ge4$ use $(3s+4)^2\le2(3s)^2$. For $s=2$ start at $m=3$ with $18^2\cdot3\le6^2\cdot31$.

**Five points, $s=2$.** Write $Z$ for the sum of the last two $c_i$. Their squares sum to at least $Z^2/2$. In (6) we have $\lambda=\sqrt5>20/9$ and
$$
 (20C/9+c_q)^2+Z^2/2\ \ge\ (C+c_q+Z)^2 .
$$
The difference decreases with $Z$ and increases with $C$ for $0\le Z\le8/3$, $C\ge2$ and $1\le c_q\le4/3$. At $Z=8/3,\ C=2$ its minimum is at $c_q=4/3$, where it is positive. [Square bound](../formal/Frankl/PetalSquare.lean) · [Growth and five points](../formal/Frankl/PetalGrowth.lean)

**Four points, $s=2$.** Write $(a,b,c,d)$ temporarily for the four test weights in increasing order of **potential** $y$. At point 3 a pair minimizes. Among points 1 and 2 call a point full if we use the three-element choice there. All other points among 1, 2 and 3 use the other two of those three points. At point 4 we have
$$
 7B_4\ge\tfrac32(y_1+y_2).
$$
Indeed its two-point choice costs $\tfrac73(y_1+y_2)$ after multiplication by seven. Its three-point choice costs $y_1+y_2+y_3$ and $y_3\ge(y_1+y_2)/2$.

For a reciprocal pair with coefficients $A,B$ in these lower bounds for $7B_i,7B_j$, use
$$
 A y_j c_i^2/y_i + B y_i c_j^2/y_j\ge 2\sqrt{AB}\,c_ic_j.
$$
After dividing by two, a pair of full points contributes its product. A pair of short choices among the first three contributes $7/3$ times its product. A full point paired with a short one contributes at least $61/40$ times the product, since $(61/40)^2\le7/3$. A full point paired with point 4 contributes at least $11/9$ times the product, since $(11/9)^2\le3/2$. Drop unused positive terms. To cover every missing product it suffices to verify the following three inequalities, interchanging points 1 and 2 as needed.

| Full points | Required inequality |
|:---|:---|
| 1 and 2 | $cd\le\tfrac{21}{40}(a+b)c+\tfrac29(a+b)d$ |
| 1 | $(b+c)d\le\tfrac{21}{40}a(b+c)+\tfrac29 ad+\tfrac43bc$ |
| None | $(a+b+c)d\le\tfrac43(ab+bc+ca)$ |

For the first use $a+b\ge2$ and $cd\le(4/3)\min(c,d)$. For the second put $a=1$, use $bc\ge b+c-1$ and then $d\le4/3$. The remaining surplus is at least $(21/40)\cdot2+8/27-4/3>0$. The third uses $ab\ge a,bc\ge b,ca\ge c$. This completes (4). [Reciprocal charges](../formal/Frankl/FourCharges.lean) · [All cases](../formal/Frankl/FourPetals.lean)

The factor $4/3$ is exact for (4) across the permitted sizes. With $y=(1,1,1,s)$ for large $s$ and weights $(1,1,1,t)$, the local prices are $2/3,2/3,2/3,3/7$. The two sides of (4) are $14+3t^2/s$ and $6+6t$. Any $t>4/3$ fails for large $s$. This tests the local inequality only.

## 4. From weights to average degree

Return to the parameters of Theorem 1. Give each point of degree at most $a$ weight $x$, and each point of degree at least $d$ weight $x+1$, with $x\ge\max(3,a)$. These weights meet the restriction in Theorem 2. Write $\sigma_i$ for the indicator of the higher degree class, $j_i$ for the degree, and $m=\sum_{i\in X}\sigma_i$ for an edge $X$. Then
$$
 Q_c(X)=krx^2+2rxm+m(m-1)\ge krx^2-h(h+1)+(2rx+2h)m .
$$
Here the slack $(m-h)(m-h-1)$ is nonnegative because $m$ is integral. Put
$$
 N=D+2b(x-a),\quad R(x)=krx^2-h(h+1)+kN,\quad J(x)=Dx^2+aN .
$$
The vertex bound is
$$
 (2rx+2h)j_i\sigma_i-Dc_i^2\ \ge\ N j_i-J(x).
$$
Indeed, in the lower class the slack is $N(a-j_i)$. In the higher class it is $(D+2h(x-a))(j_i-d)$. Summing and using $\sum_i j_i=k|P|$ shows that (2) holds if
$$
 R(x)|P|\ge J(x)|V|. \tag{8}
$$
Thus average degree $kJ(x)/R(x)$ suffices. In particular $k=4,x=3$ gives $34/15$. For $k=5,x=4$ the simple integer condition is $131|P|\ge97|V|$. [Lean proof](../formal/Frankl/DegreeShift.lean)

For $k\ge5$ we have $a\ge3$. The exact choice $x=a+z_*$ minimizes this sufficient bound. Indeed for $z\ge0$,
$$
 \big(kJ(x)-M(z)R(x)\big)T(z)
 =hb\big(k(x-a-z)^2+G(z)\big).
$$
Take $z=z_*$. This proves the sufficient part of Theorem 1. [Parameter identity](../formal/Frankl/OptimalShift.lean)

## 5. Systems near the bound

We give the lower construction, using the lifting argument in [the minimal systems proof](critical.md#4-realizing-the-slots-by-linear-partite-systems). In this section $z=z_0$, $x=a+z$. Notice that
$$
 G(a/k)=a(b+1)/k>0,\qquad G((a+1)/k)=-(a+1)(h+1)/k<0.
$$
In particular $z<z_*<z+1$. We have $rz\le a$.

Use low points of degree $a$ and high points of degree $d$. Give them weights $x,x+1$ respectively, and require each low point to have $hx$ high neighbors, each high point $dh-bz$. Neighbors are counted through incidences. For each point $i$, the sum of the weights of its neighbors then equals $D c_i$. The ratio between any two weights is at most two. By the [criterion at equality](critical.md#1-classification-at-equality), any connected linear realization is minimal FC. These equations also force the proportion of high points to be $hx/T(z)$, by counting incidences between the classes. The average degree is $M(z)$. [Formal deduction from the counts](../formal/Frankl/ShiftedCounts.lean)

Use initial low and high populations $L=b(x+1)$ and $H=hx$, scaled together as necessary. An edge of type $j$ has $j$ high points. At any low point choose an integer $c$ between zero and $C=\lfloor(a-hz)/(h+1)\rfloor$. At any high point choose an integer $e$ between zero and $E=\lfloor(d-bz)/(b+1)\rfloor$. Use the following numbers of incident edges.

| Point | Type 0 | Type $h$ | Type $h+1$ | Type $k$ |
|:---|---:|---:|---:|---:|
| Low | $c$ | $a-hz-(h+1)c$ | $h(z+c)$ | 0 |
| High | 0 | $b(z+e)$ | $d-bz-(b+1)e$ | $e$ |

The row sums and high neighbor counts are as required. Counting types $h$ and $h+1$ from the two classes agrees provided the averages obey
$$
 (x+1)(h+1)\bar c + x(b+1)\bar e=G(z). \tag{9}
$$
For example the first type requires $L(a-hz-(h+1)\bar c)/(b+1)=Hb(z+\bar e)/h$. Substitution gives (9), and the count for the second type gives the same equation.

The right side of (9) is positive and at most $(x+1)(h+1)C+x(b+1)E$. For $r=3,4$ the capacities are 12 and 12, and the demands 6 and 12 respectively. For $r\ge5$, $a\ge r+1$ by induction on $2^r\ge r(r+1)+1$. Replacing $(h+1)C$ by $a-hz-h$ and $(b+1)E$ by $d-bz-b$ gives a lower bound on the capacity exceeding the demand by
$$
 x(x+1-r)-h\ge0 .
$$
Hence rational averages work. One can use the same proportion of low and high points taking their maximum values, with all other points taking zero. [Lean check](../formal/Frankl/ShiftCapacity.lean)

Scale the populations to make all numbers of points and edges integral. Match the incidences by type and class to form a bipartite multigraph. Replace each node by $k$ copies indexed cyclically. At each edge node label the incidences bijectively by residues $s$ and connect each edge copy $t$ to the point copy $t+s$. This gives a simple $k$-partite incidence system. Take a connected component and use the [cyclic lifts](critical.md#4-realizing-the-slots-by-linear-partite-systems) to eliminate four-cycles and, if desired, all cycles below any given length. The incidence counts persist and the average is forced in every component. The lifts can be arbitrarily large. Deleting an edge loses no point because the minimum degree is $a\ge2$. This proves the lower part of Theorem 1.

For $k\ge5$ the two identities
$$
 M(v)-M(u)=\frac{hb(v-u)}{T(v)T(u)},\qquad
 \frac{D}{r}-M(v)=\frac{hb}{rT(v)}
$$
give (1) with $u=z_0$, $v=z_*$. For $k=4$ check (1) directly at $9/4,34/15,7/3$. Since $T(z_0)\ge ar=2^r-1-h$ and $hb\le r^2/4$, the claimed order of the interval follows. [Lean estimates](../formal/Frankl/DegreeWindow.lean) · [Verification scope](verification.md#average-degree)
