# Failure of both restricted tests at the smallest possible maximum degree

[Preprint · Hexagon 2612.10850v1](https://hexagonmath.org/2612.10850v1)

**AI research draft without independent human peer review.** [中文](degree-zh.md) · [Definitions](uniform.md) · [Construction of the core](critical.md) · [Checks](verification.md#degree-counterexamples)

**Theorem.** Fix $k\ge4$, set $r=k-1$, $D=2^r-1$, $d=\lceil D/r\rceil$. There are arbitrarily large connected linear $k$-partite systems of $k$-sets, of maximum degree $d$, that pass **both** the Morris and Vaughan tests strictly but are not Frankl-complete. Their incidence graphs can have arbitrarily large girth. Every point has degree one or $d$.

Strict passage means there is a positive integer weighting with all Morris scores strictly positive and a positive rational solution to Vaughan's equations whose sum is strictly less than one. No system of $k$-sets with smaller maximum degree can even pass the weak Morris inequalities, allowing arbitrary intersections, by the [degree bound](sparse.md#1-a-bound-on-the-contributions-of-overlapping-sets). A Vaughan solution gives a weak nonnegative Morris solution over the reals, which also suffices for that bound. It cannot be identically zero since every restricted family contains at least the lower face.

[Long's example](https://hexagonmath.org/pdf/2612.01186v1#page=4) has twelve quadruples through one point. The [seven-point example](uniform.md) minimizes the number of uniform generators. Here we minimize maximum degree. As in those examples, a non-FC system has an extension in which all original points are below half. That extension can still have abundant new points.

## 1. The equations on a linear system

Use $V$ for the $n$ points. For each $i$ take all subsets omitting $i$ and all supersets of edges through $i$. This family $H_i$ has $h_i$ members. Put $Q_{ij}=2|\{X\in H_i:j\in X\}|-h_i$. Let $A_{ij}$ count edges through $i,j$ for $i\ne j$, with $A_{ii}=0$.

Write $s_i$ for the degree and $p_i=(D/(D+1))^{s_i}$. Linearity makes the petals at $i$ disjoint. The rows missing from $H_i$ have $i$ present and omit at least one element of each petal, hence number $m_i=2^{n-1}p_i$. A coordinate in a petal has balance $-1$ among the $D$ proper subsets of that petal. A free coordinate has zero balance. Subtracting from the full cube gives
$$
 Q_i q=\frac{m_i}{D}\big((Aq)_i-Dq_i\big),\qquad
 h_i=2^n-m_i .
$$
In particular, with
$$
 B(s)=D\left(2\left(\frac{D+1}{D}\right)^s-1\right),
$$
a positive rational vector $q$ with
$$
 (Aq)_i-Dq_i=\sigma B(s_i)\quad(i\in V) \tag{1}
$$
satisfies $Q_iq=\sigma h_i$. For $\sigma>0$, clearing denominators gives strict Morris scores. The vector $q/(\sum_j q_j+\sigma)$ satisfies Vaughan's equations and its sum is less than one. If $\sigma=0$ this gives weak inequalities and a Vaughan solution of sum one. [Lean reduction](../formal/Frankl/LinearMorris.lean)

Put $D=ar+h$, $1\le h<r$, $d=a+1$, $b=r-h$, $x=ah-1$ and
$$
 G=D-r+1=ar-(b-1),\qquad C=B(d),\qquad E=B(1)=D+2.
$$
See [the arithmetic of the remainder](critical.md#3-two-degree-classes-at-every-rank).

## 2. The three classes

Take a [core with parameter one](critical.md#3-two-degree-classes-at-every-rank). High points have degree $d$ and $dh$ high neighbors, low points have degree $a$ and $x$ high neighbors. At each low point attach one edge with $r$ new private leaves. This preserves the $k$ parts by using each other part once. It preserves linearity, connectivity and the girth of the incidence graph. All original core points now have degree $d$.

Give high, low and leaf points the respective values $U,L,F$. Subtracting $D$ times the value at the point from the sum at its neighbors gives the following three entries.
$$
 b(dL-aU),\qquad x(U-L)-hL+rF,\qquad L-GF . \tag{2}
$$
For example the first type has $db$ low neighbors. A leaf sees its own low point and $r-1$ other leaves. [Counts in Lean](../formal/Frankl/ThreeRoles.lean)

**Why FC fails.** In any feasible common weighting the leaves must all have weight zero. At a leaf of largest weight $m$, use the other $r-1$ leaves in its only edge in [Long's local criterion](https://hexagonmath.org/pdf/2612.01186v1). This gives $m\le (r-1)m/(2^{r-1}-1)$, hence $m=0$ as $r\ge3$.

To rule out the remaining weights take $M=x+r+1$ and the strictly positive comparison vector
$$
 (U,L,F)=(dM+1,aM,1).
$$
At the two types of core point the first two entries in (2) are $-ab$ and $-1$. For any nonzero feasible weighting $q$, take the largest ratio to this comparison vector. The maximum is positive, so it occurs at a core point. At that point $Aq\ge Dq$ is impossible by comparison with the strictly negative entry. [Leaf obstruction](../formal/Frankl/LeafLoss.lean) · [Ratio proof](../formal/Frankl/SparseFailure.lean)

**Why the restricted tests pass.** In (2) the weights $(dG,aG,a)$ give $(0,b-1,0)$. To solve (1) put $t=b-1$ and take
$$
 F=(ar-1)C+bE,\qquad L=GF+btE,\qquad
 U=L+\frac{L-tC}{a}.
$$
All entries are positive since $G\ge1$ and $ar-1\ge t$. The first and third entries in (2) give $btC$ and $btE$. Multiplying the middle one by $a$ gives
$$
 -L-xtC+arF=t(F-bE-xC)=abtC.
$$
Thus $\sigma=bt$. This proves the strict claim for $b\ge2$. When $b=1$ it gives the weak solution. [Lean equations](../formal/Frankl/SparseVaughan.lean)

## 3. Strict solutions when $b=1$

Now $h=r-1$, so $rd=2^r$. Thus $r$ is a power of two and $r\ge4$. If $r=2^m$ then $2m\le 2^m=r$, giving $r^2\mid2^r$, so $d/r$ is integral. Also $a\ge3$. [Integer counts](../formal/Frankl/MixedCounts.lean)

Split low points into two classes, plus and minus. In the core use only the following edges, with the stated incidence counts per point.

* At each high point use one edge containing $h$ high and two plus points, $d-2$ edges each containing $r$ high and one minus point, and one all-high edge.
* A plus point uses $a$ edges of the first type. A minus point uses $x/r$ edges of the second type and $d/r$ all-minus edges. These numbers are integers with sum $a$ because $x=ar-d$.

For $H$ high points take $2H/(ah)$ plus points and $(d-2)H/x$ minus points. Indeed the first type gives $H/h$ edges, each with two plus positions. The second gives $(d-2)H/r$ edges, each with one minus position. Scale $H$ to clear all denominators including the pure edge counts. Match the positions and use the [partite construction and cyclic shifts](critical.md#4-realizing-the-slots-by-linear-partite-systems). Keep a connected component and attach one edge with $r$ new leaves to every low point as before. The two mixed types ensure that each component contains all types of points.

Use weights $(U,V,L,W,F)$ in order on high, plus, minus, plus leaves and minus leaves. The five left sides of (1) are
$$
 \begin{aligned}
 &2V+(d-2)L-aU,\\
 &(x+1)(U-V)-hV+rW,\\
 &x(U-L)-hL+rF,\\
 &V-GW,\qquad L-GF .
 \end{aligned} \tag{3}
$$
Here $G=ar$. All leaf weights again vanish in a feasible FC weighting. Put $M=x+1$, $K=r+1$. The comparison vector
$$
 ((dM+1)K,(aM+1)K,aMK,1,1)
$$
has the three core entries $(2-a)K,-hK+r,-1$ in (3), all negative. The same maximum ratio contradiction rules out FC. [Lean comparison](../formal/Frankl/MixedRoles.lean)

For the positive solution put
$$
 \begin{aligned}
 Y&=aC+E,& T&=xC+Y,\\
 V_0&=d(x+1)T-2Y,& L_0&=V_0-T.
 \end{aligned}
$$
Use
$$
 (U,V,L,W,F)=
 \left(r(dL_0+2Y),\,GV_0,\,GL_0,\,V_0-2xE,\,L_0-2xE\right).
$$
Since $T>Y>E$ and $d\ge4$, $L_0>(d(x+1)-3)T>2xE$. Hence all entries are positive. The last two entries of (3) are $2xGE$. For the first one use $V_0-L_0=T$ to get $2G(T-Y)=2xGC$. For the two remaining identities, subtract the term $2xGC$ and divide by $r$. The results reduce respectively to
$$
 \begin{aligned}
 &(x+1)(2Y-dT)+V_0-2xY=0,\\
 &2xY-2xY=0.
 \end{aligned}
$$
Therefore (1) holds with $\sigma=2xG>0$. This finishes the strict construction for every $k$. [Strict solution in Lean](../formal/Frankl/StrictBudget.lean) · [Combined statement given the local counts](../formal/Frankl/MixedCounts.lean)

## 4. Examples and certificates

For $k=4$ use [100 points and 39 quadruples](examples/hundred.json). The four high points form a quadruple and each lies in two more quadruples with three low points apiece. Partition the 24 low points into six quadruples separating the three low points from each previous edge. Give each low point three private leaves in its third quadruple. In the supplied example one reads
$$
 Q(33135,22317,4287)^{\mathsf T}=98\,(h_i)_{i\in V},
$$
where the three weights are repeated on their respective classes. The divisor for Vaughan's solution is 976,910. The negative potential is $(16,10,1)$. [Certificate](examples/hundred.blocks.json)

For $k=5$ the [strict example](examples/strict.json) has 605 points, 280 edges, and degrees four and one. There are 180 high points, 40 plus points, 45 minus points and respectively 160 and 180 leaves. The five values are $(520514336,399900960,388593456,32407080,31464788)$. The factor multiplying $(h_i)$ is 648,000 and the Vaughan divisor is 138,024,767,040. The negative potential is $(185,140,135,1,1)$. [Certificate](examples/strict.blocks.json)

Both examples are checked by inclusion-exclusion over the incident edges for each restricted row. The separate negative verifier checks every point by enumerating local subsets of at most four points. [Reproduction and scope](verification.md#degree-counterexamples)
