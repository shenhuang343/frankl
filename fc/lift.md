# A direct construction at the exact mean

**AI research draft without independent human peer review.** [中文](lift-zh.md) · [The threshold formula](central.md) · [Lean theorem](../formal/Frankl/ExactAverage.lean) · [Verification](verification.md#sharpness-in-lean)

[Theorem 1 of the threshold note](central.md#1-the-threshold-and-the-smallest-examples) includes a construction at the smallest possible size. For the exact supremum one needs arbitrarily large examples. Here is a second construction for that purpose, with a complete Lean proof from the divisibility assumption to the least upper bound.

## Statement

Use $r=k-1\ge6$ and $D=2^r-1$ with $k(k-1)\mid2D$. Write
$$
 \theta=\frac D{k-1}-\frac{k-1}{k+1}\frac{kD}{4D^2-k}.
$$
The set of mean degrees of non-FC linear $k$-uniform systems has **least upper bound $\theta$**. The mean is calculated on the union of the edges. Every member of that set is strictly less than $\theta$.

In detail, given any positive integer $m$, there is a connected linear minimal FC system with at least $m$ points, mean exactly $\theta$ and all degrees in $\{\lfloor D/r\rfloor,\lceil D/r\rceil\}$. Deleting any one edge gives a non-FC system on the same $n$ points with mean $\theta-k/n$. For the definitions of linearity and Frankl-completeness with extra points see [Section 1](central.md#1-the-threshold-and-the-smallest-examples).

## 1. Build the incidence pattern

Take $k=2h+1$, $D=kh(2u+1)$ and use the [raw positive integer counts](central.md#5-counts-at-the-smallest-possible-scale). Use $N_i$ copies of point type $i$ and $M_c$ copies of edge type $c$. For each pair of types take $C_{ic}$ distinct positions. The [rectangle splitting lemma](../formal/Frankl/QuotaSplit.lean) divides the counts on the point side among its individual points and independently on the edge side among its individual edges. Both assignments use the same positions by a bijection of equally large finite sets in each cell.

We obtain finite nonempty sets $I,U,L$ of positions, points and edge labels, and maps $v:I\to U$, $e:I\to L$. A pair $(v(i),e(i))$ may repeat. The counts in the [local table](central.md#4-local-structure-at-equality) hold at every point and edge with multiplicity. Write $s(x),z(x)$ for the point bits and $j(y),o(y)$ for the edge bits. [Assignment and summation](../formal/Frankl/CellMatching.lean) · [Pattern](../formal/Frankl/CentralMatching.lean)

## 2. Make the system linear

Copy each point and each edge label by
$$
 G=(\mathbb Z/m\mathbb Z)\times(\mathbb Z/3\mathbb Z)^I.
$$
For $i\in I$ let $\delta_i$ denote the corresponding unit vector, and put
$$
 d_i=\big(\mathbf1_{s(v(i))=j(e(i))},\delta_i\big).
$$
At label $(y,g)$ put the actual edge
$$
 E(y,g)=\{(v(i),g+d_i):e(i)=y\}.
$$
All positions of one edge give different points since $i\mapsto d_i$ is injective. Moreover $\delta_i-\delta_l$ for $i\ne l$ determines the ordered pair $(i,l)$ by the locations of $1$ and $-1$. The difference of the copy coordinates of two distinct points on an edge therefore determines their two positions. Either position determines $y$, then its point coordinate determines $g$. Distinct edge labels give distinct sets and no two edges share two points.

Every occurrence $i$ at the old point $x$ gives exactly one edge through $(x,g)$, namely $E(e(i),g-d_i)$. These edges are distinct because their copy coordinates differ. Conversely every incident edge is obtained this way. Thus the two sides retain the full local table, with point and edge bits inherited from the original labels. [Unique differences](../formal/Frankl/LinkCode.lean) · [All margins in the lift](../formal/Frankl/LiftProfile.lean)

## 3. Get a large connected component

A set of points is closed here if every edge meeting it lies inside it. A smallest nonempty closed subset of the support induces a connected component, since a proper nonempty closed subset of the induced system would contradict minimality. Every incident edge survives in it.

Each point has incident edges of both first bits because $0<\ell+(u+1)s+z<a+s$. From a point of first bit $s$ use an edge of first bit $1-s$. This incidence has first offset zero. On the same edge choose a point of first bit $1-s$, possible since $0<h+j<k$. Its first offset is one, so the cyclic coordinate has increased by one. A nonempty closed set therefore meets all $m$ cyclic coordinates and contains at least $m$ points. [Closure](../formal/Frankl/LiftComponent.lean) · [Walk](../formal/Frankl/CyclicComponent.lean) · [Realization](../formal/Frankl/FourRealization.lean)

## 4. Count within a component

Here is a second way to compute the average on each component. Recall $A=h(2u+1)$, $F=(k+1)A$, $a=ku+h$, $\ell=(A-1)/2$, $J=4kA^2-1$. Set
$$
 b=(F+1)(F+h-1),\qquad f=h[2(h+1)(2u+1)-1],\qquad c=-kf-2h(h+1).
$$
For a point of type $(s,z)$ on an edge of type $(j,o)$ assign the number
$$
 b+cs-kz+(f+2hs)j+o .
$$
At that point the sum is
$$
 (a+s)(b+cs-kz)+(f+2hs)[\ell+(u+1)s+z]+\ell+s+(u+s)z=ab+\ell(f+1).
$$
On that edge the sum is
$$
 k(b+fj+o)+(c+2hj)(h+j)-k(h+o)=(h+1)^2J .
$$
The two sums are constant, and
$$
 2[ab+\ell(f+1)]=(h+1)[(h+1)(2u+1)J-2hA].
$$
Their ratio is $\theta/k$. Double counting gives mean $\theta$ on any component. [Charge identities and summation](../formal/Frankl/EqualIncidence.lean)

## 5. Deletion and the supremum

The [eigenvector calculation](central.md#4-local-structure-at-equality) and the [minimality criterion](critical.md#1-classification-at-equality) now apply. Each point belongs to at least two edges, so deleting any one preserves the entire support. The remaining system is non-FC. [Formal deletion argument](../formal/Frankl/RealizedCritical.lean)

For every $t<\theta$ take $m>k/(\theta-t)$. The deletion has mean $\theta-k/n>t$. On the other side the [sufficient bound](../formal/Frankl/CentralArithmetic.lean) rules out every non-FC mean at or above $\theta$. This proves the supremum claim, [including the evaluations at seven and nineteen](../formal/Frankl/ExactAverage.lean). The existence construction uses large finite groups and requires no choice of random matching with special expansion or connectivity properties.
