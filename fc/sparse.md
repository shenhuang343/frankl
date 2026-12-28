# Frankl-complete systems with no small complete subfamily

**AI research draft without independent human peer review.** [Face criterion](README.md) · [中文](sparse-zh.md) · [Verification](verification.md#sparse-systems)

Call a set system *linear* when two distinct members meet in at most one point. Call it FC on its support if every finite union-closed extension has a point of this support in at least half the rows. New points are allowed. We consider systems of distinct $k$-sets.

**Theorem.** Fix $k\ge4$, write $r=k-1$, $D=2^r-1$ and $d=\lceil D/r\rceil$. There is a constant $\gamma_k>0$ such that for every sufficiently large $N$ there is a linear $k$-partite $d$-regular system with $kN$ points and $dN$ edges that is FC, although **every** nonempty subsystem of at most $\gamma_k dN$ edges fails even the restricted weight inequalities of Morris.

Consequently inclusion-minimal FC systems have unbounded size for each fixed $k\ge4$, even among linear systems of maximum degree at most $d$. The degree $d$ is the smallest possible for an FC $k$-uniform system, allowing arbitrary intersections. For triples, the classification by [Long](https://hexagonmath.org/pdf/2612.06648v2) bounds the size of a minimal FC system by five generators. The term minimal here means under deleting generators. These are statements about forcing abundance on the original support in all extensions, and leave Frankl's conjecture open.

The exact regular threshold for linear systems is due to [Long, Section 4](https://hexagonmath.org/pdf/2612.01186v1#page=3). We prove what we need and give a necessary inequality allowing arbitrary overlaps.

## 1. A bound on the contributions of overlapping sets

Let $q\ge0$ be nonzero on $V=\bigcup P$ and suppose that $Qq\ge0$, where $Q$ is the matrix of [restricted tests](uniform.md). For a fixed mark $i$ let $S=V\setminus\{i\}$ and let $E$ consist of all subsets of $S$ meeting every set $A\setminus\{i\}$ for $i\in A\in P$. The score formula in [Section 2 of the face criterion](README.md#2-the-networks-and-their-cuts) gives
$$
 q_i\le\sum_{j\ne i}q_j\,\frac{b_j(E)}{|E|},\qquad
 b_j(E)=2|\{X\in E:j\in X\}|-|E|.
$$
Each $A$ here has size at least two, so $S\in E$.

Fix $j\ne i$. First impose the conditions of meeting those sets that omit $j$. The resulting increasing family has zero $j$-balance. Now add the remaining conditions one at a time. Suppose that $W$ is the next required set, $j\in W$, and $|W|=t$. Let $m$ be the size before the step, $b$ the current $j$-balance, and $z$ the number of sets discarded. We have
$$
 0\le b,\qquad 2^t z\le m-b .
$$
Indeed each set discarded avoids $W$. Adding any subset of $W\setminus\{j\}$ gives a set of the previous family omitting $j$. These $2^{t-1}z$ sets are distinct, and there are $(m-b)/2$ sets omitting $j$. The first inequality follows by adjoining $j$.

Put $u=b/m$ and $\rho=1/(2^t-1)$. The new bias satisfies
$$
 \frac{b+z}{m-z}\le\frac{u+\rho}{1+\rho u}\le u+\rho.
$$
This proves, even for nonuniform systems without singletons,
$$
 q_i\le\sum_{A\ni i}\frac{q(A\setminus\{i\})}{2^{|A|-1}-1},
 \qquad q(T)=\sum_{j\in T}q_j . \tag{1}
$$
For an FC system the same weight vector can also use arbitrary nonempty $W_A\subseteq A\setminus\{i\}$ in place of each $A\setminus\{i\}$ on the right. Indeed requiring the smaller sets to be hit produces an increasing subevent of $E$, to which the full face criterion applies. Repeated sets may be imposed repeatedly. This proves necessity of Long's local inequalities without the linearity restriction. His sufficiency proof for linear systems uses disjointness.

In the uniform case, a coordinate of maximum weight shows $\Delta r\ge D$, where $\Delta$ is the maximum degree. Multiplying (1) by $Dq_i$ and summing yields
$$
 D\sum_i q_i^2\le \sum_{A\in P}
 \left(q(A)^2-\sum_{i\in A}q_i^2\right). \tag{2}
$$

## 2. Expansion excludes a common weight

Suppose $\Delta\le d$ and every nonempty subsystem $J$ satisfies
$$
 \left|\bigcup J\right|\ge(r-\delta)|J|,\qquad\delta=1/40. \tag{3}
$$
We show that (2) is impossible for any nonzero $q\ge0$.

Choose one maximum-weight point $a(A)$ in each edge. Write
$$
 T=\sum_i q_i^2,\qquad
 L=\sum_{A\in P}\sum_{j\in A\setminus\{a(A)\}}q_j^2.
$$
Then $L\le T/(1-\delta)$. To prove this take a level set $U=\{j:q_j^2\ge h\}$ and the edges $J$ meeting $U$ at least twice. The number of counted terms at this height is
$$
 l=\sum_{A\in J}(|A\cap U|-1).
$$
We have $|J|\le l$. Repetitions inside $U$ are at most all repetitions, giving
$$
 l\le |U|+k|J|-\left|\bigcup J\right|-|J|
 \le |U|+\delta |J|\le |U|+\delta l.
$$
Integrating over positive heights proves the claim. This uses only finitely many levels.

In an edge with maximum coordinate $x$ and remaining entries $y_j$, the sum of the ordered cross products is bounded by
$$
 2x\sum_j y_j+\sum_{j\ne l}y_j y_l
 \le \frac{2r}{5}x^2+\left(r-1+\frac52\right)\sum_j y_j^2 .
$$
Use $2xy\le (2/5)x^2+(5/2)y^2$ and $2y_j y_l\le y_j^2+y_l^2$. Summing and using $\sum_A q_{a(A)}^2\le dT-L$ bounds the right side of (2) by
$$
 \left(\frac{2r d}{5}+\left(\frac{3r}{5}+\frac32\right)\frac{40}{39}\right)T . \tag{4}
$$
For $r=3,d=3$ this coefficient is $454/65<7$. For $r\ge4$, use $rd\le D+r-1$ and $D\ge 3r+3$, the latter by induction. Substitution gives a coefficient strictly below $D$. This contradicts (2).

## 3. Why the entire system is FC

For a $d$-regular linear system give every point weight one. In each link the $d$ sets of size $r$ are pairwise disjoint. In each block the allowed points of the local cube are the nonempty subsets. Every nonempty increasing subfamily of this event has at least $r$ incoming edges and at most $D$ vertices.

For the edge assertion, any proper nonempty subset of an $r$-cube has at least $r$ boundary edges. This follows by induction from $r=1$. If both sections are nontrivial their boundaries supply $2(r-1)\ge r$ edges. If just one is nontrivial, use its $r-1$ edges and at least one crossing. Two different constant sections give $2^{r-1}\ge r$. For increasing sets all boundary edges enter.

For any increasing subevent of the full link event, slice in each block with all other coordinates fixed. Summing the block bounds gives incoming capacity at least $dr/D$ times its size. Since $dr\ge D$ the [face criterion](README.md) proves FC. This is the regular sufficiency argument expressed in terms of cuts.

## 4. Existence with expansion on all small subsystems

Take $k$ classes of $N$ distinct points. Each of $d$ layers contains $N$ labelled edges. In each layer and each class use an independent uniform bijection from the $N$ edge labels to its points. Each edge takes one point from each class. Every point has degree $d$ counting the edge labels.

**Linearity has probability bounded below.** Reveal the layers successively and within a layer reveal its bijections one class at a time. Conditional on no previous pair repetition, a bijection must avoid at most $C=(d-1)(k-1)$ forbidden positions in each row and column. Indeed a label has chosen at most $k-1$ points, each paired in earlier layers with at most $d-1$ forbidden images. Conversely a candidate image has at most $d-1$ previous partners in each earlier class of this layer, each partner already assigned to just one label.

Here is an elementary uniform bound. Let $a_b$ count permutations with exactly $b$ forbidden assignments. The expected number is at most $C$, so at least half have at most $2C$ violations. For $1\le b\le2C$ fix a bad position and swap its image with a good position so both become good. There are at least $N-b-2C$ choices of the partner. In reverse, specifying the bad position and its forbidden image specifies the partner, giving at most $NC$ choices. Thus for $N\ge8C$,
$$
 b(N/2)a_b\le NC a_{b-1}.
$$
Summing the resulting estimates gives $a_0/N!\ge e^{-2C}/2$. There are $kd$ reveals, so the probability of linearity is at least $(e^{-2C}/2)^{kd}>0$, uniformly in $N$. No repeated edges are then possible.

**Small nonexpanding subsystems have probability tending to zero.** Fix $\ell$ labels among the $dN$ and a set of $t=\lfloor(r-\delta)\ell\rfloor$ points, with $t_j$ in class $j$. In a given layer with $a$ of the chosen labels, the probability all $a$ images in class $j$ belong to that set is at most $(t_j/N)^a$ by sampling without replacement. Multiplying over layers and classes and applying the arithmetic-geometric mean inequality gives $(t/(kN))^{k\ell}$. The probability any such choice occurs is at most
$$
 \binom{dN}{\ell}\binom{kN}t
 \left(\frac{t}{kN}\right)^{k\ell}
 \le \left[e^k d\,(\ell/N)^\delta\right]^\ell
 \qquad(1\le\ell\le N).
$$
Indeed use $\binom ab\le(ea/b)^b$, $t\le r\ell$ and $k\ell-t\ge(1+\delta)\ell$.

Choose $\gamma_k=(2e^k d)^{-1/\delta}/d$. For $\ell\le\gamma_k dN$ the bracket is at most $1/2$. For each fixed $\ell$ it tends to zero. The sum over that range therefore tends to zero, by a geometric tail bound. For large $N$ some realization is linear and satisfies (3) on every subsystem in the range. Sections 2 and 3 now give the theorem. Taking an inclusion-minimal FC subsystem proves the asserted unboundedness.
