# The dyadic values in Ellis's subcube stability problem

[Preprint · Hexagon 2612.10844v1](https://hexagonmath.org/2612.10844v1)

**AI research draft without independent human peer review.** [中文证明](proof-zh.md) · [Lean theorem](../formal/Frankl/DyadicWitness.lean) · [Verification and statement audit](verification.md)

This note proves the formula in [David Ellis, *Almost isoperimetric subsets of the discrete cube*, Conjecture 11](https://arxiv.org/pdf/1310.8179#page=17). The question arose here while estimating the distance of a downset to a cube in a [low-average case of Frankl's conjecture](../average/gap.md). The proofs below work for arbitrary subsets of the cube. They leave the general union-closed sets conjecture open.

## 1. Problem and results

Let $A\subseteq\{0,1\}^n$ be nonempty, $m=|A|$, and let $e(A)$ be the number of unordered edges internal to $A$. Two vertices form an edge if they differ in exactly one coordinate. Write $\partial A$ for the edges with exactly one endpoint in $A$. All logarithms are binary. Put
$$
 E(A)=|\partial A|-m\log(2^n/m)=m\log m-2e(A).
$$
A subcube $C$ fixes any collection of coordinates to any specified values, with the rest free. Write $D(A,C)=|A\triangle C|$. In the definition below $n$ varies and $m$ must be a power of two.
$$
 f(\delta)=\inf\left\{\frac{E(A)}m:
   D(A,C)\ge\delta m\ \text{for every subcube }C\right\}.
$$

**Theorem 1.** For each positive integer $j$,
$$
 f(2^{-j})=j\,2^{-j}.
$$
The infimum is attained in dimension $j+2$. The qualification $j>0$ specifies the nonempty range. At $\delta=1$ a singleton in $A$ already has distance $m-1$.

Ellis proves the formula for all sufficiently large $j$ and gives the attaining construction in Remark 4. Our lower bound uses the following two estimates.

* **Theorem 2.** For every nonempty $A$, without the power-of-two condition, some subcube satisfies
  $$
  (3\log 3-4)D(A,C)\le E(A).
  \tag{1}
  $$
  The coefficient is optimal. A square with one vertex missing has $m=3$, two internal edges and minimum distance one.
* **Theorem 3.** If $m=2^d$ and $E(A)<m/2$, some $d$-dimensional subcube $C$ satisfies $3D(A,C)<2m$. In fact such a cube has $D(A,C)\le E(A)$ by Section 5.

Theorem 2 is a global linear estimate using subcubes of arbitrary sizes. For comparison see Ellis's Theorems 7–9 on small excess and [Ellis, Keller and Lifshitz, Theorem 1.5](https://arxiv.org/abs/1612.06680) on approximation by a lexicographic segment of prescribed size. The constant and the allowed approximants matter here.

## 2. Distance under a split

Put $D_*(A)=\min_C D(A,C)$ and $\gamma=3\log 3-4$. We have $3/4\le\gamma\le1$ since $3^{12}>2^{19}$ and $3^3<2^5$.

Split along a coordinate and remove that coordinate on both faces, obtaining $P,Q$ with $a=|P|\ge b=|Q|$ and $k=|P\cap Q|$. An empty face can be discarded, so suppose $b>0$. A best subcube on the first face costs $D_*(P)+b$ for the full family. The second face gives $D_*(Q)+a$. Alternatively duplicate either best subcube on both faces. By the triangle inequality the costs are at most
$$
 2D_*(P)+D(P,Q),\qquad 2D_*(Q)+D(P,Q).
$$
Taking the average of these last two bounds and comparing with the first two gives
$$
 D_*(A)\le D_*(P)+D_*(Q)+\min\{a,b,a+b-2k\}. \tag{2}
$$
The edge excess increases by
$$
 E(A)-E(P)-E(Q)=m h_2(b/m)-2k,
$$
where $h_2$ is binary entropy. Concavity on the intervals cut out by $0,1/3,1/2$ gives
$$
 h_2(p)-2p\ge\gamma\min(p,1-2p)\qquad (0\le p\le1/2).
$$
There is equality at all three endpoints. Thus the increase is at least
$$
 \gamma\min(b,a-b)+2(b-k)\ge\gamma\min(a,b,a+b-2k).
$$
Together with (2) and the zero-dimensional case this proves Theorem 2. The proof allows the two faces to be incomparable. See [StabilityRate](../formal/Frankl/StabilityRate.lean) and [CubeStability](../formal/Frankl/CubeStability.lean).

## 3. Binary edge counts

Let $F(k)$ count all ones in the binary expansions of $0,\ldots,k-1$. Any $k$ vertices induce at most $F(k)$ edges. Indeed
$$
 F(a)+F(b)+\min(a,b)\le F(a+b)
$$
by the [binary profile inequality](../formal/Frankl/Profile.lean), and at a split there are at most $\min(a,b)$ cross edges. For a proof of the profile inequality one can split the two initial segments by parity, as in the [earlier audit](../audit/density-zh.md). The initial segment itself attains the bound.

For $N=2^r$ write $\Phi_N(k)=rk-2F(k)$, defined even for $k>N$. Reversing a binary segment and splitting off its leading bit give
$$
 \Phi_N(N-k)=\Phi_N(k),\qquad
 \Phi_N(N+k)=\Phi_N(k)-2k\qquad (0\le k\le N).
$$
Also $\Phi_N(k)=k+\Phi_{N/2}(k)$ when $r\ge1$. We use
$$
 \Phi_N(k)\ge
 \begin{cases}
  k & 3k\le2N,\\
  2k & 3k\le N,\\
  3k & 6k\le N .
 \end{cases} \tag{3}
$$
Each line applies on its indicated range. To verify the first two together, first note that $\Phi_N(k)\ge0$ for $k\le N$ by the edge bound in the full cube. For $k\le N/2$, the recursion gives the first line. The second line follows from the first at size $N/2$. If $N/2<k\le 2N/3$, put $t=k-N/2\le N/6$. Then $\Phi_N(k)=k+\Phi_{N/2}(t)-2t\ge k$ by the second line at size $N/2$. This is a simultaneous induction from $N=1$. One more recursion gives the third line.

Two consequences are useful.
$$
 \begin{aligned}
 \Phi_N(k)&\ge N/2 &&(N/6\le k\le2N/3),\\
 \Phi_N(k)&\ge\min(4k,N/4+k)&&(0\le k\le N/4).
 \end{aligned}\tag{4}
$$
For the first, split at $N/4,N/3,N/2$. On the first piece use $k+\Phi_{N/2}(N/2-k)\ge N/2$. On the second use $2k$, on the third $N-k$, on the fourth $k$. For the second, use $2k+\Phi_{N/4}(k)$ and apply (3) either to $k\le N/12$ or to $N/4-k$ by reflection. When the smaller cube sizes do not exist, the assertions follow by direct inspection for $N=1,2$. See [StopProfile](../formal/Frankl/StopProfile.lean) and [HalfProfile](../formal/Frankl/HalfProfile.lean).

## 4. A subcube with half the target size

Suppose now $m=2^d$ and $E(A)<m/2$. By (1) we have a subcube $C$ with $3D(A,C)<2m$. Since $\big||C|-m\big|\le D(A,C)$ and both cardinalities are powers of two, $|C|=m$ or $m/2$. Only the latter needs work.

Let $N=|C|=m/2=2^r$, so $r=d-1$. Write $t=|C\setminus A|$. Thus $|A\setminus C|=N+t$ and $D(A,C)=N+2t$, giving $6t<N$. Assume, towards a contradiction, that every enlargement of $C$ by freeing one fixed coordinate contains at most $3N/2$ vertices of $A$.

Each vertex outside $C$ has at most one neighbour in $C$. A **deviation** at a fixed coordinate means a bit different from its prescribed value in $C$.

**Case 1.** Every fixed coordinate has at most $N/2$ deviations in $A$. Order the fixed coordinates arbitrarily. Partition $A\setminus C$ by the first deviation. A part of size $b$ has at most $F(b)\le(r-1)b/2$ internal edges by (3). Charge each edge between different parts to its endpoint with the earlier first deviation, treating $C$ as last. A charged edge must correct that first bit, so each outside vertex receives at most one charge. Hence
$$
 2e(A)\le 2F(N-t)+(r+1)(N+t).
$$
Substitute $2F(N-t)=r(N-t)-\Phi_N(t)$. This gives $E(A)\ge N-t+\Phi_N(t)\ge N$, a contradiction.

**Case 2.** A fixed coordinate has $u>N/2$ deviations. Split at that coordinate and let $v=N+t-u$ count the other outside vertices. There are $k$ edges joining the two faces. Then
$$
 k\le u,\qquad k\le v+N/2+t. \tag{5}
$$
Indeed at most $v$ links land outside $C$ on the matching face. Every other link uses a deviating vertex in the enlargement at this coordinate. Since $N-t$ vertices are already in $A\cap C$, at most $3N/2-(N-t)$ such vertices are available. Counting the two faces separately gives
$$
 2e(A)\le2F(N-t)+2F(v)+2v+2F(u)+2k.
$$
Thus $E(A)\ge N$ follows if
$$
 2v+2k\le N+\Phi_N(t)+\Phi_N(u)+\Phi_N(v). \tag{6}
$$

Here are the details of this last comparison. We have $v\le2N/3$, $u\le7N/6$ and $\Phi_N(t)\ge3t$. For $N/2\le u\le N$, reflection and (4) give
$$
 \Phi_N(u)\ge\min\{4(v-t),\,N/4+v-t,\,N/2\}.
$$
For $u>N$, use $\Phi_N(u)=\Phi_N(u-N)-2(u-N)\ge0$ by (3).

* If $v\le N/6$, then $\Phi_N(v)\ge3v$ and $\Phi_N(u)\ge v-t$. Use the second bound in (5).
* If $N/6\le v\le N/4$, then $\Phi_N(v)\ge N/2$ and $\Phi_N(u)\ge4v-N/2-t$. Each of the three terms in the minimum dominates this expression by $6t\le N$ and $4v\le N$. Use the second bound in (5).
* If $N/4\le v\le2N/3$, then $\Phi_N(v)\ge N/2$ and $\Phi_N(u)\ge N/2-t$. Use $k\le u=N+t-v$.

This proves (6) in all cases. Therefore some enlargement of $C$ contains more than $3N/2$ vertices of $A$. Its size is $m$ and its distance from $A$ is less than $N=m/2$. This proves Theorem 3. See [CubeOutside](../formal/Frankl/CubeOutside.lean), [HalfCube](../formal/Frankl/HalfCube.lean) and [DyadicCube](../formal/Frankl/DyadicCube.lean).

## 5. The equal-size estimate

It suffices to impose the distance hypothesis on subcubes of size $m$. Since $j/2^j\le1/2$, we may assume $E(A)<m/2$. By Theorem 3 take a size-$m$ subcube $C$ with $3D(A,C)<2m$. Put $q=|C\setminus A|=|A\setminus C|$. Thus $3q<m$ and $2q\ge m/2^j$. Again each outside vertex has at most one link to $C$, giving
$$
 e(A)\le F(m-q)+F(q)+q,\qquad
 E(A)\ge 2\Phi_m(q)-2q\ge 2q. \tag{7}
$$
The final step uses (3) and proves the distance assertion in Theorem 3.

For completeness put $x=2q/m$. Since $2F(q)\le q\log q$, (7) gives $E(A)/m\ge x\log(1/x)$, the same-size estimate used in [Ellis's Theorem 9](https://arxiv.org/pdf/1310.8179#page=16). Now $2^{-j}\le x<1/2$. The function $x\log(1/x)$ is concave, with endpoint values $j/2^j$ and $1/2$. This proves the lower bound.

The [Lean argument](../formal/Frankl/HalfCube.lean) uses only integers in this last comparison. For $3q\le m$ and $2^{j+1}q\ge m$, prove $2\Phi_m(q)-2q\ge jm/2^j$ by induction on $d$. If $6q\ge m$, combine $\Phi_m(q)\ge2q$ with $\Phi_m(q)\ge m/2$ to obtain the stronger lower bound $m/2$. Otherwise $j\ge2$ and one can apply induction to $m/2,j-1$ with the same $q$. The increase on doubling the cube is $2q\ge m/2^j$. At $m=1$ the hypotheses are inconsistent.

## 6. Attainment

Take $d=j+1$, $n=d+1$ and identify vertices with subsets. In the subcube of all subsets of $[d]$, remove the single vertex $[d]$ and add $\{d+1\}$. This is a singleton exchange of the type in [Ellis, Remark 4](https://arxiv.org/pdf/1310.8179#page=16). It loses $d$ internal edges and gains one, so $E(A)=2j$ for $m=2^{j+1}$. Its distance to the original cube is two. Another cube of size $m$ has intersection at most $m/2$ with the original cube and thus distance at least $m-2\ge2$ from $A$. A different size alone forces distance at least $m/2\ge2$. This proves Theorem 1.

In particular monotonicity gives $f(\delta)=1/2$ on $[1/4,1/2]$. The present formula does not determine $f$ above $1/2$.

## Sources and checks

* D. Ellis, [*Almost Isoperimetric Subsets of the Discrete Cube*](https://doi.org/10.1017/S0963548311000083), Combinatorics, Probability and Computing **20** (2011), 363–380. Numbering follows [arXiv:1310.8179](https://arxiv.org/abs/1310.8179).
* D. Ellis, N. Keller and N. Lifshitz, [*On the Structure of Subsets of the Discrete Cube with Small Edge Boundary*](https://arxiv.org/abs/1612.06680), Discrete Analysis **2018**:9, 29 pp.

The proof of the lower bound and the equality construction are formalized in Lean, including the boundary conversion and the infimum over all finite dimensions. The [audit](verification.md) explains the representation of subcubes and the independent finite checks.
