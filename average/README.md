# A relative form of the average set size bound

**AI research draft without independent human peer review.** [中文证明](relative-zh.md) · [Verification](verification.md) · [Lean theorem](../formal/Frankl/RelativeSize.lean)

[The 15/8 mean size criterion](weighted.md) · [中文](weighted-zh.md) · [Lean theorem](../formal/Frankl/FifteenEighths.lean) · [Verification](verification.md#fifteen-eighths) · [Hexagon 2612.11168v1](https://hexagonmath.org/2612.11168v1)

[The exact internal mean gap](refinement.md) · [中文](refinement-zh.md) · [Stability and limiting densities](concentration.md) · [中文](concentration-zh.md) · [Verification](verification.md#refinement) · [Hexagon 2612.11167v1](https://hexagonmath.org/2612.11167v1)

[The 11/6 mean size criterion](adjacent.md) · [中文](adjacent-zh.md) · [Lean implication](../formal/Frankl/ElevenSixths.lean) · [Verification](verification.md#eleven-sixths)

[The 9/5 mean size criterion](signed.md) · [中文](signed-zh.md) · [Lean implication](../formal/Frankl/NineFifths.lean) · [Verification](verification.md#nine-fifths)

[Limiting densities and intervals of sharp constants](spectrum.md) · [中文](spectrum-zh.md) · [Lean classification](../formal/Frankl/FourLimits.lean) · [Verification](verification.md#limiting-densities)

[Sharp constants at a sequence of densities](profile.md) · [中文](profile-zh.md) · [Down to one fifth](endpoint.md) · [Verification](verification.md#sharp-densities)

[The 7/4 mean size criterion](quarter.md) · [中文](quarter-zh.md) · [Small families and equality](triples.md) · [Verification](verification.md#seven-quarters)

[The exact six-row minimum and the 1.71 criterion](sharp.md) · [中文](sharp-zh.md) · [Certificate and Lean coverage](verification.md#the-six-row-minimum)

[The largest increasing subfamily](inside.md) · [中文](inside-zh.md) · [A six-row limit on the method](inside.md#4-a-separate-obstruction-at-six-rows)

**Follow-up.** The [8/5 criterion](levels.md) uses the original or augmented row count. [Lean proof](../formal/Frankl/MeanCriterion.lean) · [71/47 result](truncation.md) · [Earlier steps](gap.md) · [Gap above one](cone.md) · [53/48 bound](lines.md) · [Generator classes](classes.md) · [Minimum shadow](minimum.md)

Let $P,Q\subseteq 2^V$ be nonempty with $V$ finite. Assume $P$ is union-closed and
$$
 X\in P,\quad Y\in Q \quad\Longrightarrow\quad X\cup Y\in P.
$$
We call this stability under unions with $Q$. There is no closure or containment requirement on $Q$. Write $e=|P|$, $q=|Q|$, $w(P)=\sum_{X\in P}|X|$. All logarithms in this note are base two. Let $F(e)$ be the total number of ones in the binary expansions of $0,\ldots,e-1$.

**Theorem.**
$$
 \frac{w(P)}{e}\ \ge\ \log q-\frac{F(e)}e
 \ \ge\ \log q-\tfrac12\log e. \tag{1}
$$
Equality between the two ends of (1) holds precisely for
$$
 P=\{X:C\subseteq X\subseteq B\},\qquad Q=2^B
 \qquad (C\subseteq B\subseteq V).
$$
For every integer $r\ge0$ there is also an integer bound
$$
 q\,(w(P)+F(e))\ \ge\ e\big((r+1)q-2^r\big). \tag{2}
$$
One best choice is $r=\lceil\log q\rceil$. Indeed the increase on passing from $r$ to $r+1$ in the parentheses is $q-2^r$. In particular (2) gives the first inequality in (1) at powers of two. Between successive powers the resulting bound can be stronger.

Taking $Q=P$ gives Reimer's average set size theorem. In a larger union-closed family $Q$, every nonempty upper subfamily $P$ satisfies the hypotheses. Here upper means that any member of $Q$ containing a member of $P$ also belongs to $P$. For example one may take all rows of size at least a given threshold. Another choice uses [a fixed exterior part](#4-two-applications).

## 1. Size of a family of unions

For arbitrary $A,B\subseteq 2^V$ put
$$
 A\vee B=\{X\cup Y:X\in A,\ Y\in B\},\qquad
 \uparrow B=\{Z\subseteq V:\exists Y\in B,\ Y\subseteq Z\}.
$$
If $C\supseteq A\vee B$ and $n=|V|$, then
$$
 2^n|C|\ \ge\ |A|\,|\uparrow B|. \tag{3}
$$

For the proof the empty ground is immediate. Split each family into its two faces at one point, erasing that point on the upper face. On the remaining ground we have
$$
 \begin{aligned}
 (A_0\cap A_1)\vee B_0&\subseteq C_0\cap C_1,\\
 (A_0\cup A_1)\vee (B_0\cup B_1)&\subseteq C_0\cup C_1 .
 \end{aligned}
$$
Write $a,b$ for the sizes of the intersection and union on the left involving $A$, and $u,v$ for the sizes of $\uparrow B_0$ and $\uparrow(B_0\cup B_1)$. The latter two are the faces of $\uparrow B$. Adding the induction inequalities gives
$$
 2^{n-1}|C|\ge au+bv\ge \tfrac12(a+b)(u+v)
$$
since $(b-a)(v-u)\ge0$. This proves (3), including for empty inputs. Applying it to $A=Q,B=C=P$ yields
$$
 |\uparrow P|\le 2^n e/q. \tag{4}
$$
See [UnionImage.product](../formal/Frankl/UnionImage.lean).

## 2. Rising intervals

We use the rising map of Reimer. Rodaro studies its restriction to ideals and localized averages in [Theorem 1, Corollary 1, Proposition 2 and Section 5.2](https://arxiv.org/pdf/1208.5371v2). In particular his Theorem 3 uses the size of an upward closure in the interval estimate. Here we control that size by (4) and keep the exact binary edge count.

Start the current family at $P$. Visit each point once in any order. At $i$ replace $X$ by $X\cup\{i\}$ exactly when this set is absent from the current family. Perform the step simultaneously. Two distinct rows cannot collide because a moved row goes to a previously unoccupied position. Write $f(X)$ for the final position of the original row $X$.

The following properties give the interval argument directly.

* After the step at $i$ one can add $i$ to any row and stay in the family. An earlier such property at $j$ persists. A row moved at $i$ has the required extension by applying the step to its old $j$-extension. For a row retained at $i$, both the row and its $i$-extension had $j$-extensions, so its $j$-extension is retained too.
* At every stage taking a union with any **original** row of $P$ maps the current family into itself. This holds initially. For a moved row use the $i$-extension of the old union. For a retained row both the union and its $i$-extension were present.
* If $Y\in P$ and $Y\subseteq f(X)$, then $Y\subseteq X$. Indeed, if a move at $i$ first made the containment true, adjoining $Y$ to the row just before the move would give its absent $i$-extension.

Thus $f(P)$ is upward-closed. The intervals $[X,f(X)]$ are pairwise disjoint, as an intersection for $X,Y$ implies both $X\subseteq Y$ and $Y\subseteq X$. They lie in $\uparrow P$. Put $\ell_X=|f(X)\setminus X|$ and $H=\{V\setminus f(X):X\in P\}$. We have
$$
 \sum_{X\in P}2^{\ell_X}\le |\uparrow P|\le 2^ne/q,\qquad
 w(P)=ne-w(H)-\sum_{X\in P}\ell_X. \tag{5}
$$

The downset $H$ has $e$ rows. Its total size is its number of internal cube edges, at most $F(e)$ by the binary edge bound. For completeness, the [two-face inequality](../formal/Frankl/Profile.lean) $F(a)+F(b)+\min(a,b)\le F(a+b)$ gives this by induction. The faces of a downset are nested, so the number of edges between them is the smaller size. See [IsIdeal.total_size](../formal/Frankl/Fibre.lean) and the [formal rising proof](../formal/Frankl/Rising.lean).

## 3. Rounding and equality

By Jensen in (5), $\sum_X\ell_X\le e(n-\log q)$. This gives the first part of (1). For (2) use the integer inequality
$$
 (k+1)2^n\le n\,2^n+2^k
$$
at $k=r+\ell_X$. For $k<n$ it is immediate, and otherwise it follows from $1+d\le2^d$ for integers $d=k-n\ge0$. Sum over the rows and apply (5).

For the second part of (1), $2^{2F(e)}\le e^e$ with $0^0=1$. Split the numbers below $e$ into evens and odds. The recurrences are
$$
 F(2k)=2F(k)+k,\qquad F(2k+1)=F(k)+F(k+1)+k.
$$
In the even case the result follows by squaring the inequality at $k$ and multiplying by $2^{2k}$. For $2k+1>1$ the induction bounds the left side by
$$
 (4k(k+1))^k(k+1)<(2k+1)^{2k+1}.
$$
The base cases are zero and one. In particular equality at positive $e$ requires a power of two.

For equality in (1), $w(H)=\tfrac12e\log e$. Every downset attaining this equality is a cube $2^D$. To see this, split at any used coordinate. Let $p$ be the upper face fraction. The two face bounds leave a deficit of at least $e(h_2(p)/2-p)$, where $h_2$ is binary entropy in bits. Strict concavity on $[0,1/2]$ gives $p=1/2$, since $p>0$. Thus the nested faces coincide and attain equality too. Induction proves the claim.

Every $f(X)$ now contains $V\setminus D$. If $X\cap D\subseteq Y\cap D$, then $X\subseteq f(Y)$ and hence $X\subseteq Y$. Thus projection onto $D$ is injective on $P$, and is surjective by cardinality. The images $X\cap D$ and $f(X)\cap D$ both run through $2^D$. By inclusion they agree row by row. Equality in Jensen requires all $\ell_X$ equal, so $|X\setminus D|$ is constant. Comparing with the row having empty projection shows that $X\setminus D$ is a fixed set $C$. Therefore $P=[C,B]$ with $B=C\cup D$. Stability forces every member of $Q$ to lie in $B$, and equality in (1) forces $q=2^{|B|}$. Conversely these intervals and cubes give equality.

## 4. Two applications

**Fixed exterior.** For a union-closed family $\mathcal A$, choose $S$ and an exterior trace $Z$ that occurs. Define
$$
 P=\{X\cap S:X\in\mathcal A,\ X\setminus S=Z\},\quad
 Q=\{X\cap S:X\in\mathcal A,\ X\setminus S\subseteq Z\}.
$$
Both are sets of distinct traces. Joining a row of the first type with one of the second type preserves the exterior $Z$. Thus (1) applies and counts all the distinct inside traces over the smaller exteriors as well.

**Projection edges.** Take $Q$ to be the rows avoiding $i$ and $P$ those $X\in Q$ for which $X\cup\{i\}$ is also present. Stability follows by adjoining a row of $Q$ to both endpoints. In a globally minimum strict counterexample, the [731-member argument](../rows/band.md) gives $q\ge366$. With $r=9$ in (2),
$$
 J=w(P)\ge 10e-F(e)-\lfloor512e/366\rfloor .
$$
In particular, **fifteen complete edges have base sizes summing to at least 102**.

For a fifteen-column minimum, project away $i$. If the [minimum-shadow ordering](../rows/orders.md#1-a-projection-and-its-score) runs to completion, its signed score satisfies $8T\le5149$. The bias on any remaining column $j$ is at least $1-e+2d_j$, with $d_j$ the number of bases containing $j$. These lower bounds have sum $14(1-e)+2J$ and each is at most $1+e$. Use the nonnegative coefficients in that score, applying the three discounts to these lower bounds. This gives
$$
 8T\ge8(m-e)+112(1-e)+16J-13(1+e)
       \ge8\cdot731+99-133e+16J .
$$
This exceeds 5149 throughout $5\le e\le26$. Thus **through 26 edges, the projection must stop before completing its ordering**. The [fifteen-edge theorem](../rows/orders.md) already excludes $e<15$. The argument here leaves the stops at $15\le e\le26$ unresolved.

## 5. Sources and verification

* D. Reimer, *An Average Set Size Theorem*, Combinatorics, Probability and Computing **12** (2003), 89–93.
* E. Rodaro, [*Union-Closed vs Upward-Closed Families of Finite Sets*](https://arxiv.org/abs/1208.5371v2), especially Sections 3 and 5.2.

[Lean](../formal/Frankl/RelativeRows.lean) covers the union image inequality, the interval construction, (1) and (2), the upper subfamily and fibre applications, and the integer comparisons for the projection. The equality characterization is a written proof. The numerical inputs on minimum counterexamples and signed ordering also use the earlier written proofs and certificates. [Supplementary tests](verification.md) check small examples independently. Frankl's conjecture remains open.
