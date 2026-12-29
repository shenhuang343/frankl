# Short choices in a quadruple and bounds for four uniformities

**AI research draft without independent human peer review.** [中文](quad-zh.md) · [Lean interval](../formal/Frankl/NewSmall.lean) · [Exact calculation](check_quads.txt) · [Scope](verification.md#small-uniformities)

## 1. Results

Write $n$ for the size of the union of a nonempty family of $m$ distinct $k$-sets. These sets are called edges. A family is linear if two different edges share at most one point. It is Frankl-complete (FC) if every finite union-closed family containing its edges has a point of their union occurring in at least half its members. Additional points are allowed. Failure of FC leaves open the possibility of abundance on one of those points.

Let $\tau_k$ be the supremum of $km/n$ for non-FC linear families. The following intervals **include both endpoints** as bounds on the supremum. Every non-FC family under consideration has average degree strictly below the right endpoint. The lower endpoints are realized by non-FC families.

| $k$ | Lower | Sufficient average | Width rounded up |
|---:|---:|---:|---:|
| 4 | $496/219$ | $41582595066/18359860091$ | 0.00002430215145 |
| 5 | $7400/1999$ | $8563856063095/2313397814353$ | 0.00000096095401 |
| 6 | $157578/25499$ | $355523420572767/57530186186254$ | 0.00000001522020 |
| 8 | $552256/30449$ | $111957308295166743/6172840277277527$ | 0.00000000059245 |

In particular, **$419n\le740m$ suffices for linear quadruples**. The corresponding average is $419/185$. The exact seven-uniform result is [here](central.md). For comparison [Long, Theorem 2](https://hexagonmath.org/pdf/2612.01186v1#page=2) gives $(2^{k-1}-1)/(k-1)$ for linear families and treats fractional pair packings.

## 2. A choice made before setting the test weights

Use [Lemma 2 and formulas (2)–(3) of the four-weight argument](central.md#2-four-weights), with $D=2^{k-1}-1=(k-1)a+h$, $0<h<k-1$. The input is as follows.

| $k$ | $x$ | $y$ | $(t_0,t_1)$ | $(L_0,L_1)$ |
|---:|---:|---:|:---:|:---:|
| 4 | $45169/2500$ | $63028/2500$ | $(0,1)$ | $(1,3)$ |
| 5 | $37294/625$ | $384673/5000$ | $(1,3)$ | $(1,2)$ |
| 6 | $128599/500$ | $2929621/10000$ | $(1,2)$ | $(0,2)$ |
| 8 | $5785687/2000$ | $30344771/10000$ | $(2,4)$ | $(3,4)$ |

In each row (3) holds with $R>0$, and $kB/R$ is the upper endpoint above. For $k=5,6,8$ one has $3(y+1)\le4x$, so Lemma 2 applies directly. For $k=4$ this ratio condition fails. In fact the [unrestricted local estimate](threshold.md#3-the-edge-estimate) can fail beyond this ratio. We give a different proof using a subset of each edge.

Assume a linear family of quadruples is non-FC. By the [strict potential lemma](threshold.md#2-a-quadratic-test) there are $b_i>0$ with
$$
 B_i(X)=\min_{\emptyset\ne S\subseteq X\setminus\{i\}}
 \frac{\sum_{j\in S} b_j}{2^{|S|}-1},
 \qquad \sum_{X\ni i} B_i(X)<b_i .
$$
Write $F_X(c)=\sum_{i\in X}7 B_i(X)c_i^2/b_i$. For every nonzero $c$,
$$
 \sum_X F_X(c)<7\sum_i c_i^2. \tag{1}
$$

Sort each $X$ in order of nondecreasing $b_i$, numbering its points $1,2,3,4$ locally. A singleton minimizer is impossible by the [exchange argument](threshold.md#3-the-edge-estimate). If all minimizing choices have size three, select $J_X=X$. Cauchy's inequality gives
$$
 F_X(c)+\sum_{i\in X}c_i^2\ge\left(\sum_{i\in X}c_i\right)^2 . \tag{2}
$$
Otherwise select $J_X=\{1,2,3\}$. We claim for **all** $c_i\ge x$ that
$$
\begin{aligned}
 F_X(c)+\sum_{i\le3}c_i^2 \ \ge\ \min \bigg\{&
 \left(\frac{1527}{1000}(c_1+c_2)+c_3\right)^2+\frac{3x^2}{14},\\
 &\sum_{i\le3}c_i^2+\frac{14}{3}
 (c_1c_2+c_1c_3+c_2c_3)\bigg\}. \tag{3}
\end{aligned}
$$

Indeed let $A=b_1+b_2$. The shortest choice gives $B_3=A/3$ and $7B_i+b_i\ge 7A/3+b_3$ for $i\le3$, by (5) of the exchange argument. Also $7B_4\ge3A/2$ since $b_3\ge A/2$. If $b_4\le7A$, point 4 contributes at least $3x^2/14$. The sum over the other three points, after adding their squares, is at least
$$
 (7A/3+b_3)\sum_{i\le3}c_i^2/b_i
 \ge \left(\sqrt{7/3}(c_1+c_2)+c_3\right)^2.
$$
Use $(1527/1000)^2\le7/3$. If $b_4>7A$, a full choice at 1 or 2 costs more than $b_i$, contradicting strictness. Thus at each of $1,2,3$ one may use the other two among them. Summing the three reciprocal pairs gives the second expression by AM–GM. This proves (3). [Lean proof](../formal/Frankl/TripleCharge.lean) · [Selection](../formal/Frankl/CoreSelection.lean)

## 3. Summing over subsets

Different edges give different selected sets by linearity. Compute the indicators and test weights **on the family of selected sets**, keeping all $n$ points even if their new degree is zero. In detail, take $s_i$ to be 1 at selected degree at least 3, and 0 otherwise. Put
$$
 u_J=\sum_{i\in J}s_i-1,\quad z_i=\mathbf 1_{\sum_{J\ni i}u_J>s_i},
 \qquad c_i=x+(y-x)s_i+z_i.
$$
With $G,W,U_s,R,p,B$ from the four-weight formulas, use the incidence values
$$
 D_{iJ}=G(u_J)z_i+Ws_i-U_{s_i}u_J-c_i^2 .
$$
The point part of the proof of Lemma 2 uses only (3) of that lemma, integrality and the incidence counts. Thus
$$
 7\sum_i c_i^2-nB\ \le\ \sum_J\left(\sum_{i\in J}D_{iJ}-|J|p\right). \tag{4}
$$
For each original edge $X$ with $J=J_X$ we need
$$
 \sum_{i\in J}D_{iJ}+R-|J|p\ \le\ F_X(c). \tag{5}
$$
For a quadruple this follows from the edge part of Lemma 2 and (2). For a triple write $S=s_1+s_2+s_3$, $Z=z_1+z_2+z_3$. After adding $c_1^2+c_2^2+c_3^2$, the left side of (5) becomes
$$
 G(S-1)Z+WS-\big((3-S)U_0+SU_1\big)(S-1)+R-3p. \tag{6}
$$
Both expressions inside the minimum in (3) exceed (6) for all $2^6$ choices of the six bits. The smallest differences are $366218058186783/10937500000000$ and $1463191081/6250000$ respectively. This is a finite rational calculation. [Integer comparisons](../formal/Frankl/QuadArithmetic.lean) · [Conversion to (5)](../formal/Frankl/ShortDemand.lean) · [Independent calculation](check_quads.py)

Adding (5) and applying (4) and (1) gives $mR<nB$. Since $R=18359860091/3125000$ and $B=20791297533/6250000$, the stated sufficient average follows. [Summation](../formal/Frankl/QuadSystem.lean) · [Both bounds for quadruples](../formal/Frankl/NewQuad.lean)

## 4. Explicit lower examples

In each list let $Y_i$ be the supplied positive integer on the zero-based point $i$. Each unordered pair lies on at most one edge, and every point occurs. Summing over adjacent points gives these ranges.

| $k$ | $n$ | $m$ | $DY_i-\sum_{j\sim i}Y_j$ | Data |
|---:|---:|---:|---:|:---|
| 4 | 219 | 124 | 346 to 517 | [Edges](foursets.txt) · [Weights](fourweights.txt) |
| 5 | 1999 | 1480 | 40638 to 53245 | [Edges](fivesets.txt) · [Weights](fiveweights.txt) |
| 6 | 25499 | 26263 | 2557 to 2964 | [Edges](sixsets.txt) · [Weights](sixweights.txt) |

For an FC system the [necessary inequality](../formal/Frankl/PairEnergy.lean) gives a nonzero vector $q\ge0$ with $Dq_i\le\sum_{j\sim i}q_j$. Multiplying by $Y_i$ and summing contradicts the strict inequalities by symmetry. The [four-uniform witness](../formal/Frankl/QuadWitness.lean) is also verified in Lean, starting from [the lists](../formal/Frankl/QuadData.lean). For $k=8$ we retain the [earlier lower example](integer.md#8-finite-examples-with-integer-certificates).

The lists were found by distributing slots among four types, changing assignments and approximating positive eigenvectors. The verification uses only the final integers. Run `python3 -IBS fc/check_quads.py` from the repository root.
