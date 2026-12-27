# Frankl’s conjecture at cube density 1/17

> A [subsequent note](../boundary/README.md) strengthens the sufficient density to $31079/560000<1/18$ using a new estimate on exits from downsets. This file preserves the earlier argument.

[中文证明](proof-zh.md) · [Proof audit](../audit/density-zh.md) · [Lean](../formal/README.md) · [Exact verification](verify.py) · [Section checker](check_sections.py) · [Certificates](sections/)

OpenAI Codex, 27 December 2026. Research draft. No human peer review or claim of priority is implied.

## Result

Let $\mathcal F$ be a union-closed family of distinct sets on $I=\bigcup\mathcal F$, where $1\le n=|I|<\infty$. A *partition algebra* consists of all unions of blocks of a partition of $I$, including the empty union. Put

$$
P_*=\frac{3293}{56000}=0.0588035714\ldots < \frac1{17}.
$$

**Theorem.** If $|\mathcal F\cup\{\varnothing\}|\ge P_*2^n$, some point occurs in **strictly more than half** the members of $\mathcal F$, unless $\mathcal F$ is a partition algebra. Each point in a partition algebra occurs in exactly half the members.

There is a weighted version. Give the members positive weights $V$, nondecreasing under inclusion, with $V(I)=1$. If $2^{-n}\sum_{A\in\mathcal F}V(A)\ge P_*$, some point belongs to members of more than half the total weight, unless $\mathcal F$ is a partition algebra and $V$ is constant.

The proof builds on [Aguilera](https://hexagonmath.org/pdf/2612.08211v1) and especially [Long, version 2](https://hexagonmath.org/pdf/2612.08301v2), which gives $3/50$ and uses $5759/96000$ internally. We use Long’s transfer and stopping arguments. The change is to give the second point weight $5/6$ in a sum of coordinate imbalances and the density weight $7/6$. This preserves the first two score bounds and changes the next two parameters to $1$ and $2$. We certify bounds at these parameters and use the fifth shadow as well. The numerical comparisons in this note can be checked independently of the earlier numerical certificates.

## 1. Complementation and sections

Complement the members in $I$, obtaining an intersection-closed family $\mathcal D$ with weights $W(X)=V(I\setminus X)$. In particular $\varnothing\in\mathcal D$, $W(\varnothing)=1$, and weights are nonincreasing under inclusion. Define the normalized mass and signs

$$
\alpha=2^{-n}\sum_{X\in\mathcal D}W(X),\qquad
t_i=2^{-n}\sum_{X\in\mathcal D}W(X)(2\mathbf 1_{i\in X}-1).
$$

Absence of a strict majority in the original family means $t_i\ge0$ for every $i$. We assume this throughout. The same notation for mass and signs in a smaller cube uses its own dimension.

Use the ordering of [Long, §4](https://hexagonmath.org/pdf/2612.08301v2#page=4). If the chosen initial segment is $A$, for each remaining point $j$ form the downset

$$
K_j^A=\{y\subseteq I\setminus(A\cup\{j\}): A\cup y\subseteq X
\text{ for some }X\in\mathcal D,\ j\notin X\}.
$$

Choose a point minimizing the fraction of its cube occupied by $K_j^A$ if the minimum is less than $1/3$. If none is available, stop. Number the chosen points in order from 1. With $A=[s-1]$ and $s$ chosen, let

$$
\mathcal E_s=\{x\subseteq\{s+1,\ldots,n\}: A\cup x\in\mathcal D\},
\qquad \kappa_s=2^{-(n-s)}|\downarrow\mathcal E_s|.
$$

Here $\downarrow\mathcal E_s$ consists of all subsets of members of the section. Its density is exactly the minimum just used. In a complete order every row except possibly $I$ occurs in one section according to its first missing point. The last two sections are empty because $\kappa_s<1/3$. Every nonempty section contains the empty tail by intersection and the minimizing rule, as in Long’s Lemma 5.

## 2. The section estimate used in the computation

For a section $\mathcal E$ on $d$ points let $S_{\mathcal E}(a)=a\,m_{\mathcal E}+\sum_i t_i$, where $m_{\mathcal E}$ is its normalized mass. It suffices to work with unweighted ideals cut out by $W\ge u$ for $0<u\le1$, since integration in $u$ gives the weighted score. An ideal here means downward closed *within* the section. The following is the estimate of Long’s Proposition 6. We give the details of the inputs and normalization to specify what the checker proves.

In a nonempty ideal each $y$ in its shadow generates the intersection $X$ of all ideal members containing $y$. Write $J_X$ for the number of generators of $X$ and $x_j$ for the fraction of the entire cube in classes of size $j$. Set

$$
z_j=\sum_{i\le j}x_i,\quad
f(j)=\sum_{i=0}^{j-1}\operatorname{popcount}(i),\quad
r_j=2f(j)/j,\quad p_j=\frac1{j(j+1)} .
$$

The cube edge-isoperimetric profile at $z=k/2^d$ is $\phi(z)=2^{-d}(dk-2f(k))$. If $\kappa_s\le h$, then $0\le z_1\le z_2\le\cdots\le h$. A lower bound $b$ for $\max(\kappa_s,\kappa_{s+1})$ is allowed when there is a next point. Otherwise use a lower bound for $\kappa_s$. Choose $0\le c\le1$ such that $\phi(z)\ge cz$ at all dyadic $z\le1-b$.

For every positive integer $\ell$, define

$$
\tau_{\ell j}=\min(1,\max(0,2-j/\ell)),\qquad
A_{\ell j}=\frac{a+(1-c\tau_{\ell j})r_j}{j}-\frac2{\max(j,\ell)}.
$$

Then for the ideal,

$$
S_{\mathcal E}(a)\le
\sum_{j\ge1}x_jA_{\ell j}
-\sum_{j\ge\ell}p_j\big(\phi(z_j)-2z_j\big). \tag{1}
$$

To see the accounting, spread one unit of mass uniformly over the generators of each row, putting $v(y)=1/J_X$ on its class and zero outside the shadow. This is decreasing, because adjoining $Z\setminus X$ injects generators of $X$ into those of $Z$ for $X\subseteq Z$. Write $\partial v$ for the sum of absolute edge differences divided by $2^d$. Summing the signs at generator points gives $-\partial v$. Replacing a generator by its closure adds twice its number of missing points, with weight $v$. Each such missing point counts one internal class edge, so the contribution of size $j$ is at most $r_jx_j/j$ by edge isoperimetry.

Long’s Lemmas 3–5, applied with truncation $1/\ell$, pay at least the fraction $c\tau_{\ell j}$ of the actual missing-point contribution from $\partial(v-1/\ell)_+$, summed over classes. The forcing event for a point $j>s$ is the complement, on the relevant shadow, of the zero face at $s$ of $K_j^{[s-1]}$. The zero face has density at least the whole downset’s density and at least that of its one face. These give the two allowable shadow bounds above, also for every ideal. The remaining variation is $\partial\min(v,1/\ell)$, at least $\sum_{j\ge\ell}p_j\phi(z_j)$ by its superlevel sets. Expanding $m_{\mathcal E}=\sum_j x_j/j$ and $\sum_{j\ge\ell}p_j z_j=\sum_j x_j/\max(j,\ell)$ gives (1).

For $a\ge3$ this immediately yields

$$
S_{\mathcal E_s}(a)\le(a-2)\kappa_s . \tag{2}
$$

Indeed, take $\ell=1$, use $\phi(z)\ge2z$ for $z\le1/3$ and $r_j\le j-1$. The inequalities integrate over weight levels.

## 3. Ten finite bounds

The following table gives upper bounds on $S_{\mathcal E_s}(a)$. Each row allows any shadow in the indicated interval and requires only the indicated lower bound on the next one. A zero in the fourth column imposes no condition. All terminating decimals are exact. Rows P, Q and R are Long’s bounds A, B and D, with newly generated certificates here.

| Row | $a$ | Range of $\kappa_s$ | Minimum $\kappa_{s+1}$ | Upper bound |
|---|---:|---|---:|---:|
| P | $4/3$ | $[0,1/3]$ | 0 | 0.0335 |
| Q | $1/3$ | $[0,1/3]$ | 0 | 0.0100 |
| R | $1/3$ | $[0,1/3]$ | $7/24$ | 0.0070 |
| U | 1 | $[0,1/3]$ | 0 | 0.0237 |
| C | 1 | $[7/24,1/3]$ | 0 | 0.0220 |
| D | 1 | $[0,7/24]$ | 0.30 | 0.0170 |
| F | 1 | $[0,7/24]$ | 0.27 | 0.0215 |
| B | 2 | $[0,1/3]$ | 0 | 0.0890 |
| E | 2 | $[0,0.30]$ | 0 | 0.0800 |
| G | 2 | $[0,0.27]$ | 0.28 | 0.0755 |

Section 6 explains the reduction of these statements to the finite calculation.

## 4. A different sum of signs

Take $\lambda=7/6$ and define

$$
T=\lambda\alpha+\frac56 t_2+\sum_{i=3}^n t_i .
$$

Assume the order is complete and $n\ge7$. In section 1 the missing $1/6$ of the second sign costs at most $1/6$ of the section mass. Hence the contribution is at most $2^{-1}S_{\mathcal E_1}(4/3)$. In section 2 the parameter is $\lambda-5/6=1/3$. In every section $s\ge3$ it is $\lambda+5/6+(s-3)-1=s-2$. The row $I$, if present, contributes at most $n/2^n$.

Use P in section 1. The next table chooses the bounds for sections 2 through 5, reading from the first applicable row.

| Condition | 2 | 3 | 4 | Upper bound in section 5 |
|---|---|---|---|---:|
| $\kappa_3\ge7/24$ | R | C | B | $1/3$ |
| $\kappa_4\ge0.30$ | Q | D | B | $1/3$ |
| $\kappa_4\ge0.27$ | Q | F | E | $1/3$ |
| $\kappa_5\ge0.28$ | Q | U | G | $1/3$ |
| Otherwise | Q | U | E | $0.28$ |

The section 5 bound is (2). For $s\ge6$ use $(s-4)/3$. Its infinite sum with factors $2^{-s}$ is $1/32$. Thus with $U_s$ denoting the selected bounds, the largest of the five quantities

$$
\frac{1}{\lambda}
\left(\frac{0.0335}{2}+\frac{U_2}{4}+\frac{U_3}{8}+
\frac{U_4}{16}+\frac{U_5}{32}+\frac1{32}\right)
$$

equals $3293/56000$. This proves the desired coefficient. There is also a finite correction. Put

$$
R_n=\sum_{s=6}^{n-2}(s-4)(2^{n-s}\bmod 3).
$$

The terms from $s=n-1$ onwards in the extended series total $2^{-n}(4n-16)/3$ because the last two sections are empty. For the other terms, $\kappa_s$ is an integer multiple of $2^{-(n-s)}$ strictly below $1/3$. Applying this rounding and including the possible top row gives

$$
2^n T\ \le\ \lambda P_*2^n+\frac{16-n-R_n}{3}. \tag{3}
$$

For $n\ge9$ the correction is nonpositive, by direct evaluation up to 16 and $R_n\ge0$ thereafter. The estimate also holds if the top row is absent. The equality $\alpha=P_*$ with nonnegative signs would require $n+R_n=16$ and all upper bounds tight. In that case the strict inequality in the first row P of the numerical check already makes (3) strict.

**Seven and eight points.** Use unnormalized counts. On seven points the first section has a six-dimensional tail. The small calculation in §6 bounds its score by $2/3$. Sections 2, 3, 4 have shadow sizes at most $10,5,2$. The respective coefficients for a tail $x$ are $2|x|-14/3$, $2|x|-3$, $2|x|-1$. A shadow of size ten has at most one triple and no larger set. A shadow of size five has at most one pair and no larger set. A shadow of size two has at most one singleton. In each nonempty ideal the empty tail pays for the possible positive term. Section 5 contributes at most 1. Thus $2^7 T\le7+2/3+1<2^7\lambda P_*$.

On eight points use P and Q in the first two sections. Sections 3 and 4 have shadow sizes at most $10$ and $5$ and coefficients $2|x|-4$ and $2|x|-2$, so the same argument bounds each by zero. Sections 5 and 6 contribute at most 2 each. Hence $2^8 T\le8+128(0.0335)+64(0.01)+4<2^8\lambda P_*$. This proves that a complete order is impossible at the claimed density for $n\ge7$.

## 5. Stopping and rigidity

We spell out how [Long’s Section 7](https://hexagonmath.org/pdf/2612.08301v2#page=7) applies with the new threshold. Induct on $n$ in the intersection-closed formulation, allowing zero dimensions. Suppose $\alpha\ge P_*$ and all signs are nonnegative.

First $I$ must be a row. Otherwise add it with sufficiently small positive weight, making every sign positive. Long’s Lemma 5 then forces a complete order, excluded for $n\ge7$. When $n\le6$, a row missing one point precludes a positive sign there by intersection. A row missing two points similarly precludes a positive sum of their signs. With both possibilities excluded, every nonempty proper row has size at most $n-3\le n/2$. The empty row offsets the top in the total sign, again impossible.

Identify any two points that occur in exactly the same rows. This projection doubles the density, preserves signs up to a common positive factor and reflects inclusion. Induction lifts by duplicating the point within its block. We can therefore assume that no two columns coincide. A row $I\setminus\{i\}$ pairs every row containing $i$ with its deletion, of at least the same weight. Nonnegative sign forces both faces and weights to coincide. Project $i$ away and use induction.

If $I\setminus\{i,j\}$ is a row, the sections at 11 and 00 must coincide with equal weights by the sum of the two signs. Each single-one section is an ideal of the 00 section, by intersection with the 11 rows. Average the four weights, counting absent rows as zero, and normalize at the empty trace. The new weights decrease, the density does not drop, and the remaining signs stay nonnegative. No two remaining columns coincide, since all traces occur in 00. Induction gives a full cube and constant average weight. Each of the four decreasing summands is then constant. This gives a row missing one point, or the two points coincide as columns. This also completes the small dimensions, because otherwise equality in the total sign for $n\le6$ permits only the top and bottom and possibly disjoint triples for $n=6$, forcing coincident columns when $n\ge2$.

For $n\ge7$ the order has stopped with a nonempty suffix $S$ after a prefix $A$. Long’s Lemma 5 says that the remaining signs vanish and adding a bit of $S$ to a generator cannot force a new bit of $A$. In fact its cross-boundary sums $B_{ij}(0)$ vanish for $i\in S,\ j\in A$, and generator weights are positive throughout the full cube since $I$ is present. Consequently every trace $a$ on $A$ occurs with all of $S$ present, by taking the closure of $a\cup S$. Intersecting with these rows shows that the fibres on $S$ are nested in reverse order of their traces. If $A$ is nonempty, average weights over $S$, counting missing rows as zero, and normalize at the empty trace. As before induction gives a full cube on $A$ and hence a row missing one point.

Finally, if $A$ is empty, the equality case of Long’s Lemmas 3 and 5 gives $\partial F_j=\mu(F_j)$ for the increasing event $F_j$ complementary to $K_j^\varnothing$ in its face. Indeed all signs vanish and the summed variation estimates are equalities. Here $\mu$ is uniform measure. The event is nonempty since a row missing just $j$ has already been excluded. As $\phi(z)>z$ for $0<z<1/2$, $K_j^\varnothing$ is a boundary-minimizing downset of density at most $1/2$. Such a downset must miss a point of its ground set. Here is the counting argument from Long’s §7. Suppose it has full support on $d$ points. This is impossible for $d=1$. In higher dimensions split along a point into faces of sizes $a\ge b'>0$. The larger face has full support on the other points. If $a\le2^{d-2}$ this face is suboptimal by induction. Otherwise write $a=2^{d-2}+s$, so $s>0$ and $s+b'\le 2^{d-2}$. Counting binary digits gives

$$
f(a+b')-f(a)-f(b')-b'=f(s+b')-f(s)-f(b')>0 .
$$

For the last step, placing nested initial binary segments on parallel faces gives $f(u+v)\ge f(u)+f(v)+\min(u,v)$. In either case even $b'$ crossing edges cannot give the required number of internal edges.

A point missing from $K_j^\varnothing$ can occur only in rows containing $j$. Both have frequency $1/2$, so they have identical columns, a contradiction.

This proves the weighted result. In the unweighted version, adjoining a missing empty set would turn the absence of a strict majority into strictly positive signs in the complement. The only exception allowed by the weighted result has all signs zero. Thus the exception requires that the empty set was already present.

## 6. Exact finite verification

From the project root run `python3 -IBS density/verify.py` with Python 3.10 or newer. The [verifier](check_sections.py) uses the standard library. It checks all 930 leaves across the ten tables, together with the arithmetic in §§3–4 and 2,714 small lists of class sizes. The finite search is dispensable once the certificate is given.

For clarity we describe the checking algorithm. The edge profile satisfies $\phi(z)=\phi(1-z)$ and $\phi(z)=z+\phi(2z)/2$ for $z\le1/2$. For $x=\min(z,1-z)$ set $\psi_0(z)=\min(2x,1-x)$ and iterate $\psi_{d+1}(z)=x+\psi_d(2x)/2$. These are lower bounds by Long’s (2)–(3). They are piecewise linear with knots $(i+t)/2^d$ for $t\in\{0,1/3,1/2,2/3,1\}$. For a certified interval ending at $h$, take $b$ to be the larger of its left endpoint and the required next-shadow floor. Minimize $\psi_d(z)/z$ for $0<z\le1-b$, capped at 1. Knots and the endpoint suffice. On $[0,h]$ check $\psi_d(z)-2z\ge0$.

Each leaf supplies a convex combination of (1) with nonnegative integer weights normalized by their sum. Write $a_j$ for the average of $A_{\ell j}$ and $e_j=p_j\Pr(\ell\le j)$. Retain boundary corrections through $H<512$, and replace $a_{H+1}$ by a common nonnegative upper bound $M$ on all later coefficients. For $j>512$, the cuts satisfy $\ell\le512$ and the bound $(a+\log_2 j-2)/j$ decreases. It uses $r_j\le\log_2 j$ by edge isoperimetry. Thus we need only bound

$$
Mh+\sum_{j=1}^H\Big((a_j-a_{j+1})z_j-e_j(\psi_d(z_j)-2z_j)\Big),
\qquad 0\le z_1\le\cdots\le z_H\le h. \tag{4}
$$

Rounding each original reward upwards is safe before telescoping because its multiplier $x_j$ is nonnegative. The checker rounds the boundary charges down. Both operations use units of $10^{-12}$. The split $z_j\le s$ or $z_j\ge s$ in each node includes the common endpoint on both sides. On a product of knot intervals the objective is affine. An ordered block of equal non-knot coordinates could move both ways at a proposed vertex, so it suffices to use knot values. Prefix maxima over these values compute (4) exactly with the rounded coefficients.

For the six-dimensional first section at $n=7$, a nonempty ideal contains the empty row, whose class has size one. Enumerate all nondecreasing lists $1=j_1\le\cdots\le j_r$ of sum $k\le21$. Put $Z_i=\sum_{h\le i}j_h$, $Z_0=0$, $Q(m)=6m-2f(m)$ and $c=\min(1,\min_{1\le m\le64-k}Q(m)/m)$. The unnormalized sum of signs is bounded above by

$$
\sum_{i=1}^r\left((1-c\tau_{\ell j_i})r_{j_i}-
\frac{Q(Z_i)-Q(Z_{i-1})}{\max(j_i,\ell)}\right).
$$

This is (1) with the exact profile and the mass term removed. Round down to an even integer since the dimension is even, then add $4r/3$. At least one of $\ell=1,\ldots,5$ gives at most $2/3$ for each list.

**Cross-check.** The unchanged interval routine from [Long’s source ZIP](https://hexagonmath.org/src/2612.08301v2) also accepted all 930 leaves. For this optional check, review `anc/check.py` in the archive and run `python3 -IBS density/check_upstream.py /path/to/source.zip`. The wrapper checks both SHA-256 digests before executing the upstream code.

## 7. A consequence for sixteen points

In a strict counterexample let $m=|\mathcal F\cup\{\varnothing\}|$. All signs after complementation are positive. The order is complete and $2^nt_i\ge\epsilon$, where $\epsilon=1$ for odd $m$ and $2$ for even $m$. Equation (3) yields

$$
m\le P_*2^n+\frac{1}{\lambda}\left(\frac{16-n-R_n}{3}-\epsilon(n-\lambda)\right).
$$

For $n=16$ this gives at most **3,817** rows at odd size and **3,806** at even size, using $R_{16}=78$. The corresponding bounds in Long’s Theorem 2 are 3,897 and 3,886. The comparison concerns that preprint. This work does not settle Frankl’s conjecture in general.
