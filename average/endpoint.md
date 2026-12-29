# The same infimum down to density one fifth

**AI research draft without independent human peer review.** [中文证明](endpoint-zh.md) · [Examples](profile.md) · [Lean reduction](../formal/Frankl/DensePower.lean) · [Verification](verification.md#sharp-densities) · [Limiting densities and sharp intervals](spectrum.md) · [No density restriction](refinement.md)

Let $P\subseteq 2^S$ be union-closed and satisfy the [internal condition (1)](profile.md). Write $s=|S|$, $m=|P|$, $w=\sum_{X\in P}|X|$ and $R=2^s/m$. All logarithms are binary.

**Theorem.** If $m\ge10$ and $R\le5$, then
$$
 2G=\frac{2w}m-\log m>C_*=\frac{28}{15}+\log(16/5).
 \tag{1}
$$
Consequently $\inf G=C_*/2$ under any fixed minimum row count of at least ten. The same infimum holds if the density lower bound is raised from $1/5$ to any number at most $5/16$, by [the examples at exactly $5/16$](profile.md). The nine-row example of total size 30 [on five points](triples.md) shows that ten matters. This result concerns the extremal problem given by the internal condition. The density range alone already precludes a strict Frankl counterexample by [an earlier density criterion](../envelope/README.md).

The proof below uses eight local inequalities. Their rational certificates and their reduction to finite checks are outside Lean. The [formal theorem](../formal/Frankl/DensePower.lean) assumes these eight inequalities. The strict bound for $R\le16/5$ and the examples have unconditional Lean proofs.

## 1. An upper score at 11/5

Use the [minimum shadow split](quarter.md#2-the-split-and-the-certificates) into $A,B$ on $V=S\setminus\{i\}$ of size $n=s-1$. Retain the notation $N=2^n$, $a=|A|$, $b=|B|$, $T=2w(B)-nb$, $h=|\uparrow B|/N<1/3$ and $y=|I_V(B)|/N$ where $I_V$ denotes the largest increasing subfamily. We use
$$
 \begin{aligned}
 S_B(u)&=(ub-T)/N,& R_L(P)&=((s+L)m-2w)/2^s,\\
 2R_L(P)&=R_{L+1}(A)+S_B(L-1),&
 2G&=\log R+L-R_L(P)R .
 \end{aligned} \tag{2}
$$
Write $p_F,x_F$ for the densities of a family and of its largest increasing part on its own cube. The [two-face formula](inside.md#1-how-the-two-faces-interact) gives
$$
 2b/N\le h+y,\qquad y\ge hx_A,\qquad
 2x_P\ge y+hx_A,\qquad x_P\ge 2p_P-7/15\quad(s\ge3).
 \tag{3}
$$
The first three hold without the dimension restriction.

In the [class decomposition](levels.md#2-bounding-the-boundary-by-height) use the full height and no credit from delayed transfer. A class of size $j$ costs $o(j)\le j/2$ by the binary bound with exponent one, and $o(1)=0$. The singleton classes have total size $Ny$. Hence the total cost is at most $N(h-y)/2$. A level of density $z$ contributes at least $2z$ in units of $N$ since $z\le1/3$. The integral of the densities is $b/N$. At every height strictly above $1/2$ through 1 the level is precisely the singleton classes. The boundary there is also at least $3y$ for $y\le1/6$, and at least $1/2$ for $1/6\le y\le1/3$. Thus
$$
 T/N\ge2b/N-(h-y)/2+\max(0,\min(y/2,1/4-y)).
$$
Using (3) gives
$$
 S_B(3)\le h,\qquad S_B(2.2)\le.6h-.4y-\max(0,\min(y/2,1/4-y)).
$$
For $y\ge1/9$ this last bound is at most $.1$ by splitting at $1/6$ and $1/4$. See [the formal proof](../formal/Frankl/TenthScore.lean). Table P11 below handles $y\le1/9$, so $S_B(2.2)\le.1$ always. Another proof of P11 interpolates [tables Q2 and Q9y](quarter.md#2-the-split-and-the-certificates), giving $.0994$.

Use [the projected grid calculation](quarter.md#2-the-split-and-the-certificates) with the same hypotheses and the following [eight certificate trees](endpoints/). A blank restriction is vacuous. The two implementations in [check_endpoints.py](check_endpoints.py) check strict upper bounds on all 370 leaves. Decimals are exact.

| Table | $u$ | Additional restriction | Upper bound on $S_B(u)$ | Leaves |
|---|---:|---|---:|---:|
| P11 | 11/5 | $y\le1/9$ | .100 | 38 |
| P21 | 21/10 | $y\ge.12h$ | .078 | 31 |
| A20 | 2 | $y\ge.12h$ | .060 | 41 |
| A18 | 1.8 | | .0505 | 203 |
| B18 | 1.8 | $y\ge.12h$ | .0365 | 20 |
| C18 | 1.8 | $y\ge.14h$ | .0260 | 28 |
| Y28 | 2.8 | $y\le.21$ | .2255 | 6 |
| Z28 | 2.8 | $y\le.24$ | .252 | 3 |

## 2. Four lines

The [discrete estimates](levels.md#4-parity-and-the-dense-range) give $p_P\le1/3$ and $R_4(P)<2/3$ for $s\ge5$. Thus $R_{4.2}<11/15$. From (2) and $S_B(2.2)\le.1$ we obtain
$$
 R_{3.2}(P)<5/12\quad(s\ge6). \tag{4}
$$
For $s\ge7$ we claim
$$
 R_{3.1}(P)\le.389,\quad R_3(P)\le109/300,\quad R_{2.8}(P)\le.3151 .
 \tag{5}
$$

**First two bounds.** Interpolating A18 and the score at $2.2$ gives $S_B(2.1)\le.087625$ and $S_B(2)\le.07525$. If a claimed bound $D$ fails at $L$, let $d$ be the corresponding upper score bound. By (2) and (4),
$$
 p_A>(2D-d-5/12)/(L-2.2).
$$
Both cases give $x_A\ge2p_A-7/15>.12$, so $y\ge.12h$. Use P21 with $R_{4.1}(A)<.7$ in the first case, A20 with $R_4(A)<2/3$ in the second. These contradict the assumed failures.

**Last bound.** Suppose $R_{2.8}(P)>.3151$. Put $r=R_{3.8}(A)$. Table A18 gives $r>.5797$. Split $A$ again into $C,D$, with upper shadow and increasing densities $h',y'$ for $D$. We have
$$
 R_{4.8}(C)\le14/15,\qquad S_D(2.8)\le.75h'+.025\le.275
$$
by interpolation between $2.2$ and 3. Thus $R_{4.8}(C)>2r-.275>.8844$, impossible on five points where the bound is $(21+.8\cdot9)/32$. We may use (4) on $C$, giving
$$
 x_C\ge2p_C-7/15>2(2r-.275-5/12)/1.6-7/15 .
$$
Also $S_D(2.8)>2r-14/15$. The two successive applications are
$$
 \begin{array}{c|c|c|c|c|c}
 r> & x_C> & h'> & y'> & x_A\ge(y'+h'x_C)/2> & \text{use}\\ \hline
 .5797 & .118 & .268 & .21 & .12 & \mathrm{Y28,\ B18}\\
 .5937 & .15 & .305 & .24 & .14 & \mathrm{Z28,\ C18}
 \end{array}
$$
The upper score bound in terms of $h'$ gives the third column. Y28 and Z28 give the fourth. Then $y\ge hx_A$ permits B18 and C18 in turn. B18 raises $r$ to above $.5937$. C18 gives $r>.6042$, whereas interpolation between $R_4(A)$ and (4) gives $r\le29/48$. This proves (5). See [the inequalities](../formal/Frankl/DenseScores.lean) and [the two splits](../formal/Frankl/DenseRange.lean).

## 3. Comparing with the constant

For $s\ge7$, use (2) at $L=4,3.2,3.1,3,2.8$ on successive intervals with endpoints
$$
 3,\quad 16/5,\quad 37/10,\quad 39/10,\quad 83/20,\quad 5 .
$$
Use the exact logarithm at $16/5$. For the other five logarithms use the lower bounds $19/12,100/53,53/27,232/113,65/28$, respectively. At $16/5$ both neighboring expressions give $C_*$ upon substitution of the upper bounds for $R_L$, which are strict. At all other endpoints the values are at least $709/200>C_*$ using $\log(16/5)\le146/87$. Each logarithmic comparison follows by taking powers. Concavity completes the comparison. [Exact margins](check_endpoints.txt).

Ten rows require $s\ge6$. At $s=6$ we have $m\le19$. We prove $9m\le2w+22$. On five points $a\le9$ and $9a-2w(A)\le\min(21,12+a)$. For $a\le8$, add $7b-2w(B)\le32(.07525)<3$ and use integrality. If $a=9$, $A$ contains the full row by the count bound on four points. There are [at most three triples](triples.md) and no nonempty smaller rows. Thus at least five rows have size at least four and belong to $I_V(A)$. Now A20 gives $7b-2w(B)\le32(.06)<2$, which suffices. Together with [$w\ge4m-5$](triples.md) we get lower bounds on $w$ for $10,\ldots,19$ rows of
$$
 35,\ 39,\ 43,\ 48,\ 52,\ 57,\ 61,\ 66,\ 70,\ 75 .
$$
All satisfy $(16m)^{15m}2^{28m}<5^{15m}2^{30w}$, equivalent to (1). This completes the proof.
