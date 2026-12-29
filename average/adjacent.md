# An average size criterion with additive constant 11/6

**AI research draft without independent human peer review.** [中文证明](adjacent-zh.md) · [Lean theorem](../formal/Frankl/ElevenSixths.lean) · [Arithmetic](check_pairs.txt) · [Verification](verification.md#eleven-sixths)

Let $P$ be a finite union-closed family of distinct finite sets, called rows, with at least one nonempty row. Put $m=|P|$, $w(P)=\sum_{X\in P}|X|$ and use binary logarithms.

**Theorem.** If
$$
 \boxed{\quad \frac{w(P)}{m}\le\frac12\log m+\frac{11}6\quad}
 \qquad\Longleftrightarrow\qquad
 2^{6w(P)}\le m^{3m}2^{11m},\tag{1}
$$
some element occurs in at least half the rows. One can use $m=|P\cup\{\varnothing\}|$ in (1) and retain the conclusion for the original $P$.

For a hypothetical counterexample with 731 rows, this requires total size at least 4,818, or 4,825 if the empty set is missing. The [9/5 criterion](signed.md) gave 4,794 and 4,801. The main change is a bound on the counts of rows supported on **two nested sets of columns at once**. Both criteria use the same [50 local estimates](verification.md#nine-fifths). The implication from them to (1) is proved in Lean. The proof of the estimates uses the delayed transfer argument and 2,737 certificate leaves checked outside Lean. The general Frankl conjecture remains open.

## 1. Setup and a short-count reduction

Assume strict failure, meaning that every element occurs in fewer than half the rows. Write $J(t)=t\log t$ with $J(0)=0$. For a family $F$ set
$$
 E(F)=2w(F)-J(|F|),\qquad K(F)=4|F|-E(F).
$$
We aim to prove $K(P)<m/3$. Write $P_V=P\cap 2^V$. By the [internal row lemma and the 7/4 bound](quarter.md), strict failure implies the internal condition on every $P_V$, and
$$
 |P_V|\ge10 \quad\Longrightarrow\quad E(P_V)>\tfrac72 |P_V|.
 \tag{2}
$$
The strict family $P$ itself satisfies $2w(P)>m(\log m+7/2)$.

We need only $m\ge31$ for the small remainders below. Here is a short derivation so the argument is independent of larger counterexample size bounds. If there were a smaller strict failure, choose one with the least number of rows. We have $m\ge5$ by the [small-count argument](../formal/Frankl/InsideDensity.lean). Keep one representative of each distinct nonzero column. The projection preserves all $m$ rows, union closure and strict failure. Let $n$ be the number of representatives and $d=\lfloor(m-1)/2\rfloor$. For $5\le m\le8$, $n\ge3$ by $m\le2^n$. For $m\ge9$, [the two-omission bound](signed.md#3-from-these-increments-to-the-theorem) on the projection gives $nd\ge4m-4$, hence $n\ge8$.

Order the representative columns by inclusion of their sets of rows. For each $i$ let $C_i$ be the union of all rows avoiding $i$, a row of the family. It omits $j$ precisely when the column of $j$ is contained in that of $i$. Thus all the $C_i$ are distinct. Choose a maximal column $i$. Its avoiding family is union-closed and has at least $m-d$ rows but fewer than $m$. By minimality some column covers at least half of it. Take a maximal column $j$ above such a column. The $n$ rows consisting of the top row and all $C_v$ with $v\ne j$ contain $j$. At most one of these avoids $i$. Consequently
$$
 n+\lceil (m-d)/2\rceil\le d+1 .
$$
The resulting upper bound on $n$ is at most 2 for $5\le m\le8$ and at most 7 for $9\le m\le30$. This proves the required reduction. See [ShortColumns](../formal/Frankl/ShortColumns.lean).

## 2. Two nested sets of columns

Let $W=V\cup\{i\}$ with $i\notin V$, and write $A=P_V$, $B=P_W$, $x=|A|/m>0$, $y=|B|/m$, $d=2^{|V|}/m$. Assume $|B|\ge10$. Then
$$
 F(x,y)=\tfrac32 y+2x+y\log y-(1-y)\log(1-y)+2(1-y)\log x<\log d .
 \tag{3}
$$

Indeed, group the rows outside $B$ by their part off $V$. For a fixed such pattern the traces on $V$ are union-closed and stable under unions with $A$. If their number is $e>0$, the [relative inequality](README.md) gives a total size at least $e(2\log |A|-\log e)/2$. Use $e\le m(1-y)$. The rows in $B$ contribute exactly $w(B)-m(y-x)$ incidences on $V$. Twice the total number of incidences on $V$ is at most $|V|m$. Thus
$$
 2w(B)-2m(y-x)+m(1-y)\big(2\log(mx)-\log(m(1-y))\big)
 \le |V|m ,
$$
with the last term zero at $y=1$. Substitution of (2) gives (3). See [PairedRows](../formal/Frankl/PairedRows.lean).

### Eight affine consequences

For each row of the next table and $d\in[d_0,d_1]$,
$$
 x+\lambda(y-x)< t,\qquad t=u+vd .
 \tag{4}
$$
All decimals denote exact rationals.

| $d_0$ | $d_1$ | $u$ | $v$ | $\lambda$ |
|---:|---:|---:|---:|---:|
| 2 | 2.5 | 0.3781 | 0.0754 | 0.448 |
| 2.5 | 3 | 0.4019 | 0.0658 | 0.457 |
| 3 | 3.5 | 0.4228 | 0.0588 | 0.462 |
| 3.5 | 4 | 0.4402 | 0.0538 | 0.463 |
| 4 | 5 | 0.4636 | 0.0482 | 0.444 |
| 5 | 6 | 0.4888 | 0.0431 | 0.406 |
| 6 | 7 | 0.5073 | 0.04 | 0.344 |
| 7 | 8 | 0.5191 | 0.0383 | 0.258 |

We give the full interval test. Put $T=1/\ln 2$, $T_-=1.44269$, $T_+=1.4427$, so $T_-<T<T_+$. Write $a=u+vd_0$, $b=u+vd_1$, and
$$
 g(t)=F(t,t)=\tfrac72 t+2\log t-J(t)-J(1-t).
$$
This function is concave. With $D=(d_0+d_1)/2$, check
$$
 g(a)\ge\log D+T_-(d_0-D)/D,\qquad
 g(b)\ge\log D+T_+(d_1-D)/D.
$$
By comparison with the tangent to $\log d$ at $D$, this gives $g(t)\ge\log d$ throughout the interval.

Suppose (4) fails. Put $k=\lambda/(1-\lambda)$, $\delta=y-t$, $s=1-y$, $p=a-k(1-a)$, and $H=p+ks$. Then $\delta\ge0$ and $x\ge t-k\delta\ge H>0$. The tangent inequality $\log z-\log w\ge T(z-w)/z$ for $z,w>0$ gives
$$
 \begin{aligned}
 y(\log y-\log t)&\ge T\delta,\\
 s(\log(1-t)-\log s)&\ge sT\delta/(1-a),\\
 H(\log x-\log t)&\ge -kT\delta.
 \end{aligned}
$$
The second line includes $s=0$ by continuity. In the third, use $H\le x$ when the log difference is negative. Expanding (3) gives
$$
 H(F(x,y)-g(t))\ \ge\
 \delta\big[A H+s(h H-2kT_+)\big],
\qquad
 A=\tfrac32-2k-\log(b/(1-b))+T_-,\quad h=T_-/(1-a).
 \tag{5}
$$
For each row, $p>0$ and the bracket is nonnegative on $s\ge0$. Its constant, linear and quadratic coefficients are $Ap$, $Ak+hp-2kT_+$ and $hk$. Check that the first two are nonnegative or that the discriminant is nonpositive, with $hk>0$ in both cases. This contradicts (3). [PairSlope](../formal/Frankl/PairSlope.lean) and [PairLines](../formal/Frankl/PairLines.lean) prove the test. [PairWindows](../formal/Frankl/PairWindows.lean) checks all eight rows using rational bounds on the logs proved by integer powers.

## 3. Bounds at a deletion

Use the [minimum-shadow split](signed.md#2-which-increments-suffice) on $W$, deleting $i$ and retaining $V$. For this section $X=|A|$, $Y=|B|$, $N=2^{|V|}$ and $\rho=2N/Y$. In all applications, inequalities on $\rho$ are used after multiplication by $Y$, even if $Y=0$.

For each pair $(L,r)$ in the next table we have
$$
 \rho\ge L\quad\Longrightarrow\quad K(B)-K(A)\le (4-r)(Y-X).
 \tag{6}
$$

| $L$ | $r$ |
|---:|---:|
| 7.5 | 3.5106 |
| 8 | 3.5694 |
| 8.5 | 3.6225 |
| 9 | 3.6706 |
| 10 | 3.7536 |
| 10.5 | 3.7894 |
| 11 | 3.8218 |
| 11.5 | 3.8511 |
| 12 | 3.8774 |
| 12.5 | 3.9011 |
| 13.5 | 3.9416 |
| 14.5 | 3.9734 |
| 15 | 3.9866 |
| 16 | 4 |

The last pair is the earlier sparse bound. For the rest assume $\rho<16$, $Y>X$ and the upper shadow has relative size greater than $1/11$, since the [small shadow argument](signed.md#41-shadow-at-most-111) otherwise suffices. Use the fifteen intervals $[l,h]$ for $X/(Y-X)$ in [Section 5 of the 9/5 proof](signed.md#5-the-remaining-local-estimates). With the applicable cap $D$ there at score parameter $3/2$, check at $z=L,22$ that
$$
 \tfrac52+\log z-h\log(1+1/h)-D(1+h)z/2\ \ge r .
$$
Concavity in $z$ and the same score calculation prove (6). See [PairRates](../formal/Frankl/PairRates.lean). We also use the earlier bound
$$
 \rho\ge8\quad\Longrightarrow\quad K(B)-K(A)\le .13(Y-X)+.074X .
 \tag{7}
$$

The unrestricted score bound P at $3/2$ gives a different estimate
$$
 K(B)-K(A)\le (Y-X)/2 + N(J(Y/N)-J(X/N))+.03N .
 \tag{8}
$$
Indeed the upper face after removing the column has $Y-X$ rows. Twice its total size is at least $(\log N+3/2)(Y-X)-.03N$. Add back the column and use the definition of $K$.

For each tuple $(L,U,i,P_1,P_2,P_3)$ in the next table, (8) implies
$$
 L\le\rho\le U\quad\Longrightarrow\quad K(B)-K(A)\le P_1 X+P_2 Y+P_3 N .
 \tag{9}
$$
Here $i$ is a positive integer indexing a tangent. Use a lower tangent to $J$ at $1/i$ for $X/N$ and its upper chord on $[2/U,2/L]$ for $Y/N$. The tests are
$$
 P_1\ge\log i-\tfrac12-T_-,\qquad
 \frac{2}{z}\big(\tfrac12-P_2-\log(z/2)\big)\le P_3-.03-T_+/i
 \quad(z=L,U).
$$
They include $X=0$. See [SliceChange](../formal/Frankl/SliceChange.lean), [SliceChords](../formal/Frankl/SliceChords.lean) and [SlicePlanes](../formal/Frankl/SlicePlanes.lean).

| $L$ | $U$ | $i$ | $P_1$ | $P_2$ | $P_3$ |
|---:|---:|---:|---:|---:|---:|
| 6 | 7.5 | 5 | 0.37927 | 0.2028 | -0.1107 |
| 6 | 8 | 5 | 0.37927 | 0.1602 | -0.09651 |
| 6 | 9 | 5 | 0.37927 | 0.085 | -0.07143 |
| 6 | 9 | 6 | 0.6423 | 0.085 | -0.11952 |
| 6 | 10 | 6 | 0.6423 | 0.0205 | -0.09803 |
| 7.5 | 8.5 | 5 | 0.37927 | -0.0526 | -0.0426 |
| 8 | 8.5 | 5 | 0.37927 | -0.1007 | -0.03128 |
| 8 | 10.5 | 7 | 0.86469 | -0.2446 | -0.07774 |
| 8 | 12.5 | 8 | 1.05731 | -0.3554 | -0.07581 |
| 8 | 13.5 | 9 | 1.22725 | -0.402 | -0.08419 |
| 8 | 14.5 | 10 | 1.37927 | -0.444 | -0.08972 |
| 8.5 | 9 | 6 | 0.6423 | -0.1857 | -0.05937 |
| 9 | 20 | 6 | 0.6423 | -0.7273 | 0.06099 |
| 10 | 20 | 6 | 0.6423 | -0.8219 | 0.07045 |
| 10 | 20 | 7 | 0.86469 | -0.8219 | 0.0361 |
| 10.5 | 11 | 7 | 0.86469 | -0.4831 | -0.03231 |
| 10.5 | 24 | 9 | 1.22725 | -0.9646 | 0.01361 |
| 11 | 11.5 | 7 | 0.86469 | -0.548 | -0.02051 |
| 11.5 | 12 | 7 | 0.86469 | -0.6114 | -0.00949 |
| 12 | 12.5 | 8 | 1.05731 | -0.6719 | -0.02517 |
| 12 | 24 | 8 | 1.05731 | -1.0849 | 0.04367 |
| 12.5 | 14.5 | 8 | 1.05731 | -0.8054 | -0.00381 |
| 12.5 | 14.5 | 9 | 1.22725 | -0.8054 | -0.02384 |
| 12.5 | 24 | 8 | 1.05731 | -1.1208 | 0.04666 |
| 12.5 | 24 | 9 | 1.22725 | -1.1208 | 0.02663 |
| 13.5 | 15 | 9 | 1.22725 | -0.8866 | -0.0124 |
| 13.5 | 24 | 9 | 1.22725 | -1.1875 | 0.03218 |
| 14.5 | 16 | 10 | 1.37927 | -0.985 | -0.0151 |
| 14.5 | 24 | 10 | 1.37927 | -1.2483 | 0.02122 |
| 15 | 24 | 10 | 1.37927 | -1.2767 | 0.02359 |

## 4. Retaining three consecutive faces

Choose $k$ with $2m\le N=2^k\le4m$. Strict failure and the bound on $2w(P)$ in Section 1 imply that the support size exceeds $\log m+7/2$, hence is at least $k+2$. From the full support, successively delete a column of minimum shadow, retaining the rows supported on the remaining columns. At each deletion down to dimension $k+2$ the reciprocal density is at least $2^{k+3}/m\ge16$. By (6), $K(P)\le K(C)$ for the resulting family $C$.

Make two more such deletions to $B$ and then $A$. Write $X,Y,Z$ for the row counts of $A,B,C$, and $a,b,c$ for their values of $K$. Put $R_1=2N/Y$ and $R_2=4N/Z$. Suppose $c\ge m/3$. We have $R_2\ge8$. Also $6Y\le2N$, since a violation implies $Y>2m/3>10$, contradicting [the one-face bound](signed.md#1-the-sign-restriction-on-every-subground) with parameters $(2/3,6)$. These are admissible by $\log6\le 13/5$ and $\log3\le8/5$.

We check $X\ge10$. Otherwise $a\le4.6$. Indeed for $X\le4$ use $E(A)\ge4(X-1)$, and for $5\le X\le9$ use $2w(A)\ge8X-12$ and the upper chord of $J$ from 5 to 9, as in [the 9/5 proof](signed.md#3-from-these-increments-to-the-theorem). By (7), $c-b\le .13Z-.056Y$.

* If $2N\le8Y$, use (9) with $(L,U,i)=(6,8,5)$. Then $c\le 4.6+.37927\cdot9+(.1602-.056+.13-2\cdot .09651)m<m/3$.
* If $2N\ge8Y$ and $Y\le2m/3$, use (7) twice. Then $c\le4.6+(.13+.074\cdot2/3)m<m/3$.
* If $2N\ge8Y$ and $Y\ge2m/3$, then $4N\ge16Y\ge10.5Z$. By (6), $c-b\le .2106(Z-Y)$. Hence $c\le4.6+(.13\cdot2/3+.2106/3)m<m/3$.

Each strict comparison uses $m\ge31$. So all three counts are at least ten. By (2), $a\le X/2$, $b\le Y/2$, $c\le Z/2$. This implies $Z\ge2m/3$. Also $c\le .444Y+.13m$, hence $Y\ge .4m$. We have proved
$$
 (N/m,R_1,R_2)\ \in\ [2,4]\times[6,20]\times[8,24].
 \tag{10}
$$
See [AdjacentRows](../formal/Frankl/AdjacentRows.lean).

## 5. Twenty-two linear calculations

Each row below specifies a closed box $[d,D]\times[L,U]\times[l,h]$ in (10). The last column gives a list of inequalities sufficient to contradict $c\ge m/3$.

* `lo` and `hi` denote $dm\le N$ and $N\le Dm$. The pairs `al au` and `bl bu` denote $LY\le2N\le UY$ and $lZ\le4N\le hZ$ in the same order.
* `mid` means $b\le Y/2$. The two inequalities `fst` and `snd` are (4) multiplied by $m$ on the intervals $[d,D]$ and $[2d,2D]$. Use $(X,Y,N)$ for the first and $(Y,Z,2N)$ for the second.
* `az` and `bz` mean (6) at the respective lower endpoints $L,l$. The notation `ap5` means (9) on $[L,U]$ at $i=5$, and `bp7` uses $[l,h]$ at $i=7$, with the other indices read the same way. As before the smaller cube sizes are $N,2N$ respectively. In each first-step estimate use $a\le X/2$.

| $d$ | $D$ | $L$ | $U$ | $l$ | $h$ | Inequalities |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 2.5 | 6 | 20 | 8 | 10.5 | lo mid snd bu bp7 |
| 2 | 2.5 | 6 | 8.5 | 10.5 | 11 | mid snd bu bz bp7 |
| 2 | 2.5 | 6 | 8.5 | 11 | 11.5 | mid snd bu bz bp7 |
| 2 | 2.5 | 6 | 8.5 | 11.5 | 12 | mid snd bu bz bp7 |
| 2 | 2.5 | 6 | 7.5 | 12 | 24 | mid fst au ap5 bz bp8 |
| 2 | 2.5 | 7.5 | 8.5 | 12 | 12.5 | fst az ap5 bu bz bp8 |
| 2 | 2.5 | 7.5 | 8.5 | 12.5 | 24 | hi fst az ap5 bz bp8 |
| 2 | 2.5 | 8.5 | 20 | 10.5 | 24 | hi fst al az bz bp9 |
| 2.5 | 3 | 6 | 20 | 8 | 12.5 | lo mid snd bu bp8 |
| 2.5 | 3 | 6 | 8 | 12.5 | 14.5 | mid fst au ap5 bz bp8 |
| 2.5 | 3 | 8 | 8.5 | 12.5 | 14.5 | fst au az ap5 bz bp9 |
| 2.5 | 3 | 8.5 | 9 | 12.5 | 14.5 | fst az ap6 bu bz bp9 |
| 2.5 | 3 | 6 | 9 | 14.5 | 24 | mid fst au ap5 bl bz |
| 2.5 | 3 | 9 | 20 | 12.5 | 24 | hi fst al az bz bp9 |
| 3 | 3.5 | 6 | 20 | 8 | 13.5 | lo mid snd bu bp9 |
| 3 | 3.5 | 6 | 9 | 13.5 | 24 | lo fst au ap6 bz bp9 |
| 3 | 3.5 | 9 | 20 | 13.5 | 15 | fst az ap6 bu bz bp9 |
| 3 | 3.5 | 9 | 20 | 15 | 24 | hi fst az ap6 bz bp10 |
| 3.5 | 4 | 6 | 20 | 8 | 14.5 | lo mid snd bu bp10 |
| 3.5 | 4 | 6 | 10 | 14.5 | 24 | lo fst au ap6 bz bp10 |
| 3.5 | 4 | 10 | 20 | 14.5 | 16 | fst al az ap6 bu bp10 |
| 3.5 | 4 | 10 | 20 | 16 | 24 | hi fst az ap7 bz |

For clarity, move all terms to the left of $\le0$ and treat strict inequalities as weak. In each box solve for positive multipliers giving coefficients $(0,0,0,0,0,1)$ on $(N,X,Y,Z,b,c)$. The coefficient on $m$ left over gives $c\le \gamma m$ with
$$
 \gamma\le \frac{50438476395831459}{151726171105100000}<\frac13.
$$
The [reproduction program](check_pairs.py) solves these systems over the rationals and verifies every product and sum against the original rows. The [transcript](check_pairs.txt) lists all the multipliers. Coverage can be checked by cutting each axis at every displayed endpoint and checking the resulting 240 closed cells. [PairCases](../formal/Frankl/PairCases.lean) proves $c<m/3$ directly in every box. [PairCover](../formal/Frankl/PairCover.lean) covers (10) by successive splits.

This contradiction yields $K(P)<m/3$, proving (1) by [AdjacentBound](../formal/Frankl/AdjacentBound.lean). Adjoining the empty set preserves union closure and strict failure and leaves $w(P)$ unchanged. This gives the augmented version as well. [ElevenSixths](../formal/Frankl/ElevenSixths.lean) includes the integer comparisons and the two bounds at 731 rows.
