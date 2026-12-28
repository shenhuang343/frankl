# A conditional lower bound of 653 members

**AI research draft without independent human peer review.** [中文证明](weighted-zh.md) · [Checker](weighted.cjs) · [Arithmetic](verification.md) · [Integer log](weighted-exact.txt)

**Statement.** With the inputs specified in [the proof starting from fourteen points](range.md), every finite union-closed family with nonempty union in which all degrees are strictly below half the family size has at least **653 members**. At least three distinct nonzero incidence columns have degree at least **326**. The unrestricted conjecture remains open.

The [fixed fifteen-column argument](fifteen.md) uses the weighted estimates here to reach 653 without the external fifteen-point theorem.

The previous step gives at least 641 rows and at least 16 distinct nonzero columns. The [upstream assumptions](upstream.md) include the fourteen-point theorem, the conditional fifteen-point calculation and their local inputs. We use the [row estimate and parity reduction](README.md), [triangle comparison](triples-zh.md), [structure of complete edges](directions-zh.md) and [high-entropy estimates](advance.md) from the preceding stages. The entropy product inequality follows from the [formalized quantitative version](golden.md).

Assume there is a strict counterexample with at most 652 members. Minimize the number of rows, then the number of columns, and normalize to include the empty row. It remains to exclude
$$
 m\in\{641,643,645,647,649,651\},\qquad M=651,\qquad n\ge16 .
$$

## 1. Which prefix to use

Let $X,Y$ be independent draws from the tilted law, $Z=X\cup Y$, $H_I=H(X_I)$ and $G_I=H(Z_I)-\lambda H_I$. Here $I$ is a list of at most three columns and $\lambda=\phi(1-p)$. Fix a number $H_0$ for each parameter box. For selected tests replace the quantity $G_I$ by
$$
 G_I^*=G_I-d(H_0-H_I)_+,\qquad d=.00132 .
$$
Keep $G_I^*=G_I$ for the other tests. Include the empty list with value zero. In the three-column comparison, take a list attaining $\Gamma^*=\max_I G_I^*$ over the lists used in the tests and the empty list. Make this choice before ordering the remaining positions.

* Modes 0 and 1 keep their previous choices and use $H_0=0$. An unchanged three-column comparison can also use $H_0=0$.
* If $.380\le p\le.445$ and the comparison threshold $C$ is at least $.200$, the unchanged comparison can take $H_0=.930$. Diameter elimination only needs pairs with distance $D>C$ and triangles with all three sides above $C$. The signed comparison only needs triples with longest side above $C$. In the other cases use $\Gamma^*\ge0$. On the required nonempty lists the longest side gives
$$
 H_I\ge H(1-p-D,D,D,p-D)\ge.930.
$$
The entropy on the right is concave in $(p,D)$. The checker tests the four vertices of $.380\le p\le.445,\ .200\le D\le p$. The extensions in the mean range keep the same $C$.
* For comparisons 12 and 13 take $H_0=1.500$. Use the original pair test in diameter elimination and the adjusted triple test. For 13 signed comparisons take $H_0=1.700$ and adjust every triple test, including repetitions. See the [record](weighted-exact.txt) for the indices. Comparisons 12, 13 and 89 use the [earlier amendments](advance.md) only within their specified ranges. Comparison 89 uses the Gram correction. `reserveFor` checks which parameters are in use.

The averaging proof only needs a common nonnegative upper bound on the gain inserted at each pointwise test. For the signed comparison the tested left side is nonincreasing in its nonnegative argument. We test at $\max(0,G_I^*)$ in place of $G_I$, using `minT` in [the original algorithm](triples.cjs) for the zero option. For small support we test the adjusted triple gain directly. More explicitly, if $T$ is a tangent upper bound for the input entropy and $T_-$ is a lower bound on this tangent throughout the cell, then $\lambda\ge d$ gives
$$
 -\lambda H_I-d(H_0-H_I)_+
 \ \ge\ -\lambda T-d(H_0-T_-)_+ .
$$
The left side is the minimum of two nonincreasing affine functions of $H_I$. Use $T$ first and then decrease the argument in the penalty to $T_-$. The program takes the central tangent value minus the sum of absolute slopes times radii as $T_-$. It subtracts a constant from the original affine bound. Once the pointwise tests pass, averaging and elimination proceed unchanged.

## 2. Accounting for the middle positions

Choose a [free set of seven](../free/README.md) from 13 columns outside $I$. Read $I$ first and those seven positions last. This leaves at least six middle positions. Count distinct columns if a list has repetitions. Write $b,b'$ for the conditional input and output entropies in a step and $\Delta=b'-\lambda b\ge0$. With the previous notation for $R_*,D_J$ the target is
$$
 M\{G-G_I+R_*+D_J+G_I-G_I^*\}>T_* .
$$
The value $T_*$ returned by `env` already uses the lower bound from the comparison.

For each possible count $r$ of low-entropy positions we may choose whether to use the following argument with $a=.830$. Replace the contribution $M\Delta$ of each position after $I$ by $M\Delta+ab$. By the chain rule the total addition is $a(H(X)-H_I)$, where
$$
 H(X)=\log(mh)+1.78p+3.27W .
$$
Use the box upper bound for this expression. For adjusted lists, $Md\ge a$ gives
$$
 M(G_I-G_I^*)-a(H(X)-H_I)\ge-a(H(X)-H_0).
$$
The same prefix also permits the unmodified suffix estimate because $G_I\ge G_I^*$.

Let $f\ge0$ be a certified price per middle bit after deducting the amount already assigned to its mark. We count only six middle bits. The empty list gives three more, so require $3f\ge aH_0$. An unadjusted pair in the small-support test gives one extra bit and $H_I\ge.930$. Use 1.500 if $f\ge a(1.500-.930)$ and lower the credited amount to .930 otherwise. A lower credit is valid for the adjusted triples too. If the three extra bits for the empty list would be insufficient, omit the addition for this estimate.

### A price per middle bit

There is no extra zero-history guarantee here. On each entropy interval $[x,y]$ of width $.00025$, use the [scalar lines](proof-zh.md) with $d'=0$ to obtain $z\ge0$ with $\Delta\ge zb$. Write $\eta=1/T$ for $T=8$ or 9 and $\bar\lambda$ for the upper bound on $\lambda$.

* For $x\ge.008$ use $Mzx+ax$.
* For $x<.008$ retain $M\eta b'$ and add $\min(0,[M((1-\eta)z-\eta\bar\lambda)+a]y)$. Count just the marked edge for this direction in the joint output estimate, together with its mark in excess of the amount already assigned. Section 4 shows why this edge needs no discount.

The minimum over these options, raised to zero if necessary, is `early`. In the [high-entropy calculation](advance.md) we may add $ax$ on the same interval. For the low-entropy bits simply discard the nonnegative $ab$.

## 3. Weighted estimate at low entropy

Write $h_2$ for binary entropy in nats. Let $x$ be the conditional absence probability given the input history and $x'$ an independent copy. Thus $b=\mathbb E h_2(x)$ and $\overline x=\mathbb E x\ge q=1-p$. Put
$$
 L(x,y)=xh_2(y)+yh_2(x)-h_2(xy),\qquad K_g(x)=\min\{h_2(x),g(1-x)\}.
$$
The [Gram expansion](../formal/Frankl/SignalGram.lean) and the diagonal identity give
$$
 L(x,y)=\sum_{k\ge1}\frac{(x-x^{k+1})(y-y^{k+1})}{k(k+1)},\qquad
 L(x,x)=(1-x)\big[(1+x)\log(1+x)+(1-x)\log(1-x)\big].
$$
Use continuous values at the endpoints.

For $t>0,\ A>D>0$, verify on $[0,1]$ that
$$
 L(x,x)\le (x+t h_2(x))\big[A h_2(x)-(A-D)K_g(x)\big].\tag{1}
$$
The two factors are nonnegative. Replace $x$ in the first factor by $x\,1_{\{x<1\}}$, valid since both sides vanish at 1. Call the resulting factors $u,v$. By Cauchy–Schwarz and the arithmetic-geometric mean inequality,
$$
 2L(x,y)\le2\sqrt{L(x,x)L(y,y)}\le u(x)v(y)+u(y)v(x).
$$
If $\mathbb E u(x)\le U$, writing $k=\mathbb E K_g(x)$ gives
$$
 b'\ge\mathbb E h_2(xx')\ge 2\overline x b-U\big[Ab-(A-D)k\big].
$$
Set $Q=1-p_+$ and $R=.38196 Q-\bar\lambda/(T-1)$. If $AU\le R$ then
$$
 \Delta\ge\eta b'+(1-\eta)(R-DU) k .\tag{2}
$$
Indeed $(1-\eta)2\overline x-\lambda\ge(1-\eta)R$ and the discarded term $(1-\eta)(R-AU)(b-k)$ is nonnegative. The [formal proof](../formal/Frankl/WeightedBit.lean) includes this finite-law argument from (1) to (2).


### From the cap to a complete edge

Define $\mathcal H(a,b)=(a+b)\log(a+b)-a\log a-b\log b$. The homogeneous version of $K_g$ is $\min(\mathcal H(a,b),gb)$, with $a$ the absent mass and $b$ the present mass. It is superadditive since both components are superadditive. For weight $w\le w_*$ the edge mass ratio satisfies
$$
 b/a=F(s+w)/F(s)\ge v_*=\exp(-8.32w_*+3.27w_*^2).
$$
If $gv_*\ge\mathcal H(1,v_*)$, then every such edge retains the full $\mathcal H(a,b)$ since $\mathcal H(a,b)/b=\mathcal H(a/b,1)$ is nondecreasing in $a/b$. Within each history split the rows into complete edges and remaining single rows. Superadditivity therefore gives the input entropy price on every edge with the coefficient of $k$ in (2).

As in [the preceding trial procedure](proof-zh.md), start from a proposed price and obtain $b\le y$ by iterating the unmodified scalar lines. Write $P$ for the sum of thresholds of later low positions and $\tau$ for the upper bound on the weight still to be read, including the current bit. The argument for the missing side of ambiguous histories gives
$$
 \mathbb E[x\,1_{\{x<1\}}]\le y/\mathcal H(1,e^{-8.32\tau+3.27\tau^2})+.722P .
$$
This uses the direct bound on ambiguous mass in that argument, before replacing the mean absence probability by $Q$. Take $U$ equal to the right side plus $ty$. Use the best eligible coefficient with $AU\le R$ or the previous coefficient if stronger. If only the negative old coefficient is available, pay for it using $b\le y$ as before.

### Verification of (1)

Each of the twelve rows of `table` has five triples $(t,A,D)$. First check $gv_*\ge\mathcal H(1,v_*)$. In a subinterval $[l,r]$ of $[.001,1-10^{-7}]$, let $h$ be the smaller endpoint lower bound on binary entropy. The expression in brackets in the diagonal identity is nondecreasing since its derivative is $\log((1+x)/(1-x))$. Bound the left side above by $1-l$ times its upper bound at $r$. Bound the right side below by
$$
 (l+th)\left[Dh+(A-D)(h-g(1-l))_+\right].
$$
Bisect if the bounds overlap in the wrong order. The 60 tests have 30,689 terminal intervals in total.

* For $0<x\le.001$, use $\log(1+x)\le x$ and $\log(1-x)\le-x$ to get $L(x,x)\le2x^2$. The right side is at least $6D(1+6t)x^2$ since $h_2(x)\ge6x$.
* For $1-10^{-7}\le x<1$, the left side is at most $2(\log 2)(1-x)$, the right side at least $(1-10^{-7})[16A-(A-D)g]\,(1-x)$. The checker tests the constants for both tails. The endpoints 0 and 1 give equality directly.

## 4. Joint output entropy and the five-edge case

Let $C$ be the collection of low and middle positions that use a charge against the output entropy. Their retained $b'$ sum to at least the joint output entropy on $C$ given its complement. Remove the mass of the empty row in each output layer first. The homogeneous conditional entropy is nondecreasing in each mass since the corresponding partial derivative is the log ratio of total to individual mass. The divergence of the empty row is then used just once, in `env`. No complete edge has the empty row as an endpoint because singleton rows are impossible.

For the nonempty rows apply [the joint divergence and norm inequality](proof-zh.md), equation (3) in Section 5. Put $p'=1/(1-\eta)$. The gain from merging two blocks of norms $a,b$ is
$$
 g_\eta(a,b)=a+b-\|(a,b)\|_{p'}.
$$
First merge the charged low directions and then the charged middle directions. Each middle position takes only the gain from its marked edge. The two blocks containing its endpoints have norms at least the respective reference values of the endpoints. Monotonicity in each coordinate gives the full gain for that edge. Even when marks share the top row they take gains at different merge steps.

For low directions with six, seven or at least eight edges, use the [previous discounts](advance.md) for parallel edges. Divide ordinary base slack by the count $r$ of all low positions. For five edges use the following estimate.

### A weighted discount

Suppose a merge contains some parallel pairs $(a_i,b_i)$. Assign a positive weight $w'_i$ to each pair and put $q_i=(w'_i/\sum_j w'_j)^{1/T}$. Hölder's inequality gives $\sum q_i a_i\le\|(a_i)\|_{p'}$ and likewise for the other side. Monotonicity, homogeneity and superadditivity of $g_\eta$ give at least
$$
 \sum_i q_i g_\eta(a_i,b_i)
$$
for this merge. Other unpaired endpoints cannot weaken the bound.

The [order of the five bases](directions-zh.md) gives $L\subsetneq N\subsetneq B,C\subsetneq M_i$ and $B\cup C=M_i$. Select one column from each of $N\setminus L,B\setminus C,C\setminus B$. On these columns the codes of the bases are $0,1,3,5,7$. Assign weights $1,1,6,6,14$ in that order.

Use a uniformly random order on the charged low directions. For a fixed direction let $S'$ be the subset of the three representative columns that precede it. Representatives outside the merge directions can be inserted in the random order just for comparison. Two parallel edges already in the same block pair must agree in all representative positions outside $S'$. Thus the denominator may be enlarged to the total weight of all edges satisfying this necessary condition. Each of the empty and full subsets has probability $1/4$, and each of the six others has probability $1/12$. Average the eight cases separately for each edge. The checker takes the smaller discount factor for $L,N$, the smaller for $B,C$, and a separate one for the mark.

The set relations directly imply
$$
 s(B)+s(C)-[s(L)+s(N)]/2\ge s(M_i)=1-w_i .
$$
The shift with $\kappa=.800$ therefore uses no degree slack when there are five edges. With six use $\min(.800,2t/r)$ where $t$ is the row coefficient. Use the prices shifted by $+\kappa s/2$ for two lower bases and by $-\kappa s$ for two upper bases, then add $\kappa(1-w_i)$. We can also use the unshifted sum and take the larger lower bound.

## 5. Total weight of the low positions

Use the [previous backward selection](advance.md) with the same nonincreasing thresholds for every branch of a box,
$$
 (.037,.037,.037,.036,.035,.032,.026).
$$
The weights of the $r$ selected positions are nondecreasing in selection order. Any unselected positions use the next threshold. The method below is chosen only after $r$ is known.

Write $\omega$ for the sum of the $r$ weights. On $\omega\in[l,u]$, if the upper endpoint of the current weight at position $j$ is $v$, use $\tau=\min(jv,ju/r)$. The lightest $j$ have mean weight at most the mean of all $r$ weights.

Increase the mark slack by $\rho w_i$ on these positions and $\lambda_*w_i$ elsewhere, with $0\le\rho\le\lambda_*$. Let $L_*$ be the common lower bound on $\ell(w)+\lambda_* w$. In addition to the individual adjusted marks of the low positions we can count
$$
 (16-r)L_*-\lambda_*+(\lambda_*-\rho)l .
$$
Indeed the total addition was just $\lambda_*-(\lambda_*-\rho)\omega$. The separate use of a mark in the middle positions deducts $L_*$. For $r=0$ set $\lambda_*=0$ and omit the weight partition.

## 6. Finite choices and conclusion

Use the [same starting cover](advance.md) of 1,797 boxes with index 368 split into five parts. At index 891 change the row coefficients to `alternate` while retaining $B=5.94$. Check them by the same integer inequalities. The optimization that found these numbers is outside the verifier.

For each active box and each $r$ try the methods in the following table in order. $G$ is the mesh denominator for both weight and score. Columns 4 through 7 in the header specify the corresponding $\lambda_*$ for that number of low bits. Always use zero for $r<4$. Each method separately gives a valid bound.

| Method | $G$ | $T$ | 4 | 5 | 6 | 7 | Split total weight |
|---|---:|---:|---:|---:|---:|---:|---|
| 1 | 100 | 9 | .900 | .900 | .900 | .900 | No |
| 2 | 200 | 9 | .850 | .850 | .850 | .850 | No |
| 3 | 400 | 9 | .500 | .800 | 1.250 | 1.250 | Yes |
| 4 | 500 | 8 | .800 | .800 | 1.200 | 1.200 | Yes |
| 5 | 500 | 9 | 1.350 | 1.350 | 1.350 | 1.350 | Yes |

Without a split use $[0,1]$ and $\rho=\lambda_*$. Otherwise use endpoints $0,.53,.60,.66,.72,.78,.86,1$. In the first interval use $\rho=\lambda_*$ and in later ones $\rho=(\lambda_*-3(l-.48))_+$. A method succeeds only if it covers every interval. When `lowest` decreases the trial price, its lower endpoint is always a certified lower bound.

The [record](weighted-exact.txt) covers all 1,801 boxes. Each either has $T_*<0$ or strictly exceeds $T_*$ in all eight cases $r=0,\ldots,7$. This excludes the six listed odd sizes. Parity then gives the lower bound 653. The [third-degree deletion argument](proof-zh.md) gives $2c+1\ge653$ for the third-largest degree $c$, so $c\ge326$.

**Another structural consequence.** Fix any base $A$ of direction $i$. The number of distinct traces outside $A$ of the rows missing $i$ equals the number $k_A$ of bases containing $A$. Indeed $X\cup A$ is a base for every such $X$ and every base containing $A$ occurs in this way. Hence there are at most $2^{|A|}k_A$ missing rows. If there are at least 321 and the direction has five edges, each base has at least seven points. This has a [separate Lean proof](../formal/Frankl/BasePattern.lean) and is not needed for the numerical conclusion.

**Verification boundary.** The [weighted finite-law step](../formal/Frankl/WeightedBit.lean) assuming (1) and [prefix algebra](../formal/Frankl/PrefixReserve.lean) are formalized. The interval calculations, edge mergers, full translation from families to constraints and complete conditional statement still require independent verification.
