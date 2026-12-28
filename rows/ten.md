# A 701-member bound without invoking a fifteen-point exclusion

[From 653 to 701 in one interval on fifteen columns](bridge.md) · [十五列只算一个区间](bridge-zh.md) · [Checks](verification.md#one-interval-on-fifteen-columns)

**AI research draft without independent human peer review.** [中文](ten-zh.md) · [Projection proof](orders.md) · [Suffix record](ten-suffix.txt) · [Rational audit](ten-audit.txt) · [Reproduction](verification.md#rank-tails-and-fifteen-edges)

**Theorem.** If every element of a finite union-closed family with nonempty union occurs in strictly fewer than half its members, then the family has at least **701 members**. At least three distinct nonzero incidence columns have degree at least **350**. In particular Frankl's conjecture holds through 700 members, subject to the written arguments and computational certificates in this draft. The general case remains open.

The [earlier derivation at 701](lift.md) used a fifteen-point exclusion. Here the fifteen-column calculation is performed in the required size interval. The dependence on the entropy inequalities and on the verified ranges of the local comparisons remains. The [653 preprint](https://hexagonmath.org/2612.10096v1) and [685 extension](seventh.md) give the preceding intervals.

## 1. Separation by dimension

If there is a strict counterexample through size 700, minimize its row count $m$ and then its number $n$ of columns, keeping the empty set. By [the minimality reduction](README.md) and [the 685 proof](seventh.md),
$$
 685=m_0\le m\le M=699,\qquad m=2D+1,\qquad 15\le n\le D.
$$

* For $n\ge16$ the [empty-row tilt and conditional entropy calculation](lift.md) covers exactly this range. Its numerical lower bound on the dimension holds by this case split. The larger-column calculation uses the five-edge theorem.
* For $n=15$ the [intersection-order argument](orders.md) uses the same minimum and $m\ge685$ to give at least ten complete edges in every direction. Only $e=7,8,9$ need to be excluded after [the seven-edge theorem](stopped.md). The extra cases through $e=14$ in that argument are optional here.

This order of proof uses no assertion about all sizes on fifteen points. Nor does it use a 701-member input to bound the number of edges.

## 2. A single seven-position suffix

Use the [seven-position proof](seventh.md#3-seven-free-positions) with $m_0=685$, $M=699$, fifteen columns and no additional dimension credit. The empty numerator is $1.46$, all other numerators are $F(s)=\exp(-1.78s-3.27s^2)$, with mean $h$. For any prefix $I$ of at most three columns, at least twelve columns remain. The [free-set result through 750](../free/pairs.md) gives seven of these containing no nonempty row. Thus the all-zero history before the suffix consists only of the empty row. The [five middle positions](weighted.md#2-accounting-for-the-middle-positions), [triple comparisons](triples-zh.md), empty-row correction, total entropy checks and [feedback steps](lift.md#3-keeping-all-other-contributions) have the same hypotheses as before. As in the seven-edge proof, forgo any further nonnegative prefix credit and test the full target $T_*$.

Take the thresholds in reverse reading order to be $(.037,.037,.037,.036,.035,.032,.026)$ except at index 1625 below. If $r>0$ positions have low conditional entropy, retain **ten** edges in each direction that uses the edge argument, including its mark. Ignore extra edges. For a fixed edge and $j$ earlier positions in the random merging order, at most $2^j$ retained edges can share its pair of blocks. For each other retained edge, at least one prescribed different position must already have been merged. Its chance of sharing is at most $j/(r-1)$ when $r>1$. Dummy operations cannot increase the probability. Put
$$
 d_{10}=\frac1r\sum_{j=0}^{r-1}
 \psi_\eta\!\left(\min\{2^j,1+9j/(r-1)\}\right),
$$
where $\psi_\eta$ interpolates $k^{-\eta}$ linearly at positive integers, $\eta=1/T$, and $d_{10}=1$ for $r=1$. Convexity and monotonicity give the discount as in the [parallel-edge estimate](advance.md).

For each weight cell and trial coefficient $\alpha$, use the lower bound on the ordinary price
$$
 E_{10}(s,w)=\frac{\max(\alpha,0)}{h_+}\mathcal H(F(s),F(s+w))
 +d_{10}g_\eta(V(s),V(s+w))+\frac{c_0-J(s)}r .
$$
Here $\mathcal H$ is homogeneous binary entropy, $g_\eta$ the two-coordinate norm deficit and $V,J,c_0$ the row quantities of the [basic estimate](proof-zh.md#2-熵与行上的余量). Use nine times this lower bound and the separately priced mark at $s=1-w$. There is no transfer from the degree term. For $\alpha<0$ keep the loss using the upper bound on the conditional entropy once per position. Each ordinary row contributes its slack at most once per direction. The [joint merging argument](weighted.md#4-joint-output-entropy-and-the-five-edge-case) therefore applies to each subset required by the feedback rule. When $r=0$ only the high-entropy and other non-edge contributions are used.

## 3. One additional split

Keep the [earlier cover](lift.cjs) and comparison parameters. Split the original box 1625,
$$
 .437\le p\le.444,\qquad .200\le h\le.215,\qquad .187\le W\le.218,
$$
at $h=.214$. Both children use mode 16, comparison identifier 14 and entropy reserve $1.500$. In each, use thresholds $(.044,.044,.044,.036,.035,.032,.026)$. The row parameters $(c,A,B,t,z,u,v,r_0)$ in units of $10^{-8}$ are

~~~text
-523941707 1287853441 600000000 1162471101 651842112 242515507 -1161646377 360006707
-520243960 1282295664 600000000 1092399256 642255526   -778282 -1161646377 345720882
~~~

All additional row coefficients vanish here. The quadratic coefficient stays at 6. The same comparison is valid on both subboxes. In a trial without this split the case $r=0$ failed with the old parameters. Increasing the number of edges cannot change a calculation with no low positions.

Of [1,816 boxes](ten-suffix.txt), 532 give a contradiction directly. The remaining 1,284 require eight checks each, for $r=0,\ldots,7$. Of these 10,272 cases, 2,506 are excluded by total entropy. The remaining 7,766 pass strict comparisons. The two methods of computing affine minima give identical records. The row streams from the two directed multiplication routines coincide. A [rational calculation](ten-audit.txt) checks the tilt correction and related quantities separately.

This excludes all eight odd sizes in the interval, giving $m\ge701$. If the third-largest degree on distinct columns is $c_3$, the [deletion argument](proof-zh.md#7-结论与度数) produces a strict counterexample with $2c_3+1$ rows. Hence $c_3\ge350$.

**Verification scope.** See [the order proof](orders.md#5-two-enumerations), the [boundary hypothesis](boolean.md#3-scope-of-verification) and the [formal guide](../formal/README.md). The computation and the passage from the entropy and projection arguments to the final theorem are not a complete Lean formalization.
