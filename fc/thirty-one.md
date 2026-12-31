# A density test at 31/128 and the gap below one quarter

**AI research draft without independent human peer review.** [中文](thirty-one-zh.md) · [Completeness](../formal/Frankl/ThirtyOneDensity.lean) · [Density gap](../formal/Frankl/ThirtyOneGap.lean) · [Exact check](check_thirty_one.py) · [Verification](verification.md#density-at-31128)

Mark a set $V$ of $n$ columns. Rows are finite sets. For a finite family $B$ write
$$
 \rho_V(B)=\frac{|B\cap 2^V|}{2^n},\qquad
 B_i=\{X\in B:i\in X\},\qquad B_{\bar i}=B\setminus B_i .
$$
Write $\langle P\rangle$ for the distinct unions of subfamilies of $P$, including the empty union. A row involving an outside column contributes nothing to the numerator of $\rho_V$.

**Theorem 1.** If $n\ge5$ and $\rho_V(\langle P\rangle)\ge31/128$, then every finite union-closed $H\supseteq P$ satisfies
$$
 \boxed{\ \exists i\in V,\qquad 2|H_i|\ge |H\cup\{\varnothing\}| .\ } \tag{1}
$$
This gives Frankl-completeness on the marked columns even with arbitrary outside columns. If $\varnothing\notin H$ the majority is strict. On nine marks, **124** internal unions now suffice in place of [128](endpoint.md). On ten marks the count falls from 256 to 248. These are sufficient counts. The [seven-column enumeration](seven-density.md) gives a smaller count in its own dimension.

**Theorem 2.** Suppose $H$ is finite and union-closed, $n\ge2$, and every marked column occurs in at most half the rows. Then
$$
 \boxed{\ \rho_V(H)\in [0,31/128)\ \cup\ \{1/4,1/2,1\}. \ } \tag{2}
$$
Thus the half-open interval $[31/128,1/4)$ forces a **strict majority**. At and above $31/128$ under the no-strict-majority hypothesis, all but at most four marked columns vary freely and the [four residual types](endpoint.md) exhaust the possibilities. In particular for $n\ge5$ the absence of a marked singleton forces a strict majority at this density. The density in (2) is that of $H$ itself. Arbitrary prescribed rows may extend to a full cube on which every column ties.

Neither theorem resolves the unrestricted union-closed sets conjecture. This argument uses the earlier [quarter proof](quarter.md), including its edge estimates, and the [endpoint proof](endpoint.md). It does not require an entropy estimate.

## 1. Choosing rows and weights

First prove completeness assuming $\rho_V(P)\ge31/128$. If any subground of at least two marks has density above $1/4$, the quarter theorem applies there. Otherwise take a smallest subground with at least five marks and density at least $31/128$, and rename it $V$. For $n=5,6$ rounding gives at least $8,16$ rows respectively, covered by the endpoint theorem. For $n\ge7$ select any $B\subseteq P\cap 2^V$ of exactly $31\cdot 2^{n-7}$ rows. Then
$$
 \rho_V(B)=31/128,\quad
 \rho_{V\setminus\{i\}}(B)\le31/128,\quad
 \rho_W(B)\le1/4\quad(2\le |W|<n,\ W\subset V). \tag{3}
$$
We only use (3) for deletions of at most five marks. The selected family need not be union-closed. Put $M=2^{n-1}$ and define
$$
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},
 \quad x_i=|B_i|/M,\qquad u_i=|\Gamma_i|/M.
$$
The deletion bound gives $u_i\ge x_i\ge31/128$. Use the weights
$$
 q_i=\min\left(\frac{23}{24},\ \frac{7x_i+17u_i}{12}+\frac1{48}\right).
$$
Thus $1/2\le q_i\le23/24$. The upward closures get more weight than the original occurrences. This creates the two gains in Section 4.

Fix $i\in V$ and set $U=V\setminus\{i\}$. Suppress $i$ from $B_i$ and $\Gamma_i$ to obtain $\xi$ and $R_i$. Write $\eta=B_{\bar i}$ and $[C]=|C|/M$ on $U$. Take any increasing $D\subseteq 2^U$ containing $R_i$. Set
$$
 h=[D],\qquad d_k=[D_k]-[D_{\bar k}],\qquad
 s=\sum_{k\in U} d_k,\qquad T=\sum_{k\in U}d_k^2 .
$$
The [single-face test](README.md#2-the-networks-and-their-cuts) suffices for completeness. As in [Section 1 of the quarter proof](quarter.md), replacing a test family by the complement of its reflection gives just such a $D$, preserving the column imbalances. We must prove
$$
 \sum_{k\in U} d_kq_k\ge q_i(1-h). \tag{4}
$$
Once this is shown, apply completeness to $\langle P\rangle$ inside $H\cup\{\varnothing\}$ to get (1).

[Selection](../formal/Frankl/ThirtyOneSample.lean) · [Faces](../formal/Frankl/ThirtyOneFaces.lean) · [Test](../formal/Frankl/ThirtyOneTest.lean)

## 2. A second direction and reflection

Write $d=d_j=\max_{k\in U} d_k$, take $e=\max_{k\ne j}d_k$ and set
$$
 y=s-d,\quad v=h-d,\quad w=h+d,\quad V_h=h(1-h),\quad W=s/2+T-2V_h.
$$
A two-column count gives $d+d_k\le1/2$ for $k\ne j$. In particular
$$
 0\le e\le \min(d,1/2-d),\qquad e\le y,\qquad
 d^2+e^2\le T\le d^2+ey. \tag{5}
$$
Both the lower bound here and the next estimate use a column **attaining** $e$. Let $\phi$ denote the minimum edge boundary divided by the size of the cube, as in the [binary profile](density.md). Take the two sections at $j$ with densities $v,w$, boundaries $s_0,s_1$ and squared imbalance sums $T_0,T_1$. We have $0\le v\le w\le1$, $s_0\ge\phi(v)$, $s_1\ge\phi(w)$, and
$$
 s\ge\phi(h),\qquad s_0+s_1=2y,\qquad
 W\ge\phi(2d)/8-d/2+d^2,\qquad
 4W\ge s-3V_h+d^2 . \tag{6}
$$
These are (10) and (11) of the [quarter proof](quarter.md). Here we strengthen the last estimate. Set $r=\max(h,1-h)-d$. Then
$$
 \boxed{4W\ge s-3V_h+d^2+e^2-(r-e)^2.} \tag{7}
$$
Indeed, expose $j$ and a column attaining $e$. With independent uniform signs $a,b\in\{-1,1\}$ their four conditional means for $f=1_D$ are $h+ad+be+abc$ for some $c$. The means at $(-1,-1)$ and $(1,1)$ give $d+e-h\le c\le1-h-d-e$, so $|c|\le r-e$. On each pair of opposite sections the original indicator is increasing and the reflected indicator is decreasing in the remaining coordinates. Harris's inequality there gives
$$
 \mathbb E f(X)f(U\setminus X)\le h^2-d^2-e^2+c^2.
$$
In the orthonormal expansion in products of signs, write $O$ for the total squared coefficient mass on odd levels. Twice $O$ equals $h-\mathbb E f(X)f(U\setminus X)$. Level one has mass $T$, and level $k\ge3$ enters $W$ with weight $k-2$. Hence $W\ge O-T$. Substituting $T=W-s/2+2V_h$ proves (7).

Two more bounds are
$$
 W\ge\frac{s+d}4-V_h,\qquad
 W\ge\frac s2-\frac54 V_h+\frac{d^2}4-\frac{3y}{20}-\frac{y^2}{30}. \tag{8}
$$
Each remaining imbalance is the average of two nonnegative section imbalances, so $T\ge d^2+(T_0+T_1)/4$. For a section with variance $V'$, boundary $s'$ and squared sum $T'$, use $T'\ge2V'-s'/2$ or
$$
 T'\ge 3V'/2-3s'/10-(s')^2/30 .
$$
The latter follows from $5V'+\beta^2\le s'+4T'$ by reflection at the largest section imbalance $\beta$, using $T'\le\beta s'$ and completing a square. Now $V_v+V_w=2(V_h-d^2)$ and $s_0^2+s_1^2\le4y^2$, giving (8).

There is one useful improvement at the centre. If $11/24\le w\le13/24$, then
$$
 s_1\ge\min(5/8,3/2-4d). \tag{9}
$$
Let $\beta$ be the largest imbalance in this upper section. Then $\beta\le2d$. If $\beta\le1/4$, use $4w(1-w)\le s_1+2T_1\le(1+2\beta)s_1$. For $1/4\le\beta\le3/8$ the smaller densities after one more split and reflection are $w-\beta$ and $1-w-\beta$, both at most $1/3$. Using $\phi(x)\ge2x$ there gives $s_1\ge1-\beta$. For $\beta\ge3/8$ both are at most $1/6$. The bound $\phi(x)\ge3x$ gives $s_1\ge3/2-2\beta$.

[Reflection](../formal/Frankl/ThirtyOneHarris.lean) · [Energies](../formal/Frankl/ThirtyOneEnergy.lean) · [Centre](../formal/Frankl/ThirtyOneCenter.lean) · [Second direction](../formal/Frankl/ThirtyOneShape.lean)

## 3. Counting the lower face twice

Keep the notation from Section 1 and put
$$
 m=h-x_i,\quad l=h-u_i,\quad z=[\eta]=31/64-h+m,\quad R=1/4-z,\quad
 N=\max(0,2h-15/16-(7m+17l)/12).
$$
Then $0\le l\le m\le h-31/128$, $0\le z\le31/128$ and $q_i=2h+1/48-(7m+17l)/12-N$. For $k\in U$ write
$$
 Y_k=\{X\subseteq U:\exists Z\in\eta_k,\ Z\subseteq X\},
 \qquad G_k=\{X\in D:X\cup\{i\}\in\Gamma_k\},
$$
$$
 L_k=z-[\eta_k]-[Y_k],\quad
 B'_k=z-\tfrac7{12}[\eta_k]-\tfrac{17}{12}([Y_k]+[Y_k\setminus D]),
 \quad \mu_k=d_k+[\xi_{\bar k}]-[G_k].
$$
The lower-face contributions satisfy $B'_k\le L_k\le z$ since $\eta_k\subseteq Y_k$. For $S\subseteq U$ of size $1\le p\le4$, the layer argument in [Section 3 of the quarter proof](quarter.md) gives
$$
 (2^p-1)\sum_{k\in S} L_k\le pR. \tag{10}
$$
For clarity let $a_b$ denote the normalized number of rows of $\eta$ meeting $S$ in $b$ marks. Let $c_b$ count such rows in the $Y_k$, summed over $k\in S$ with the same normalization. Then $ba_b\le c_b$, and $(p-b)c_b\le b c_{b+1}$ for $1\le b<p$ by inserting a missing mark. The multiplicity of the reverse operation is at most $b$ because it cannot remove $k$. These inequalities imply
$$
 p2^p\sum_{b=1}^p a_b\le(2^p-1)\sum_{b=1}^p(ba_b+c_b).
$$
This is [verified directly for the four sizes](../formal/Frankl/FourthSmallSets.lean). Now $2^pa_0\le1/4$ by deleting $\{i\}\cup S$, which yields (10).

**A joint bound.** When $S=\{j,k\}$, each row meeting $S$ just once belongs to at most one of $Y_j,Y_k$. The mass of such rows in $D$ is at most $[D_{\bar j}]+[D_{\bar k}]=h-(d+d_k)/2$. Thus
$$
 [Y_j\setminus D]+[Y_k\setminus D]\ge c_1-h+(d+d_k)/2 .
$$
Use $c_2\ge c_1\ge a_1$ and $c_2\ge2a_2$. Splitting according to whether $a_1\ge2a_2$ gives
$$
 7(a_1+2a_2)+17(2c_1+c_2)\ge\tfrac{130}3(a_1+a_2).
$$
Since $a_1+a_2\ge z-1/16$, we get
$$
 B'_j+B'_k\le P_2(d_k),\qquad
 P_2(b)=-29z/18+65/288+17(h-(d+b)/2)/12 . \tag{11}
$$

**Deletion of the largest direction.** For $t\le L_j$, put
$$
 \alpha=[\eta_{\bar j}],\quad b'_k=[\eta_{\bar j k}],\quad
 y'_k=[(Y_k)_{\bar j}],\quad L'_k=\alpha-b'_k-y'_k \quad(k\ne j).
$$
Then $2\alpha\ge z+t$ and $b'_k\le y'_k$. At most $[Y_j]/2$ of $\eta_j$ can omit $k$, since $Y_j$ is increasing. Therefore
$$
 [\eta_k]\ge b'_k+z-\alpha-[Y_j]/2\ge b'_k+z-3\alpha/2+t/2.
$$
Also $[Y_k]\ge2y'_k$ and $[Y_k\setminus D]\ge\max(0,y'_k-v/2)$. Substitution in $B'_k$ gives both bounds
$$
 B'_k\le b+2cL'_k,\qquad
 (b,c)\in\left\{\left(-17t/24,41/48\right),
 \left(17(2v-z-3t)/48,29/24\right)\right\}. \tag{12}
$$
In fact after multiplying by 12, the first excess over the claimed bound is at most $5(z+t-2\alpha)+27(b'_k-y'_k)/2$ and the second at most $37(z+t-2\alpha)/4+22(b'_k-y'_k)$. Apply the same layer argument on the smaller cube, retaining the normalization by $M$. For $S\subseteq U\setminus\{j\}$ of size $1\le p\le3$ the new right-hand side of (10) for $L'$ is $p(1/8-\alpha)$, by deleting $\{i,j\}\cup S$. Thus
$$
 (2^p-1)\sum_{k\in S}(B'_k-b)\le p c(R-t). \tag{13}
$$

[Two columns](../formal/Frankl/ThirtyOneLayers.lean) · [Deletion](../formal/Frankl/ThirtyOneRestrict.lean)

## 4. Upper-face bounds and gains

The upper-face proof in [Section 4 of the quarter argument](quarter.md) uses only $\xi\subseteq R_i\subseteq D$, upward closure of $G_k$, and the fact that $X\in R_i\setminus G_k$ implies $X\setminus\{k\}\in R_i$. The last property follows because any generating row in $B_i$ witnessing such an $X$ must miss $k$. It gives, with $\beta=[\xi_{\bar j}]$,
$$
 \sum_{k\in S}(\mu_k-l)\le m-l\quad(S\subseteq U),\qquad
 -1/2\le\mu_j\le l+\beta\le l+v/2 . \tag{14}
$$
For the sum, use $\mu_k=[D_k\setminus G_k]-[(D\setminus\xi)_{\bar k}]$. The rows outside $R_i$ cost at most $l$. For the remaining positive rows delete $k$, cancelling against the negative term unless the result lies in $\xi$. In that case the original row belongs to $R_i\setminus\xi$ and cannot be charged by another direction. The total available is $m-l$.

For $k\ne j$ write $\lambda=[D_{\bar j\bar k}]$. Then $d+d_k\le1/2-2\lambda$, and $[G_k]\ge2(\beta-\lambda)$ by adding $j$ to the rows of $\xi$ containing $k$ and omitting $j$. Interchanging $j,k$ gives $[\xi_{\bar k}]\le\lambda+[G_j]/2$. Hence
$$
 \mu_k\le3/4-d-d_k/2-3\beta/2-\mu_j/2. \tag{15}
$$
Put $\Delta_k=[G_k]-[\xi_k]\ge0$. Since $\Delta_j=m-v-\mu_j+2\beta$,
$$
 \beta\ge\max(\mu_j-l,(v-m+\mu_j)/2),\qquad
 \Delta_j\ge\max(0,m-v+\mu_j-2l,m-v-\mu_j). \tag{16}
$$
In $u_k$ count $Y_k$ on the lower face, and the disjoint parts $Y_k\setminus D,G_k$ on the upper face. The occurrences giving $x_k$ are precisely $\eta_k$ and the lifts of $\xi_k$. Substitution gives, whenever $q_k<23/24$,
$$
 q_k\ge 1/2+1/192+d_k-B'_k-\mu_k+5\Delta_k/12. \tag{17}
$$
Here $31/64+1/48=1/2+1/192$. We may drop the last term or retain either of the gains at $j$ given by (16).

[Upper face](../formal/Frankl/ThirtyOneUpper.lean) · [Prices from the counts](../formal/Frankl/ThirtyOneCounts.lean)

## 5. Capped weights

Suppose (4) fails. Using $q_k\ge1/2$ gives
$$
 s/2<q_i(1-h),\qquad y/2+dq_j<q_i(1-h).
$$
We have $31/128\le h\le2/3$, since above $2/3$ the bound $s\ge 2(1-h)$ contradicts the first inequality. Thus $s\ge1/2$ by the edge profile, and $N\le19/48$. For $d\le5/16$ we have $s\ge2d$ by the [section argument for $d\le1/3$](../formal/Frankl/FourthBounds.lean).

If $q_j=23/24$ then $d<3/8$. Indeed otherwise put $\lambda=1-w$, so $v+\lambda\le1/4$. For $\lambda\le1/12$ use $\phi(\lambda)\ge4\lambda$, giving $y/2+dq_j\ge\lambda+23d/24\ge q_i(1-h)$. Otherwise $\phi(\lambda)\ge\lambda+1/4$ by doubling, and $v\le1/6$ gives $\phi(v)\ge3v$. In this range we have
$$
 \frac{23d}{24}+\frac{3v+\lambda+1/4}{4}
   -(2h+1/48)(1-h)
 =\frac{(1-2h-23/96)^2}{2}+\frac{v}{24}+\frac{47}{18432}.
$$
The difference is positive. Both cases contradict failure of (4).

We now choose contributions $A_k,U_k$. For $q_k<23/24$ start with $(B'_k,\mu_k)$. If $q_k=23/24$ put
$$
 U_k=\begin{cases}
 0 & k=j\ \text{or}\ d<5/16,\\
 \min(0,1/2-d/2-3v/4-m/2)&\text{otherwise},
 \end{cases}\qquad A_k=d_k-29/64-U_k.
$$
Finally replace $A_j$ by $\max(A_j,-17/96)$ and write $t=A_j$, $u=U_j$. In (17) use $A_k,U_k$ and take zero gain everywhere. This remains valid, since $1/2+1/192+29/64=23/24$. Also if $t\ge-1/32$ then $q_j<23/24$, $t=B'_j$ and $u=\mu_j$, so the gains from (16) still apply there.

For $k\ne j$ at the cap,
$$
 A_k\le-1/8,\qquad A_k\le-13/64\quad\text{or}\quad v\ge31/320. \tag{18}
$$
For $U_k=0$ use $d_k\le1/4$. For $U_k<0$ we have $d\ge5/16$, $d_k\le1/2-d$, $U_k\ge1/2+d/4-5h/4+31/256$. With $h\le2/3$ this proves the first bound. Using $h=v+d$ and $d\le1/2$ gives the alternative on $v$.

**Preserving (10).** Every $A_k$ satisfies $A_k\le L_k$ or $A_k\le-5/64$. The latter is the uniform allowance because the largest direction can reach $d-29/64$ with $d<3/8$. In particular $A_k\le z$. If $R\ge15/64$, then $z\le R/15$ suffices. Otherwise $-5/64\le-R/3$. In general a bound
$$
 \sum_{k\in S} f_k\le \frac{pC}{2^p-1},\qquad p=|S|\in\{1,\ldots,p_0\},\qquad p_0\le4 \tag{19}
$$
with $C\ge0$ survives if each entry is decreased or replaced by a number at most $-C/3$. Induct on the size, removing a replaced entry. For $p=1$ this is immediate and the drop in $p/(2^p-1)$ at each of $p=2,3,4$ is at most $1/3$. Thus (10) holds for $A_k$, and $-17/96\le t\le\min(z,R)$.

**Preserving (11).** We claim $t+A_k\le P_2(d_k)$ for $k\ne j$. The right side equals
$$
 -17/96+29R/18+17(h-(d+d_k)/2)/12.
$$
If $k$ is capped, (18) gives $A_k\le-17/96+17v/12$ and $t\le R$. When $k$ is uncapped, use (11) directly if $t=B'_j$. If $t=-17/96$, use $A_k\le R$. In the remaining case $t=d-29/64$, use $A_k\le R$ and $h-(d+d_k)/2\ge\max(0,d-1/4)$.

**Preserving (13).** If $t\le L_j$, apply (19) with $C=c(R-t)$. At a capped $k\ne j$ it suffices to have $A_k\le b-c(R-t)/3$. For the two pairs in (12), lower bounds for this right side are respectively
$$
 -17/192,\qquad -17/96+17v/24 .
$$
Both follow by putting $t=\min(z,R)$ and using $z+R=1/4$. Now (18) suffices. If $t>L_j$ then $t\le-5/64$. In that case $R\le c(R-t)+b$ and $R\le c(R-t)+7b$ by substitution, so (10) for $A_k$ already gives (13) for $A_k$.

**The upper face.** In (14) the capped indices contribute nonpositively, so the sum bound holds for $U_k$ by applying (14) to the uncapped indices. We also have $-1/2\le u\le\min(m,l+v/2)$. If $d\ge5/16$ and $t\ge-1/32$ then (15) and (16) give
$$
 U_k\le 3/4-d-d_k/2-u/2-3B/2,\qquad B\in\{u-l,(v-m+u)/2\},\qquad k\ne j. \tag{20}
$$
For a capped $k$ the same right sides are at least $1/2-d/2-3v/4-m/2$, using $d_k\le1/2-d$ and the two upper bounds for $u$. This explains the particular split between $A_k$ and $U_k$.

[Cap exclusion](../formal/Frankl/ThirtyOneRange.lean) · [Allocation](../formal/Frankl/ThirtyOneAssign.lean) · [Replacement](../formal/Frankl/ThirtyOneReplacement.lean) · [Subset and pair bounds](../formal/Frankl/ThirtyOneRegular.lean) · [Shifted bounds](../formal/Frankl/ThirtyOneShift.lean) · [Upper bounds](../formal/Frankl/ThirtyOneCharges.lean)

## 6. Summation and the certificate

Write $H_0=\sum_{k\in U}d_k A_k$ and $J=\sum_{k\in U}d_k U_k$. Let $g=0$, or, when $t\ge-1/32$, also allow $g=5(m-v+u-2l)/12$ and $g=5(m-v-u)/12$. Combining failure of (4) with (17) only at $j$ or at every column gives, respectively,
$$
 \begin{aligned}
 s/2+d(d+1/192-t-u+g)&<q_i(1-h),\\
 W+(1-h)(2h-q_i)+s/192+dg&<H_0+J .
 \end{aligned} \tag{21}
$$
We describe the upper bounds used on the right. From (14),
$$
 J\le (d-e)u+yl+em.
$$
To see this, reserve $d-e$ on $j$, assign $l$ to the remaining mass $y+e$, then use the cap $e$ on the weights to bound the sum of the positive excesses by $e(m-l)$. Under the hypotheses of (20) there is also
$$
 J\le du+y(3/4-d-u/2-3B/2)-(T-d^2)/2 .
$$
For the lower face $H_0\le dt+y\min(z,R)$. When $d\le5/16$, (11) gives
$$
 H_0\le dt+e(P_2(e)-t)+(y-e)R,\qquad
 H_0\le dt+y(P_2(0)-t)-17(T-d^2)/24 .
$$
The first applies the pair bound at a column attaining $e$. The second sums it over all other columns. In each bound that subtracts a multiple of $T-d^2$, substituting a lower bound for $W$ in $T=W+2V_h-s/2$ preserves the inequality.

**Subset bounds with weights.** Choose $p=1,2$ with $pe\le y\le(p+1)e$, or $p=3$ if $y\ge3e$. These alternatives cover $e=0$ as well. Let
$$
 a_p=\min\{z,R/(2^{p+1}-1)\},\qquad
 E_0(b)=(d-b)t+(y+b)a_p .
$$
We have $H_0\le E_0(y/p)$. For $p=3$ also use $H_0\le E_0(e)$ and, if $d\le1/8$, $H_0\le E_0(d)$. Indeed change the weight of $j$ to $b\ge e$ with $pb\le y$. All weights are now at most $b$, the total is $y+b\ge(p+1)b$ and every $p+1$ entries of $A$ have mean at most $a_p$ by (10). The weighted mean too is at most $a_p$. To check this, subtract the $(p+2)$nd largest entry and charge the positive differences at weight $b$. Restoring the original weight gives $E_0(b)$, even if $b>d$. For $b=d$ in the indicated range, $3d\le y$ follows from $s\ge1/2$.

If $p<3$, put $F=(p+1)e-y$ and $G=y-pe$. At weight $e$ on $j$ the total mass lies between $(p+1)e$ and $(p+2)e$. Filling the largest $p+1$ entries to the cap and the next to the remaining mass gives
$$
 H_0\le (d-e)t+(p+1)Fa_p+(p+2)Ga_{p+1}.
$$
Finally use (13) on the remaining directions for each $(b,c)$ in (12). This gives
$$
 H_0\le dt+yb+c K(R-t),\quad
 K=\frac{y}{2^p-1}\quad\text{or, if } p<3,\quad
 K=\frac{pF}{2^p-1}+\frac{(p+1)G}{2^{p+1}-1}.
$$
These are the same two sorting arguments, now applied to $A_k-b$ for $k\ne j$.

[Weighted estimates](../formal/Frankl/ThirtyOneWeighted.lean) · [Strict inequalities](../formal/Frankl/ThirtyOneMargin.lean) · [Pair bounds](../formal/Frankl/ThirtyOneHeads.lean) · [Changing weights](../formal/Frankl/ThirtyOneSteps.lean) · [Averages](../formal/Frankl/ThirtyOneAverage.lean)

**Finite verification.** For each left side minus right side in (21), inserting a lower bound for $W$ and upper bounds for $H_0,J$ gives a polynomial that must be strictly negative. Call these polynomials $M_i$. Write $S_j$ for any available nonnegative expression, including the product of two nonnegative affine expressions. In each cell the [certificate](thirty-one.json) gives an identity
$$
 \sum_i \alpha_i M_i-\sum_j\beta_j S_j=c_0,\qquad
 \alpha_i,\beta_j,c_0\ge0,\qquad c_0+\sum_i\alpha_i>0. \tag{22}
$$
This is impossible under the assumed failure, including when $c_0=0$. In a cell using no $M_i$ the identity excludes the cell directly. The [common inequalities](../formal/Frankl/ThirtyOneData.lean) and [assembly](../formal/Frankl/ThirtyOneZones.lean) implement these alternatives in Lean.

There are three ranges for $d$, split at $1/4,5/16$. Within each, use the three ranges for $p$ and, for the last range of both, split at $s=3/4$. Further splits are on $h,d,v,w$ and sometimes $t=-1/32$. Every split retains both closed sides. The resulting leaf counts are

| $d$ | $p=1$ | $p=2$ | $p=3$ |
|---|---|---|---|
| $[0,1/4]$ | 36 | 59 | 65 |
| $[1/4,5/16]$ | 12 | 16 | 9 |
| $[5/16,1/2]$ | 20 | 46 | $30+1$ |

The [independent Python checker](check_thirty_one.py) recovers all extrema in the closed polygons from pairwise intersections of bounding lines. It uses eight reflected doublings of $\phi(x)=x+\phi(2x)/2$ for $x\le1/2$, followed by the lower bound $\min(2x,1-x)$ after reflection. The piecewise affine lower bound has breakpoints on the grid of step $1/1536$. Testing the endpoints of each interval and every intervening grid point suffices. All polynomial comparisons are exact. The [output](check_thirty_one.txt) records **62** lines, **294** identities, **8,440** positive coefficients, six zero constants and 27 cells excluded directly. This finishes (4).

## 7. The strict majority gap

Suppose every marked column occurs in at most half the rows of $H$ and $\rho_V(H)\ge31/128$. Remove all columns whose singletons are present. They form a free factor by the [singleton product lemma](../formal/Frankl/QuarterProduct.lean), so the density is unchanged. Up to six remaining columns, integrality forces density at least $1/4$.

If at least seven remain, take a smallest subset $W$ of at least five remaining marks at density at least $31/128$. It has no singleton. Sizes five and six are impossible by rounding and the [four-column residual bound](../formal/Frankl/SharpQuarter.lean). Thus $|W|\ge7$. A row $X\subseteq W$ of size one or two could be deleted from every row of $H$ while staying in $H$ by the [small-row lemma](../formal/Frankl/ShortRows.lean). Each image has at most $2^{|X|}$ preimages. This would preserve the density lower bound on $W\setminus X$, contradicting minimality. So every nonempty internal row on $W$ has size at least three.

No subset of at least two of these marks can have density above $1/4$, by the [strict result without small rows](../formal/Frankl/FourthEquality.lean). We can therefore choose the sample in (3) on $W$. Its positive weights pass every face test by (4). The empty row must be present, since (1) would otherwise be strict. The [atom margin](../formal/Frankl/StrictAtoms.lean) gives, for any $i\in W$,
$$
 \sum_{k\in W}q_k(2|H_k|-|H|)\ge 6q_i/7>0.
$$
The left side is nonpositive by hypothesis. This contradiction proves the jump to $1/4$. The [quarter classification](endpoint.md) now gives (2) and the claimed structure.

[Deletion and free factors](../formal/Frankl/ThirtyOneClean.lean) · [Strictness](../formal/Frankl/ThirtyOneConsequences.lean) · [Final statements](../formal/Frankl/ThirtyOneGap.lean)
