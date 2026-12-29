# A second integer correction for linear systems

**AI research draft without independent human peer review.** [中文](second-zh.md) · [First correction](integer.md) · [Lean upper bound](../formal/Frankl/SecondBound.lean) · [Verification](verification.md#second-correction)

[Tighter intervals for four, five, six and eight](quad.md) include three explicit systems with integer point weights.

**[Exact values](central.md)** follow for $k\ge7$ with $\binom{k}{2}\mid2^{k-1}-1$, including $k=7,19,43$.

A finite nonempty system is **linear** if distinct edges intersect in at most one point. It is **Frankl-complete** (FC) if every finite union-closed family containing all its edges has an element of the original support in at least half its members. Extra points are allowed. Write $\tau_k$ for the supremum of the average degree of non-FC linear systems of $k$-sets, using their supports. This is a question about prescribed sets. A witness to non-completeness may have an abundant new point.

## 1. The result

Let $k\ge5$ and use the [earlier parameters](integer.md#1-the-correction-from-integrality)
$$
 r=k-1,\quad D=2^r-1=ra+h,\quad 0<h<r,\quad b=r-h,\quad d=a+1.
$$
Take the positive root of $kz^2+Dz=ad$ and put
$$
 x=a+z,\quad p_*=\frac{hx}{rx+b},\quad U=a+p_*,\qquad
 K=rx^2-h(h+1)/k+D+2bz .
$$
For $s\in\{0,1\}$ use
$$
 j_s=a+s,\quad \ell_0=hz,\quad \ell_1=d-bz,\quad f_s=\{\ell_s\},\quad
 v_s=f_s(1-f_s),\quad V=(1-p_*)v_0+p_*v_1 .
$$
Braces denote fractional part. One has $a<kz<d$ and $0<V\le1/4$. The average $U$ suffices for FC. The distance $U-\tau_k$ is asymptotic to $V/(DK)$ by the [first correction](integer.md).

**Theorem 1.** Uniformly as $k\to\infty$,
$$
 U-\tau_k=\frac{V}{D K}\left(\frac{k}{k+1}+O(2^{-k})\right). \tag{1}
$$
In particular the error after retaining $k/(k+1)$ is $O(k/16^k)$ in absolute value. The relative estimate in (1) holds even when $V$ tends to zero.

We give a more accurate sufficient average $T(F)$. Set $F_0=D+D/k$ and take $F_0\le F\le D+a$. Define
$$
 \beta_s=1-2f_s,\qquad \gamma=\beta_1-\beta_0,\qquad H_s=2F-D-j_s+\gamma,
$$
$$
 B_s=\frac{H_s\beta_s+\beta_0 j_s+\gamma\ell_s}{F^2},\qquad
 A_s=\frac{H_sv_s}{F^2}-B_s\ell_s,\qquad
 W=bB_0+(h+1)B_1+\frac{v_1-v_0}{F^2},
$$
$$
 C=A_1-A_0+(d-h/k)W+\frac{v_0}{kF^2},\qquad
 m_*=\frac{a+p_*}{k},\qquad q_*=dp_*-hm_* ,
$$
$$
 P=\frac{(1-p_*)H_0v_0+p_*H_1v_1+(m_*-q_*)v_0+q_*v_1}{F^2},
 \qquad T(F)=U-\frac{P}{K+C}. \tag{2}
$$
These $A_s,B_s,W,C$ replace the coefficients of the first correction.

**Theorem 2.** For each $k\ge5$, every linear system of $k$-sets of average degree at least $T(F)$ is FC. We have $T(F_0)<U'_k$, where $U'_k$ is the [previous sufficient average](integer.md#1-the-correction-from-integrality). Moreover
$$
 \left|K\big(U-T(F_0)\big)-\frac{V}{F_0}\right|\le\frac{16V}{D^2}. \tag{3}
$$

**Theorem 3.** The full expression in (2) has a smaller remainder given by
$$
 0\le T(F_0)-\tau_k=O\!\left(\frac{k}{D^3 K}\right)=O(k^2/32^k). \tag{4}
$$
The constructions can be $k$-partite with arbitrarily large incidence girth, and with just the two degrees $a,d$.

The approach has three steps. First, sums on edges have a special fractional part, so we can retain another nonnegative term in the quadratic test. Next we realize equality in both rounding steps at once. Finally we distribute the two possible edge sums at each point so that the quadratic test is close to a test of the largest eigenvalue. The last two steps concern the construction. A finite version of the first step, (3), and the deterministic implications from the construction data are proved in Lean. [Scope](verification.md#second-correction)

### Numerical comparison

The sufficient averages here are rounded up to fifteen decimal places. For the rightmost column take the smaller of the two endpoint bounds. [Exact arithmetic](second_degree.py) · [Both endpoints](second_degree.txt) · [Explicit lower examples](integer.md#8-finite-examples-with-integer-certificates)

| $k$ | Non-FC average | First correction | Second correction |
|---:|---:|---:|---:|
| 5 | $4805/1298$ | 3.701870471541433 | 3.701854981913794 |
| 6 | $19491/3154$ | 6.179772149406162 | 6.179772084546943 |
| 7 | $117901/11251$ | 10.479157557372056 | 10.479157477617155 |
| 8 | $552256/30449$ | 18.137081687429631 | 18.137081683939856 |

## 2. Retaining the square on each edge

Write $n,m$ for the point and edge counts, $a+p=km/n$, and $J_i$ for the degree of point $i$. Let $\sigma_i=1$ when $J_i\ge d$, and zero otherwise. Use
$$
 \delta_i=J_i-j_{\sigma_i},\quad
 \Delta_s=\sum_{\sigma_i=s}\delta_i,\quad L=\sum_i|\delta_i|,
 \qquad H=\sum_i\sigma_i=np-\Delta_0-\Delta_1 .
$$
On edge $X$ let $u_X=\sum_{i\in X}\sigma_i-h$. Write
$$
 E=\sum_X u_X(u_X-1),\quad R=\sum_X u_X=dH+\Delta_1-hm,\quad
 t_i=\sum_{X\ni i}u_X .
$$
Use the point by edge incidence matrix $N$, the adjacency matrix $M=NN^\top-\operatorname{diag}(J_i)$, and $\mathcal Q(y)=y^\top(M-DI)y$. Put $w_i=x+\sigma_i$. We recall the [basic identities](integer.md#2-the-two-degree-classes)
$$
 \begin{aligned}
 \sum_{\sigma_i=0}t_i&=bR-E,\qquad
 \sum_{\sigma_i=1}t_i=(h+1)R+E,\\
 \mathcal Q(w)&=nK(p-p_*)+E+(D+2bz)|\Delta_0|+(D+2hz)|\Delta_1|,\\
 ((M-DI)w)_i&=t_i-\ell_s+(rx+h-s)\delta_i\qquad (\sigma_i=s).
 \end{aligned} \tag{5}
$$
Also $bq_*=(1-p_*)\ell_0$ and $(h+1)q_*=p_*\ell_1$. These formulas follow by counting the two classes on each edge and using the equation for $z$.

For a point in class $s$ use $g_i=-f_s$ if $t_i\le\lfloor\ell_s\rfloor$, and $g_i=1-f_s$ otherwise. Thus $g_i+\ell_s$ is integral and $g_i^2=v_s+\beta_s g_i$. Put $Y=Fw+g$, and let $R_X=\sum_{i\in X}g_i$.

**The shared fractional part.** We have
$$
 b\ell_0+h\ell_1=hd,\qquad
 \sum_{i\in X}\ell_{\sigma_i}=hd+(1-u_X)\ell_0+u_X\ell_1 .
$$
Consequently $R_X+f(u_X)$ is an integer, where $f(u)=(1-u)f_0+uf_1$. Applying $j(j-1)\ge0$ to this integer gives
$$
 R_X^2\ \ge\ v_0+(v_1-v_0)u_X-(f_1-f_0)^2u_X(u_X-1)
       +(\beta_0+\gamma u_X)R_X . \tag{6}
$$
This holds even when $u_X$ lies outside $\{0,1\}$. Summing the last term gives $\sum_i(\beta_0 J_i+\gamma t_i)g_i$.

**The point contribution.** For $\sigma_i=s$ we have
$$
 2F g_i(t_i-\ell_s)-(D+j_s)g_i^2+(\beta_0 j_s+\gamma t_i)g_i
 \ge F^2(A_s+B_s t_i). \tag{7}
$$
To check (7), set $l_i=t_i-\ell_s-g_i$. The difference of the two sides is
$$
 (F+\gamma/2)|l_i|+
 \big[(D+j_s-F-\gamma/2)\beta_s-\beta_0 j_s-\gamma\ell_s\big]l_i .
$$
Here $(2g_i-\beta_s)l_i=|l_i|$ by integrality of $t_i$. We have $0\le D+j_s-F\le j_s$, $|\gamma|\le2$ and $0<\ell_s\le j_s$. The last assertion uses $h\le a$ and $h<r$ for the low class. The absolute coefficient in brackets is at most $4j_s+1\le F-1$. Indeed $4d+2\le F_0\le D+a$. For $k=5$ this follows directly and for $k\ge6$ use $a\ge k$ and $D\ge5a$.

Expanding $\mathcal Q(Y)$ and using (5)–(7), we get
$$
 \begin{aligned}
 \frac{\mathcal Q(Y)}{F^2}\ \ge
 &\mathcal Q(w)+\sum_i(A_{\sigma_i}+B_{\sigma_i}t_i)-5L\\
 &+\frac{v_0m+(v_1-v_0)R-(f_1-f_0)^2E}{F^2}.
 \end{aligned} \tag{8}
$$
The degree error at $i$ before dividing by $F^2$ is
$\delta_i(2F(rx+h-s)g_i-g_i^2+\beta_0g_i)$.
Its magnitude is at most $5F^2|\delta_i|$ since $rx+h=D+rz<D+d\le3F/2$.

For use below, when (5) holds with $J_i=j_{\sigma_i}$ and $u_X\in\{0,1\}$, equality holds in (8) provided
$$
 t_i\in\{\lfloor\ell_s\rfloor,\lfloor\ell_s\rfloor+1\},\qquad
 R_X\in\{-f_{u_X},1-f_{u_X}\}. \tag{9}
$$
The calculation allows repeated incidences if the sums and the incidence matrix count them with multiplicity.

## 3. The sufficient average and its accuracy

Substituting (5) into (8) and collecting the two degree classes gives
$$
 \begin{aligned}
 \frac{\mathcal Q(Y)}{F^2}\ge{}&
 n[(K+C)(p-p_*)+P]\\
 &+\big[1+B_1-B_0-(f_1-f_0)^2/F^2\big]E\\
 &+(D+2bz)|\Delta_0|+(D+2hz)|\Delta_1|-5L\\
 &+(A_0-A_1-dW)\Delta_0+(A_0-A_1-aW)\Delta_1 .
 \end{aligned} \tag{10}
$$
For example, the terms in $R$ have coefficient $W$ and $R/n=dp-h(a+p)/k-(d\Delta_0+a\Delta_1)/n$. Evaluating the terms without errors at $p_*$ gives $P$ by the two identities for $q_*$. Under (9) and the degree and edge type restrictions above, (10) is an equality with only its first line possibly nonzero.

We have $|B_s|\le2/F$ since $|H_s|\le F+2$ and $3j_s+2\le F$. It follows that $|A_s|\le1$ and $|W|\le(2k+1)/F$. Thus $d|W|\le5$ since $dk\le2D$ and $d\le D$. This gives $|C|\le8$. Both coefficients on the last line of (10) have magnitude at most seven. Since $L=|\Delta_0|+|\Delta_1|$, $D\ge15$ and $F\ge18$, the last three lines sum to a nonnegative quantity.

We have $K\ge2D$ since $rx^2\ge ra^2\ge D+h$ and $h(h+1)\le kh$. The first line is nonnegative when $a+p\ge T(F)$. The entries of $Y/F$ are between $x-1/18$ and $x+1+1/18$ with $x\ge18/5$. They are positive with ratio at most $4/3$. By the [quadratic test](threshold.md#2-a-quadratic-test), $\mathcal Q(Y)\ge0$ forces FC. This proves the sufficiency statement of Theorem 2. [Lean proof](../formal/Frankl/SecondBound.lean)

For (3) take $F=F_0$. Write
$$
 d'_0=\frac{a-\ell_0}{b+1},\qquad d'_1=\frac{\ell_1}{h+1}.
$$
The two edge counts per point are $m_*-q_*=(1-p_*)d'_0$ and $q_*=p_*d'_1$. Also $|d'_s-a/k|\le1$ by $a<kz<d$. Hence
$$
 |H_s+d'_s-F|=|h/k-s+\gamma+d'_s-a/k|\le4,\qquad
 |F^2P-FV|\le4V. \tag{11}
$$
As $K+C\ge D$ and $K/(K+C)\le2$, substitution into (2) gives (3). [Exact identity](../formal/Frankl/SecondSaving.lean) · [Lean error estimate](../formal/Frankl/RateControl.lean)

The [previous sufficient average](integer.md) satisfies $K(U-U'_k)\le V/(D+a)+3V/D^2$ by $K\ge2D$ and the bound four on its slope correction. For $k\ge14$ one has $a\ge32k$ by induction on $2^{k-1}-1\ge32k(k-1)$. Thus $D+a-F_0=(a-h)/k>31$ and $F_0\le D+a\le5D/4$, giving $1/F_0-1/(D+a)>19/D^2$. This proves $T(F_0)<U'_k$ in this range. For $5\le k\le13$ the [exact calculation](second_degree.py) compares the formulas in the quadratic field of $z$. The [decimal values](second_degree.txt) are for display.

## 4. A construction attaining the two local equalities

We prove Theorem 3. All implicit constants below are absolute and the estimates are for sufficiently large $k$. Write $F=F_0$. We work uniformly with any rational $p$ such that
$$
 0<p_*-p\le 2V/(DK). \tag{12}
$$
Its final choice is made in Section 8. As in the [first construction](integer.md#4-an-incidence-model-with-integer-degrees), use proportions $\pi_0=1-p,\pi_1=p$ of points of degrees $a,d$. Use $m=(a+p)n/k$ edges, of which $m_1=n(dp-h(a+p)/k)$ are type 1 and $m_0=m-m_1$ are type 0. Put
$$
 c_0=b,\quad c_1=h,\qquad c_{sj}=c_s+\mathbf1_{s=j},\qquad s,j\in\{0,1\}.
$$
An edge of type $j$ has $c_{sj}$ slots for class $s$, so $u_X=j$. At a point of class $s$ the mean count of type 1 incidences is
$$
 \mu_0=\frac{b m_1}{n(1-p)},\qquad \mu_1=\frac{(h+1)m_1}{np} .
$$
By (12), $\pi_s=c_s/r+O(1/a)$ and $\mu_s=\ell_s+O(V/a^2)$, as in [(10) of the first correction](integer.md#4-an-incidence-model-with-integer-degrees). Both types have positive size. Keep $n$ divisible by all denominators of the rational proportions specified below.

**How close can a level be to an integer?** Write $\theta=kz-a$ and
$$
 \bar z=\frac{a}{k}+\frac{b+1}{k(k+1)} .
$$
The equation for $z$ gives
$$
 0<\theta<1,\quad
 \theta=\frac{b+1}{k+1+(h+\theta)/a},\qquad
 \bar z-z=\frac{\theta(h+\theta)}{a k(k+1)}. \tag{13}
$$
The last difference is between $c/(a k^3)$ and $2/(ak)$ for an absolute constant $c>0$. Call class 0 exceptional if $h\bar z$ is an integer, and class 1 exceptional if $b\bar z$ is an integer.

At most one class is exceptional. Otherwise the reduced denominator of $\bar z$ divides $h,b$ and $k(k+1)$, so divides $\gcd(r,k(k+1))\le2$. In the case of denominator two, $h,b$ would both be even, contradicting $D=ra+h$ odd. An integral $\bar z$ is excluded by $a<k\bar z<d$.

In a nonexceptional class, $f_s$ and $1-f_s$ are both at least $1/(2k(k+1))$ by the rational denominator and (13). In an exceptional class, $1-f_0=h(\bar z-z)$ for class 0 or $f_1=b(\bar z-z)$ for class 1. In particular
$$
 V\ge\frac1{8k(k+1)},\qquad \min(f_s,1-f_s)\gg 1/(a k^3). \tag{14}
$$

Here is the sharper estimate for $V$ in (14). Choose integers $N_s$ nearest to $\ell_s$ and put $\epsilon_s=\ell_s-N_s$. Since the two weights of $V$ are at least $b/(2r),h/(2r)$ respectively and $v_s\ge|\epsilon_s|/2$,
$$
 V\ge\frac{b|\epsilon_0|+h|\epsilon_1|}{4r}.
$$
If the integer $b\epsilon_0+h\epsilon_1$ is nonzero this suffices. Otherwise $q=N_0/h=(d-N_1)/b$ has reduced denominator dividing $g=\gcd(h,b)$. We have $\bar z\ne q$ by the impossibility of two exceptional classes. Thus $|\bar z-q|\ge1/(g k(k+1))$. For $k\ge12$, induction gives $2^{k-1}-1\ge k(k-1)^2$, hence $a\ge k(k-1)\ge2kg$. Thus (13), with $\bar z-z\le 1/(a(k+1))$, implies $|z-q|\ge1/(2g k(k+1))$. Substitute $b|\epsilon_0|+h|\epsilon_1|=2bh|z-q|$ and use $2bh\ge rg$. This proves the lower bound on $V$ for $k\ge12$. For $5\le k\le11$ the [exact comparison](second_degree.py) gives the same inequality.

**Point counts.** Let $L_s=\lfloor\ell_s\rfloor$ and $\omega_s=\mu_s-L_s=f_s+O(V/a^2)$. By (14), $0<\omega_s<1$. Give a fraction $\omega_s$ of class $s$ points the count $t_i=L_s+1$, and the rest $t_i=L_s$. Denote these groups by $z'=1,0$ respectively. Then
$$
 e_i=t_i-\ell_s=z'-f_s=g_i,\qquad e=(M-DI)w.
$$
Let $J_{ij}$ be the number of slots at point $i$ of type $j$, so $J_{i1}=t_i$ and $J_{i0}=j_s-t_i$. Write $\mu_{sj}$ for the mean of $J_{ij}$ in class $s$. We have
$$
 J_{ij}=\frac{a}{k}(c_j+\mathbf1_{s=j})+O(1),
 \quad \mu_{sj}\asymp a c_j/k,\qquad
 \frac{m_j}{m}=\frac{c_j}{r}+O(1/a). \tag{15}
$$
The first assertion uses $a<kz<d$. For the last, count incidences in class $j$ of type $j$ to get $m_j(c_j+1)=n\pi_j\mu_{jj}$ and use $\pi_j=c_j/r+O(1/a)$.

The fraction of slots of class $s$ and type $j$ from group 1 is
$$
 \xi_{sj}=\omega_s+(2j-1)\frac{\omega_s(1-\omega_s)}{\mu_{sj}}. \tag{16}
$$
This is size bias by $J_{ij}$. All these fractions are rational. Put $v_{sj}=\xi_{sj}(1-\xi_{sj})$. Uniformly, $\xi_{sj}/f_s$ and $(1-\xi_{sj})/(1-f_s)$ tend to one by (14)–(16), so $v_{sj}\sim v_s$.

**Edge counts.** The number $L=bf_0+hf_1=hd-bL_0-hL_1$ is an integer. Here $L$ is local to the construction. To attain the edge equality in (9), an edge of type $j$ must have $L+o$ positions from group 1 in total, with $o\in\{0,1\}$. Thus the fraction of these edges with $o=1$ must be
$$
 y_j=\sum_s c_{sj}\xi_{sj}-L=f_j+\delta_j,\qquad
 \delta_j=\sum_s c_{sj}(\xi_{sj}-f_s).
$$
The symbol $\delta_j$ now refers to this difference. By (15), (16) and $\sum_s c_s v_s\asymp kV$,
$$
 |\delta_j|=O\left(\frac{k^2 V}{a c_j}\right),\qquad
 |y_j(1-y_j)-v_{jj}|=O\left(\frac{k^2 V}{a c_j}\right). \tag{17}
$$
Moreover $y_j-\xi_{jj}=\sum_s c_s(\xi_{sj}-f_s)$ has sign $2j-1$. The term in (16) involving the variance contributes magnitude $\asymp k^2V/(a c_j)$ to this sum, and replacing $\omega_s$ by $f_s$ in the first term costs $O(kV/a^2)$. Hence $0<y_j<1$ in all cases. For an exceptional class 0 one has $1/2<y_0<\xi_{00}$, and for an exceptional class 1 one has $\xi_{11}<y_1<1/2$.

## 5. Allocating the two groups on an edge

In the formulas below, the indices $s,j$ always mean point class and edge type. Choose $I$ maximizing $c_s v_s$, breaking ties toward zero. Then $c_I v_I\gg kV$ and $I$ is nonexceptional by (13)–(14). For each $j$ select two rational numbers $d_{sj}$ summing to one over $s$ by the rule
$$
 y_j(1-y_j)d_{sj}=\mathbf1_{s=j}v_{sj}
      +\mathbf1_{s=I}\big(y_j(1-y_j)-v_{jj}\big). \tag{18}
$$
On type $j$ edges with value $o$ prescribe the following **mean** number of positions of class $s$ from group 1,
$$
 M_{sjo}=c_{sj}\xi_{sj}+(o-y_j)d_{sj}. \tag{19}
$$
The means sum to $L+o$ over $s$. Averaging them over $o$ gives $c_{sj}\xi_{sj}$. The choice in (18) controls how strongly the edge value $o$ and a position's group are correlated. It will be used again in Section 6.

We check $0\le M_{sjo}\le c_{sj}$ and $|d_{sj}|\le2$.

* If $j$ is nonexceptional, then $d_{jj}=1+O(k^4/a)$ and $d_{sj}=O(k^4/a)$ for $s\ne j$ by (14), (17) and (18). For $s=j$, (19) equals $(c_{jj}-1)\xi_{jj}+o+O(k^4/a)$ since $|y_j-\xi_{jj}|=O(k^2/a)$. Here $c_{jj}\ge2$, and $\xi_{jj},1-\xi_{jj}\gg k^{-2}$. The error is smaller than either slack. For $s\ne j$, either $d_{sj}=0$ or $s=I$ is nonexceptional, again giving enough slack.
* If $j$ is exceptional, write $w=y_j$, $u=\xi_{jj}$. Then $0<d_{jj}=u(1-u)/(w(1-w))<1$. We have $wd_{jj}\le2u$ and $(1-w)d_{jj}\le2(1-u)$, since $u,w$ approach the same endpoint with $w$ closer to $1/2$. This gives the bounds for $s=j$.
* In the last case $s=I\ne j$ and $d_{Ij}=1-d_{jj}$. By (13), (14) and (17), $d_{jj}\gg k^{-5}$, since $u(1-u)\gg1/(ak^3)$ and $w(1-w)=O(k^2/a)$. The number $c_I f_I$ is within $O(k/a)$ of an integer, as $c_I f_I+c_j f_j=L$ and $f_j$ is within $O(1/a)$ of an endpoint. This integer is between 1 and $c_I-1$, using the separation from the endpoints for class $I$. Therefore $c_I\xi_{Ij}$ and $c_I(1-\xi_{Ij})$ are both at least $1-O(k^2/a)$ by (16). This suffices since $1-d_{Ij}=d_{jj}\gg k^{-5}$.

Within each $(j,o)$ take the floor or ceiling of $M_{0jo}$ for class 0 to realize the mean exactly. The complement to $L+o$ automatically does the same for class 1 and stays in range because the capacities are integers. These are rational proportions of $n$ throughout. This realizes (9) once slots are matched, with $R_X=o-f_j$.

## 6. Choosing the edge values at a point

For a slot of class $s$, group $z'$ and type $j$, let $p_{sjz'}$ be the fraction of those slots on the edge side with $o=1$. By (19),
$$
 p_{sjz'}=y_j+
    \frac{y_j(1-y_j)d_{sj}}{c_{sj}v_{sj}}\,(z'-\xi_{sj}). \tag{20}
$$
Indeed for group 1 this fraction is $y_j M_{sj1}/(c_{sj}\xi_{sj})$. Group 0 uses the complementary counts within class $s$. For each fixed class, group and type we can now distribute the slots with $o=1$ evenly among the points in that group, using the two adjacent integers to $J_{ij}p_{sjz'}$. Their required total is integral. There is thus a match of the counts for each $(s,z',j,o)$.

Let $R=N^\top e$ be the vector of edge sums, now indexed by edges. Thus $R_X=o-f_j$. For **every** matching respecting the counts we have
$$
 \left\|NR-\frac ak e\right\|^2=O(nk). \tag{21}
$$
We give the details because charging each point its worst possible error would lose a factor of $k$.

The $i$-th coordinate of $NR$ is $\sum_j J_{ij}(p_{sjz'}-f_j)+O(1)$, losing at most one per type. Insert (18) into (20). The term with $s=j$ contributes
$$
 \frac{J_{is}}{c_s+1}(z'-\xi_{ss})=\frac ak e_i+O(1)
$$
by (15)–(16). Indeed $J_{is}/(c_s+1)=a/k+O(1)$ and $|\xi_{ss}-f_s|=O(k/a)$. The second term of (18) contributes $O(1)$, since $c_{Ij}v_{Ij}\gg kV$, $J_{ij}=O(a c_j/k)$ and (17) holds.

It remains to sum the terms $J_{ij}\delta_j$. Let $\lambda_j=m_j/m$. Summing edge values and then point values gives
$$
 \sum_j\lambda_j\delta_j=\frac1m\sum_i J_i e_i=O(kV/a^2),
$$
using $\mu_s-\ell_s=O(V/a^2)$ and $m\asymp na/k$. By (15)
$$
 J_{ij}-J_i\lambda_j=\frac ak\left(\mathbf1_{s=j}-\frac{c_j}{r}\right)+O(1).
$$
Together with (17) these bounds give
$$
 \left|\sum_j J_{ij}\delta_j\right|=O(1+kV/c_s).
$$
Squaring and using $\pi_s=O(c_s/k)$ gives a mean square $O(1+k V^2\sum_s 1/c_s)=O(k)$ as claimed.

## 7. Expansion after the extra rounding

Choose a uniform random bijection for each nonempty $(s,z',j,o)$, independently. We claim that with positive probability
$$
 \sum_{i\in S,\ i'\notin S} M_{ii'}\ge ka|S|/2000
       \qquad(1\le |S|\le n/2). \tag{22}
$$
Here $M$ may have a nonzero diagonal from repeated slots. We verify that the [earlier probability estimate](integer.md#5-two-properties-of-the-same-matching) still works after this additional division into categories.

For fixed $j$, let $\rho$ be the fraction of type $j$ edges with a particular value $o$. Ignore for the probability count all edge classes $(j,o)$ with $\rho<1/1000$. For any point the fraction of its type $j$ slots assigned to that value is at most
$$
 \rho+\frac{\mathbf1_{s=j}}{c_s+1}
       +O\left(\frac{k}{a c_j}\right).
$$
Indeed use (18) and (20), bounding $|z'-\xi_{sj}|\le1$ and using $c_{Ij}v_{Ij}\gg kV$. Rounding the count costs at most $1/J_{ij}=O(k/(a c_j))$. Thus by (15) at most $J_i/1000+O(a/k)$ slots are ignored at each point. For large $k$ this is at most $0.002a$.

Consider any edge class left. In class $s$ write $q=\xi_{sj}$ for group 1 and $q=1-\xi_{sj}$ for group 0. On each edge of this class keep
$$
 \max(0,\lfloor c_{sj}q\rfloor-3)
$$
positions of each group for the probability count. This is possible by (19), $|d_{sj}|\le2$ and the rounding after (19). At most sixteen positions per edge are discarded. Fix the kept positions before choosing the bijections.

If positions are kept then $c_{sj}q\ge4$. The mean number of positions of this group on the given edge class is at least $c_{sj}q-2$, at least half of $c_{sj}q$. Thus the fraction of the group's type $j$ slots assigned to this value $o$ is at least $\rho/2$. These slots are divided among points of this group with counts differing by at most one. Their mean at a point is at least $J_{ij}/2000\gg a/k$.

Fix $S$ of size $s'$ and write $\alpha=s'/n$. For a group occupying kept positions, its fraction of slots from $S$ in this category is at most $1+O(k/a)$ times the fraction of its points in $S$. Multiply by the number of kept positions, which is at most $c_{sj}q$. Sum over groups. Weighting the two groups by their type $j$ slot counts instead of point counts introduces at most another factor $1+O(k/a)$ because $J_{ij}$ differs from its class mean by at most one. Thus the expected fraction of kept occupied positions, relative to all $k$ positions on the edge, is at most
$$
 (1+O(k/a))\big[(1-\rho')\alpha_0+\rho'\alpha_1\big],
 \quad \rho'=(h+j)/k ,
$$
where $\alpha_0,\alpha_1$ are the fractions of points of the two classes in $S$. As in [the first construction](integer.md#5-two-properties-of-the-same-matching), this is at most $\min(3\alpha,\alpha+1/50)\le\alpha^{2/3}$.

If (22) fails, the count using all slots gives more than $0.99as'$ occupied positions on at most $1.06as'/k$ edges with occupancy at least $19k/20$. Of these positions at most $0.002as'$ are on ignored edge classes, and at most $16\cdot1.06as'/k$ more are discarded. For large $k$ at least $0.98as'$ remain. The rest of the [union bound](integer.md#5-two-properties-of-the-same-matching) is unchanged. For each fixed set of at most $1.06as'/k$ edges the probability of this many kept positions being occupied is at most $\exp(0.29as')\alpha^{0.65as'}$, by sampling without replacement in each bijection. After summing over $S$ and the edge choices the bound for each $s'$ is at most $\alpha^{0.2as'}$, summable to less than one. This proves (22).

## 8. Spectral estimate and conclusion

Fix a matching with (22). Equations (9) and (10) give the exact identity
$$
 \mathcal Q(Y)=F^2 n(K+C)(a+p-T(F)).
 \tag{23}
$$
We used $Y=Fw+e$. Since $M=NN^\top-\operatorname{diag}(J_i)$ and $(M-DI)w=e$, we have
$$
 (M-DI)Y=NR-\frac ak e+
   \operatorname{diag}(h/k-\sigma_i)e .
$$
Thus $\|(M-DI)Y\|^2=O(nk)$ by (21).

The row sums of $M$ are $rJ_i$. Since $rd-D=b=O(k)$ and $Y_i/(Fx)=1+O(1/a)$, the [median and cut argument](integer.md#6-a-spectral-gap-and-completion-of-the-construction) applied to (22) gives an absolute $c>0$ with
$$
 \mathcal Q(y)\le-cD\|y\|^2\qquad(y\perp Y).
$$
One can use the weaker constant from the [Lean cut bound](../formal/Frankl/ExpansionGap.lean). Indeed $2|Fx-Y_i|\le Fx$ and $4rd(cD+rd-D)\le(ka/2000)^2$ for large $k$ and sufficiently small absolute $c$.

Choose a sufficiently large absolute constant $C_0$ and then a rational $p$ such that
$$
 C_0<\frac{D F^2(K+C)}{k}\big(T(F)-a-p\big)<C_0+1 .
$$
This is possible and implies (12) for large $k$. In fact $U-T(F)\sim V/(DK)$ by (3) and $k/(D^2 V)\to0$ by (14). The estimates have been uniform for (12). By (23) the bracket below is strictly negative. For $y\perp Y$ complete the square to obtain
$$
 \mathcal Q(tY+y)\le t^2\left[\mathcal Q(Y)+\frac{\|(M-DI)Y\|^2}{cD}\right].
$$
For $t=0$ use the gap directly. Thus $M-DI$ is negative definite.

Apply the [incidence lifts and projection](integer.md#6-a-spectral-gap-and-completion-of-the-construction), keeping all components. This gives linear $k$-partite systems with the same average degree and arbitrarily large incidence girth. A common FC weight on any such lift would project to a nonnegative nonzero vector $q$ with $Mq\ge Dq$, contradicting negative definiteness. Hence $\tau_k\ge a+p$. Since $K\sim D^2/k$, this proves (4). Combining (3), (4) and (14) gives (1). In particular $k/(D^3 K)=O(V/(D^2 K))$ by (14).

[中文证明](second-zh.md) · [Lean sufficient average](../formal/Frankl/SecondBound.lean) · [Exact energy and conditional obstruction](../formal/Frankl/BalancedEnergy.lean) · [Verification and limitations](verification.md#second-correction)
