# 固定两列时 Frankl 完备性的精确阈值

**AI 研究稿，未经独立人工同行评审。** [English](pair-optimum.md) · [Lean 定理](../formal/Frankl/PairSharpCount.lean) · [极值分类](pair-models-zh.md) · [核验](verification.md#the-exact-fixed-pair-threshold)

设标记集 $V=W\sqcup\{p,q\}$ 有 $n=m+2$ 个元素。取有限指定族 $P$ 中各子族的并，只保留包含于 $V$ 且同时含 $p,q$ 的并，逐个删去这两列，得到 $A\subseteq 2^W$。若存在包含 $P$ 的有限并封闭扩张，使 $V$ 中每个元素都出现不到一半，就称 $P$ 在 $V$ 上失败。扩张可使用任意多个额外元素，这些元素的频率不受限制。

**定理。** 对每个 $n\ge2$，失败时 $|A|$ 的所有可能值恰为
$$
 0,1,\ldots,M_m,\qquad M_m=\lfloor L2^m\rfloor ,
 \qquad 0.844744041715625600724382725848<L<0.844744041715625600724382725849 .
$$
这里 $L$ 是[二进制递推的极限](pair-limit-zh.md)。保证完备性的最小行数为 $M_m+1$。例如，18 个标记元素时阈值为 55,362。最大失败比例趋于 $L$，误差严格介于零与 $2^{-m}$ 之间。

证明分两步。先把辅助不等式允许的各个权重同时取到最大。若剩下的不等式仍有违反者，极小违反者的缺失族就恰有三列恒为零。再用这三列上的八种截面估计其余权重，导出的不等式与二进制递推的首次严格越界条件矛盾。

## 1. 辅助不等式允许的最大权重

每个并封闭扩张都含有 $P_A=\{X\cup\{p,q\}:X\in A\}$，故只需分析这一族。上界证明允许任意的 $A$。对任意立方体上的递增族 $D$，取均匀概率，记
$$
 u=1-\Pr(D),\quad d_i=\Pr(D,i\in X)-\Pr(D,i\notin X),\quad
 s=\sum_i d_i,\quad T=\sum_i d_i^2,\quad C_w=\sum_i w_i d_i .
$$
补族向下封闭，在 $i=0,1$ 两面的密度分别为 $u+d_i,u-d_i$，故 $0\le d_i\le u$。下文也直接对缺失族使用 $d_i,s,T,C_w$，此时取零面减一面。对 $t=k/2^a$ 记 $\phi(t)=2^{-a}\Phi_a(k)$，其中 $\Phi_a(k)=ak-2\sum_{z=0}^{k-1}\operatorname{popcount}(z)$，$\operatorname{popcount}$ 表示二进制中 1 的个数。分子分母同时加倍不改变函数值。用到的[边界下界](pair-face-zh.md)与[二阶矩下界](pair-433-zh.md)为
$$
 s\ge\phi(u),\qquad T\ge \mu(u,s)=\tfrac32 u(1-u)-\tfrac3{10}s-\tfrac1{30}s^2 . \tag{1}
$$

证明的大部分只需 $|A|/2^m\ge865/1024$。令 $\delta=1-|A|/2^m$，$a=159/512$，上半面缺失比例为 $v_i=1-\Pr(A_{i1})$，$K=\max(\{0\}\cup\{v_i\})$。则 $K\le2\delta\le a<1/3$。由[两组检验](pair-limit-zh.md)，只需在 $W$ 上找到非负权重，使
$$
 \begin{aligned}
 C_w(D)&\ge75u &&(D\supseteq A\text{ increasing}),\\
 (3+t)w_i&\le75(1-t)+C_w(E) &&(E\supseteq A_{i1}\text{ increasing on }W\setminus\{i\},\
 t=1-\Pr(E)).
 \end{aligned} \tag{2}
$$
第一组称为主检验，第二组称为辅助检验。对只满足辅助检验的非负向量逐坐标取上确界 $w$。零向量可行，取全族 $E$ 得 $w_i\le25$。右端对每个权重单调不减，故 $w$ 可行。每列 $i$ 都有一个取等的辅助检验，否则可把 $w_i$ 提高到该列有限个上界的最小值。这些上界不含 $w_i$，其余约束也不会变差。取等时有
$$
 (3+t)(25-w_i)=100t-C_w(E). \tag{3}
$$
主检验左端也对各权重单调不减。因此只要存在可行向量，这个最大向量就一定可行。

[上确界](../formal/Frankl/PairMaximal.lean) · [取等检验](../formal/Frankl/PairTight.lean) · [各档下界](../formal/Frankl/PairAuxFloors.lean)

## 2. 数值不等式

当 $K$ 不超过表中上限时，所有 $w_i\ge B$。若表中给出 $\alpha$ 或 $b$，还有 $w_i\ge25-\alpha v_i$ 或对 $0\le t\le b$ 有 $B\phi(t)\ge100t$。

| $K\le$ | $B$ | $\alpha$ | $b$ |
|---|---|---|---|
| $1/3$ | $75/4$ | | |
| $0.23$ | $20$ | $18$ | |
| $0.201$ | $22$ | $15$ | $0.05$ |
| $0.181$ | $22.75$ | | $0.051$ |
| $0.171$ | $23$ | $10.5$ | $0.054$ |
| $9/56$ | $23.5$ | $9.6$ | $15/256$ |

实际上，$75(1-t)+B\phi(t)\ge B(3+t)$ 就保证常向量可行。首行用 $t\le1/3$ 时的 $\phi(t)\ge2t$。证明仿射下界时，把右端的 $B$ 换成 $25-\alpha t$，再用取等检验中的 $t\le v_i$。同理，$B=22$ 且 $v_i\le0.091$ 时有 $w_i\ge24.4$，$B=23.5$ 且 $v_i\le0.07$ 时有 $w_i\ge24.85$。由 (3)，若 $v_i\le b$ 则 $w_i=25$。

下文所有单变量估计都可按同一规则用有理数复算。不等式中的有限小数均取精确值。令 $y=\min(z,1-z)$。由二进制求和得 $\phi(z)=y+\phi(2y)/2$，迭代两次并舍去余项可得 $\phi(z)\ge\min(2y,1-y)$。迭代恒等式九次，再对余项用此下界，就得到连续的分段仿射下界，折点均落在步长 $1/3072$ 的网格上。每个区间按网格点切分，逐段检验所得二次式的两个端点。若开口向上且顶点在段内，也检验顶点。这里用作下界的 $\phi$ 的系数均非负。[精确脚本](check_pair_optimum.py)列出各表达式并实现这一规则。Lean 证明直接推导所需的直线下界。

## 3. 极小违反者

假设有主检验失败。在 $2^W\setminus A$ 的向下封闭子族中，选取按包含关系极小且满足 $75u>C_w(M)$ 的 $M$，其中 $u=\Pr(M)$。由 (1) 和 $w_i\ge75/4$，
$$
 1/12<u\le\delta,\qquad s(M)<4u,\qquad v_i\le a-u-d_i(M). \tag{4}
$$
这里用到 $u\le1/12$ 时 $\phi(u)\ge4u$，以及 $M$ 的下半面和 $A$ 在上半面的缺失互不相交。若 $M$ 的上半面非空，令 $z=u-d_i(M)>0$。只保留下半面得到真子族，其差值 $75u'-C_w'$ 非正。从原来的正差值中减去它，得 $(75+w_i)z>C_w(M_{i1})\ge B\phi(z)$。故对表中适用的 $b$ 都有 $z>b$。

设 $C$ 为 $M$ 中恒为零的列，$c=|C|$。它们向 $s(M)$ 贡献 $cu$，故 $c\le3$。删去这些列得到密度 $x=2^cu$ 的向下封闭族 $N$。令 $s=s(N)$，$d=\max_i d_i(N)$，空集上的最大值取零。其余各列的不平衡量都放大 $2^c$ 倍。若 $C$ 上有 $w_i\ge H$，则
$$
 Bs\le C_w(N)<(75-cH)x,\qquad
 \mu(x,s)\le T(N)\le ds,\qquad d\le 2^c(u-b). \tag{5}
$$
最后一个不等式只在已给出 $b$ 时使用。仿射下界与 (4) 又给出
$$
 C_w(N)\ge (25-\alpha(a-u))s+2^{-c}\alpha\mu(x,s)=F_c(u,s). \tag{6}
$$
也可不删任何列，直接令 $c=0$ 使用这些式子，此时不采用 $d$ 的上界。

[极小性](../formal/Frankl/PairFill.lean) · [删列](../formal/Frankl/PairSupportCounts.lean) · [矩估计](../formal/Frankl/PairResidual.lean)

## 4. 为什么恰须固定三列

下表 $c$ 栏的横线表示不删列，直接取 $x=u,c=0$ 对 $M$ 用 (6)。由 (4) 及区间端点可得 $K$ 的相应上限。恒零列满足 $v_i\le a-2u$，故第二至第四行可取 $H=24.4$，末行可取 $H=25$。若 $c=0$，$H$ 不影响估计。

| $u$ | $c$ | $\alpha$ | $S$ | $R$ |
|---|---|---|---|---|
| $[1/12,0.11]$ | – | $18$ | $u+1/4$ | $\phi$ |
| $[0.11,0.14]$ | $0$ | $15$ | $3.18x$ | $u-0.05$ |
| $[0.11,0.14]$ | $1$ | $15$ | $2.132x$ | $2(u-0.05)$ |
| $[0.11,0.13]$ | $2$ | $15$ | $1.115x$ | $4(u-0.05)$ |
| $[0.14,9/64]$ | – | $10.5$ | $3u+1/64$ | $\phi$ |
| $[9/64,0.15]$ | – | $10.5$ | $8u/3+1/16$ | $\phi$ |
| $[0.15,39/256]$ | – | $9.6$ | $8u/3+1/16$ | $\phi$ |
| $[39/256,a/2]$ | $0$ | $9.6$ | $3u+0.01075$ | $u-15/256$ |
| $[39/256,a/2]$ | $1$ | $9.6$ | $2x+0.016$ | $0.182$ |

逐行取二次式最小值得 $F_c(u,S)>(75-cH)x$，最小余量为 $1987039/3200000000$。各行 $S$ 和 $s$ 均不超过一，后者由 (4) 或 (5) 得到。在此区间上 $-\partial_s\mu\le1/2$，故 $F_c$ 对第二个变量递增，必须有 $s<S$。标有 $\phi$ 的各行有 $\phi(x)\ge S$，矛盾。其余各行同样检验二次式得 $\mu(x,S)>RS$。因 $\mu$ 对 $s$ 递减，(5) 迫使 $d>R$。除末行外，这都直接与 (5) 矛盾。

**末行。** 沿达到 $d$ 的方向切开 $N$，上下截面的密度分别为 $x-d,x+d$，边界记为 $r,y$，则 $s=d+(r+y)/2$。这里 $0.182<d\le x-15/128<0.1935$，故 $x-d\in[15/128,1/6]$，$r\ge3/8$，$x+d\in[0.486,0.514]$。上半面各方向不平衡量非负，故下半面的每个不平衡量至多为 $2d$。若 $d\le0.19$，则 $y\le0.536$，否则 $y\le0.52$。以下两式分别与这两种情况下的 $\mu(x+d,y)\le2dy$ 矛盾。
$$
 \mu(0.486,0.536)>2(0.19)(0.536),\qquad
 \mu(0.486,0.52)>2(0.1935)(0.52).
$$

**固定两列的其余情况。** 若 $0.13\le u\le0.14$，取 $B=22.75$，并用 $a-2u\le0.051$ 得 $H=25$。在 $[0.52,0.56]$ 上 $22.75\phi(x)\ge25x$，与 (5) 矛盾。

若 $39/256\le u\le a/2$，则 $B=23.5$，$H=25$，$39/64\le x\le159/256$，$s<50x/47<0.661$。由 $\mu(x,0.661)>0.2(0.661)$ 得 $d>0.2$。若 $d\le0.36$，两个截面的二进制下界给出
$$
 \phi(x-d)\ge1/2,\qquad \phi(x+d)=\phi(1-x-d)\ge2(1-x-d)+0.07.
$$
于是 $s\ge1-x+0.25+0.035>0.661$。若 $d>0.36$，相应列满足 $v_i\le a-u-d/4<0.07$，故 $w_i\ge24.85$。整个区间上 $\phi(x)\ge41/64$，给出 $C_w(N)\ge23.5(41/64)+1.35(0.36)>25x$，仍然矛盾。至此已排除 $c\le2$，故 $c=3$。

[前几个区间](../formal/Frankl/PairOptLower.lean) · [再切一层](../formal/Frankl/PairOptOne.lean) · [恰好三列](../formal/Frankl/PairOptFinal.lean)

## 5. 三个恒零列的定量估计

记 $x=8u=1-h$，$r_0=s(N)$。由反射对称性，$0\le h\le0.12$ 且 $r_0\ge\phi(h)$。令 $\lambda=\sum_{j\in C}(25-w_j)$，选 $C$ 中权重最小的 $i$ 及其一个取等辅助族 $E$。记 $t=1-\Pr(E)$，$s=s(E)$。因 $u>0.11$，可取 $B=22$，且 $C$ 上 $w_j\ge24.4$。由 (3)–(5) 得
$$
 Br_0<\lambda x\le\lambda\le1.8,\qquad
 \lambda\le 3(25-w_i)\le100t-C_w(E),\qquad
 0.05<t\le v_i\le31/512+h/4 . \tag{7}
$$
先用 $\phi(h)\ge3h$ 得 $h<1/24$，再用 $\phi(h)\ge5h$ 得 $h\le9/550$。于是 $t\le0.065$，$\phi(t)\ge4t$，且 $\lambda\le12t\le0.78$。再用 $\phi(h)\ge6h$ 得 $h\le0.006$。

缺失行中有互不相交的两部分，即 $i=0$ 面的 $M$ 和 $i=1$ 面中 $E$ 的补族。两者合起来在整个立方体上的密度为 $((1-h)/4+t)/2$，并且沿 $i$ 以外的方向都向下封闭。因此对每个 $\ell\ne i$，在 $\ell=0$ 面的条件密度不小于总密度。故
$$
 t+(1-h)/4\le2\delta,\qquad v_\ell\le a-\big((1-h)/4+t\big)/2. \tag{8}
$$
这给出 $K\le0.171$，故 $B=23$，由 (3) 得 $t>0.054$。再代入一次得 $K\le9/56$，$B=23.5$，且 $15/256<t\le1/16$。在此区间上 $\phi(t)\ge1/4$。另有 $\phi(h)\ge7h$。于是
$$
 23.5(7h)\le23.5r_0<\lambda\le100(31/512+h/4)-47/8 .
$$
因此 $h\le0.0015$，$\lambda\le0.23$，$s\le100t/23.5\le0.26$。记剩余缺失行总密度的十六倍为 $\eta=16(\delta-((1-h)/4+t)/2)$。有
$$
 0\le\eta\le1/48,\qquad t+\eta\le1/12,\qquad 4t+\eta\le0.265 . \tag{9}
$$

[选取等检验](../formal/Frankl/PairThreeChoice.lean) · [两部分缺失](../formal/Frankl/PairThreeStack.lean) · [数值范围](../formal/Frankl/PairThreeNarrow.lean)

## 6. 八个截面

设 $C=\{i,j,k\}$，$r=d_j(E)+d_k(E)$。对 $\ell\notin C$，取该列的**任意**辅助检验，缺失族记为 $F$，密度为 $v$。对每个 $X\subseteq C$，记模式为 $X$ 的截面内部的密度和边界为 $y_X,s_X$。在 $C_w(F)$ 中分离 $C$ 的贡献，可得
$$
 \begin{aligned}
 8\big((99-\lambda)v-C_w(F)\big)
 &=\sum_{X\subseteq C}\left[\left(24+2\sum_{a\in X} w_a\right)y_X-C_w(F_X)\right]\\
 &\le\sum_{X\subseteq C}\big[(24+50|X|)y_X-23.5s_X\big].
 \end{aligned} \tag{10}
$$
空模式的贡献至多为 24。在 $i=0$ 面，含 $j$ 或 $k$ 的模式只能来自剩余缺失行。固定 $\ell=1$ 和三列模式后，条件密度至多放大 16 倍，故 $y_X\le\eta$。由向下封闭性，在对应的含 $i$ 模式上也有此界。这六个截面都有 $s_X\ge6y_X$，总贡献非正。其中两个单元素模式的系数为负，三个两元素模式的系数为 $-17$，密度又均不低于系数为 33 的三元素模式。

对 $X=\{i\}$ 记 $y=y_X$。用 $t_{ab}$ 表示 $E$ 在 $(j,k)=(a,b)$ 时的缺失密度。再限制 $\ell=1$ 不会增大 $t_{00}$，故 $y\le t_{00}+\eta$。因 $r=(t_{00}-t_{11})/2$ 且另外三个截面的密度不小于 $t_{11}$，有 $t_{00}\le t+3r/2$，另有 $t_{00}\le4t$。由 (9)，$y\le1/12+3r/2$ 且 $y\le0.265$。在此范围内
$$
 74y-23.5\phi(y)\le44\max(0,y-1/12)\le66r.
$$
在取等检验上用 (10)。由 $v\le1/4$ 得 $8(3+v)(24-w_\ell)\le66r+8v\lambda\le66r+2\lambda$。故 $w_\ell\ge24-\lambda/12-11r/4$。在 $j,k$ 两列权重至少为 $25-\lambda$。合并后代入 $s\le0.26$ 和 $\lambda\le0.23$，得
$$
 C_w(E)\ge (24-\lambda/12-11r/4)s+(1-\lambda)r
 \ge24s-\lambda/40. \tag{11}
$$

[截面恒等式](../formal/Frankl/PairThreeExpand.lean) · [特殊截面](../formal/Frankl/PairThreePartCost.lean) · [合计](../formal/Frankl/PairThreeCharge.lean) · [最终权重](../formal/Frankl/PairThreePayment.lean)

## 7. 二进制越界与精确计数

现在假设 $|A|/2^m\ge L$，于是也满足前面的 $865/1024$ 下界。由 (8)，
$$
 0\le t-h/4\le2\delta-1/4\le\tau,\qquad \tau=7/4-2L .
$$
对 $[0,1]$ 内任意不超过 $\tau$ 的二进有理数 $z=k/2^d$，都有 $100z\le24\phi(z)$。理由是使 $25b_d>6\Phi_d(b_d)$ 成立的最小整数 $b_d$ 满足[严格夹逼](pair-limit-zh.md) $(b_d-1)/2^d<\tau<b_d/2^d$，故 $k<b_d$。又当 $0\le z\le y\le1$ 时有 $\phi(y-z)\le\phi(y)+\phi(z)$。迭代倍增恒等式可得 $\phi(y)=\sum_{a\ge0}2^{-a}\operatorname{dist}(2^ay,\mathbb Z)$，逐项用三角不等式即可。对二进有理数此和有限。另有 $\phi(h/4)=(\phi(h)+2h)/4$。因此
$$
 100t\le24\phi(t-h/4)+25h\le24s+6r_0+37h .
$$
由 (7) 和 (11) 得 $(39/40)\lambda\le6r_0+37h$。但 $7h\le r_0$ 且 $23.5r_0<\lambda$，这与 $6+37/7<(39/40)23.5$ 矛盾。即使 $r_0=0$ 也有矛盾，因为 $\lambda>0$。主检验不可能失败，故完备性成立。

当 $m\ge3$ 时，[二进制构造](pair-limit-zh.md)给出达到 $\lfloor L2^m\rfloor=7\cdot2^{m-3}-b_{m-1}$ 的失败例子。若 $m\le2$，取 $W$ 的所有非空子集。把这个递增族代入 (2) 迫使 $\sum_{j\in W}w_j\ge75$，但每个 $w_j\le25$，不可能。此时行数为 $2^m-1=\lfloor L2^m\rfloor$。从任意非空并封闭族 $A$ 中删去一行大小最小的集合，剩下的行仍并封闭，因为它们的并不可能等于删去的行。删去指定条件也保持失败。重复此过程得到所有更小的计数，不会产生额外含固定两列的并。

对每个并封闭扩张 $H$，还可把频率的分母加强到 $|H\cup\{\varnothing\}|$，只需对 $H\cup\{\varnothing\}$ 用完备性。若 $H$ 在 $V$ 内没有单元素行或两元素行，则对缩放后的正权重证书应用[严格余量论证](atoms-zh.md)，可得严格多数。这些结果针对标记元素，尚未解决一般的 Frankl 猜想。

[越界](../formal/Frankl/PairProfileTarget.lean) · [全部主检验](../formal/Frankl/PairPrincipal.lean) · [严格多数](../formal/Frankl/PairSharpDensity.lean) · [极限](../formal/Frankl/PairSharpLimit.lean) · [全部计数](../formal/Frankl/PairSharpRange.lean) · [极值结构](pair-models-zh.md)
