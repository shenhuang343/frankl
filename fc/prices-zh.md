# 内部密度达到 5/18 时的 Frankl 完备性

**AI 研究稿，未经独立人工同行评审。** [English proof](prices.md) · [取等分类](equality-zh.md) · [恒等式表](identities.md) · [Lean 定理](../formal/Frankl/FiveEighteenths.lean) · [核验说明](verification.md#piecewise-prices)

设 $P$ 是由有限集合组成的有限族，称每个集合为一行，元素为列。记 $\langle P\rangle$ 为 $P$ 的子族所能取到的全部并，包括空并。给定标记列集 $V$，列数 $n\ge2$。扩张 $H$ 可以是任何包含 $P$ 的有限并封闭族，允许使用任意多个其他列。

**定理 1。** 若
$$
 \boxed{\quad 18|\langle P\rangle\cap 2^V|\ \ge\ 5\cdot2^n,\quad}
$$
则在每个扩张 $H$ 中，都有某列 $i\in V$ 出现至少 $|H\cup\{\varnothing\}|/2$ 次。特别地，若 $H$ 缺空集，则有标记列严格过半。

只数完全落在 $V$ 中的行。仅用给定行计数也可以，还可以在至少含两列的子集上应用定理。[线性权重证明](density-zh.md)给出 $17/60$ 的门槛。另据[取等分类](equality-zh.md)，若**扩张本身**的内部密度在 $[5/18,1/2)$ 中，即使含空集也有标记列严格过半。

## 1. 只查单列与两列的计数

**定理 2。** 设 $P\subseteq 2^V$。令 $M=2^{n-1}$，$r_i=|\{X\in P:i\in X\}|$，用 $r_{ij}$ 记与 $\{i,j\}$ 相交的行数。若
$$
 x_i=r_i/M\ge 5/18,\qquad r_{ij}/M\ge5/12\quad(i\ne j),
 \tag{1}
$$
则 $P$ 在 $V$ 上 Frankl 完备。具体地，以下正权重满足[单面判据](proof-zh.md)。
$$
 q_i=Q(x_i),\qquad Q(x)=\min\{30,\max\{9+48x,72x\}\}.
 \tag{2}
$$
因此在任意扩张中，标记列出现次数的加权平均至少是行数的一半。将权重都乘以 $M$ 即得整数权重。[Lean 证明](../formal/Frankl/PriceFaces.lean)

为从定理 2 推出定理 1，选取按包含关系极小、至少含两列且仍满足密度条件的 $W\subseteq V$。将 $W$ 和 $\langle P\rangle\cap 2^W$ 重新记为 $V,P$。在二、三维时必有一行大小为一或二。有单元素行时，将每一行与该行取并，可把不含该列的行单射到含该列的行。有二元素行时，同样可把两列都缺的行单射到两列都有的行。这两列中至少有一列出现一半以上。

四维及以上，删掉任何一列或两列后，留下的内部行在较小立方体中的密度都低于 $5/18$。以 $M$ 为单位，原有行数至少是 $5/9$，两类删除后分别至多留下 $5/18$ 和 $5/36$。相减即得 (1)。向扩张中补入空集后，所有并都在扩张中，且各列次数不变。在这个扩张上应用定理 2 即可。

## 2. 截集的加权边界

固定 $i$，令 $U=V\setminus\{i\}$。取任意递增族 $A\subseteq 2^U$，要求其每个成员都与 $P$ 中含 $i$ 的每一行相交。定义
$$
 h=1-|A|/M,\qquad
 \delta_j=\frac{2|\{X\in A:j\in X\}|-|A|}{M}\quad(j\in U).
$$
分子就是沿 $j$ 方向进入 $A$ 的边数。令
$$
 s=\sum_j\delta_j,\qquad t=\sum_j\delta_j^2,\qquad d=\max_j\delta_j,\qquad z=\sum_j q_j\delta_j .
$$
单面判据要求每个这样的截集都满足 $z\ge q_i(1-h)$。下面证明稍强的 $z\ge Q(h)(1-h)$。

含 $i$ 的给定行取补集，得到 $A$ 之外的 $r_i$ 个不同点，故 $h\ge x_i$。其中恰有 $r_{ij}-r_j$ 个点含 $j$，可用位置共有 $M(h-\delta_j)/2$ 个。于是 $\delta_j\le h$，并由 (1) 得
$$
 x_j\ge 5/12-(h-\delta_j)/2.
$$
代入 (2)，得到 $q_j$ 的三个下界
$$
 67/3,\qquad 29-24h+24\delta_j,\qquad 30-36h+36\delta_j.
$$
后两个下界均不超过 30。写 $v=h-d$，$w=h+d$。先将中间的下界用于每一列，再对达到 $d$ 的一列改用最后一个下界。最后保留该列，其余列只用第一个下界，得到
$$
\begin{aligned}
 z&\ge (29-24h)s+24t,\\
 z&\ge (29-24h)s+24t+(1-12v)d,\\
 3z&\ge67s+(23-108v)d.
\end{aligned}\tag{3}
$$
此外还有 $3z\ge67s$。[Lean 求和](../formal/Frankl/PriceSum.lean)

## 3. 从布尔导数得到额外下界

用 $\phi$ 表示[线性证明第 4 节](density-zh.md)中的归一化二进制边界函数。任意密度为 $x$ 的立方体点集，其边界边数除以立方体点数后至少为 $\phi(x)$。对分母为二的幂的参数有
$$
 \phi(1-x)=\phi(x),\qquad \phi(x)=x+\phi(2x)/2\quad (0\le x\le1/2).
$$
沿达到 $d$ 的一列切开。两个截面缺失的比例分别是 $v,w$，故 $0\le d\le\min(h,1-h)$。切分方向上的边界贡献为 $d$，于是
$$
 s\ge d+(\phi(v)+\phi(w))/2,\qquad s\ge\phi(h),\qquad t\le ds .
 \tag{4}
$$

设 $f$ 为 $A$ 的示性函数，$f_0,f_1$ 为两个截面。翻转这一列会改变归属的点，在较小立方体中构成一个密度为 $2d$ 的集合，示性函数是 $f_1-f_0$。用 $y$ 表示其边界边数除以较小立方体点数所得的值。断言
$$
 y\ge\phi(2d),\qquad 4h(1-h)+y/4-d+2d^2\le s+2t .
 \tag{5}
$$
第一式使用对任意点集成立的边等周不等式。翻转点集本身未必递增。

在均匀立方体上，对任意实函数 $g$，令 $E(g)$ 为无向边上差的平方和除以顶点数，$L(g)=\sum_j(\mathbb E[(2X_j-1)g])^2$。[两层估计](density-zh.md)给出 $D(g)=E(g)+2L(g)-4\operatorname{Var}(g)\ge0$。记 $a=(f_1+f_0)/2$，$b=(f_1-f_0)/2$。将边与方差按截面分解得
$$
 D(f)=D(a)+E(b)-2\operatorname{Var}(b).
$$
这里 $E(f)=s$，$L(f)=t$，$E(b)=y/4$，$2\operatorname{Var}(b)=d-2d^2$，故 (5) 成立。[任意示性函数](../formal/Frankl/IndicatorEnergy.lean) · [布尔导数项](../formal/Frankl/DerivativeProfile.lean)

## 4. 三个二次式的比较

记 $q=Q(h)$，$r=q-48h$，令
$$
\begin{aligned}
 A_0&=(17-24h)s+3y-12d+24d^2-r(1-h),\\
 B_0&=A_0+(1-12v)d,\\
 C_0&=67s+(23-108v)d-3q(1-h).
\end{aligned}
$$
由 (3) 和 (5)，$A_0,B_0,C_0/3$ 都是 $z-q(1-h)$ 的下界。

若 $h\ge2/3$，则 $s\ge2(1-h)$。用 $3z\ge67s$ 即可，且 $h<1$ 时严格成立。下设 $5/18\le h\le 2/3$，此时 $\alpha=17-24h>0$。

**最大方向较小时。** 若 $d\le1/6$，由 $x\le1/3$ 时 $\phi(x)\ge2x$ 得 $y\ge4d$。结合 (4) 和 (5) 得 $(1/2+d)s\ge 2h(1-h)+d^2$。另有
$$
 r\le 10,\qquad 2h\alpha-r/2\ge5/6.
$$
事实上，以 $5/18,3/8,5/12,2/3$ 为端点顺次分成三段，$r$ 依次为 $9,24h,30-48h$。第二式只要检查每段凹二次函数的端点。因 $\alpha+24(1/2+d)\ge30(1-h)+1/3$，所以
$$
\begin{aligned}
 (1/2+d)A_0
 &\ge (1-h)(2h\alpha-r/2-rd)+(\alpha+24(1/2+d))d^2\\
 &\ge 30(1-h)(d-1/6)^2+d^2/3>0 .
\end{aligned}
$$
[Lean 证明](../formal/Frankl/SlopeTargets.lean)

**最大方向较大时。** 剩下的范围是 $1/6\le d\le\min(h,1-h)$。在上述三段上，分别为 (4)、(5) 中的 $\phi(v),\phi(w),\phi(2d)$ 代入仿射下界，得到 $A_0,B_0,C_0$ 的二次下界。[18 个恒等式](identities.md)将每一区域中一个或两个下界的正系数组合写成非负常数与若干非负乘积之和。每个因子均为变量与其区间端点的距离。连续二分覆盖整块区域，三段分别含 [7](../formal/Frankl/SmallPrice.lean)、[4](../formal/Frankl/MediumPrice.lean)、[7](../formal/Frankl/CappedPrice.lean) 个区域。

例如中段内 $1/6\le d\le3/16$ 且 $v\ge1/12$ 时，$v\in[3/16,1/4]$，$w\in[13/24,29/48]$。上述三个函数依次取下界 $1/2,w+1/16,1-2d$。令 $s_*=d+(1/2+w+1/16)/2$，得到的 $A_0$ 下界恰为
$$
 \frac1{96}+284(5/12-h)(v-3/16)+224(5/12-h)(1/4-v)
 +48(1/4-v)^2+24(1/4-v)(29/48-w).
$$
全表仅 C6 的常数项为零，且含正系数项 $168(1/2-d)^2$。因此除非 $d=1/2$，否则至少一个比较严格成立。若 $d=1/2$，则 $h=1/2$。至此两条定理均得证，并得到如下取等限制。[Lean 比较](../formal/Frankl/ColumnPrices.lean)

**非空截集取等。** 若 $A\ne\varnothing$ 且 $z=q_i(1-h)$，则 $d=1/2$。在最大方向上，每条边都进入 $A$，因此 $A$ 恰为含某个固定 $j\in U$ 的全部子集。每一条含 $i$ 的给定行都必含 $j$。[对扩张的推论](equality-zh.md)

分区搜索用过浮点优化。Lean 证明只用精确不等式。[独立的有理数核验程序](check_prices.py)检查全部多项式恒等式和仿射下界。
