# 只用内部条件时，平均大小可以低到多少

**未经独立人工同行评审的 AI 研究稿。** [English](refinement.md) · [Lean 定理](../formal/Frankl/SharpGlobal.lean) · [复算程序](check_refinement.py) · [验证范围](verification.md#refinement)

[英文预印本与引用](https://shenhuang343.github.io/frankl/frankl-internal-mean.html) · [Hexagon 2612.11167v1](https://hexagonmath.org/2612.11167v1) · [PDF](../docs/frankl-internal-mean-v1.pdf)

设 $P\subseteq 2^S$ 是由不同集合组成的有限并封闭族，称每个集合为一行。记 $s=|S|$，$m=|P|$，$w(P)=\sum_{X\in P}|X|$，$J(t)=t\log_2 t$，$J(0)=0$，$G(P)=w(P)/m-\tfrac12\log_2m$。下文对数均以 2 为底，小数均为精确值。假设满足**内部条件**
$$
 6\min_{i\in V}|U_i(P,V)|<2^{|V|},\qquad
 U_i(P,V)=\{Y\subseteq V:\exists X\in P,\ i\in X\subseteq Y\}
 \quad(\varnothing\ne V\subseteq S). \tag{1}
$$

**定理。** 无论密度多低，只要 $m\ge10$，就有
$$
 G(P)>\frac{C_*}{2}=\frac{14}{15}+\frac12\log(16/5)=1.77236928589\ldots .
 \tag{2}
$$
任取固定的最低行数 $m_0\ge10$，右端都是精确下确界，且取不到。把门槛降到九行则不成立。

[密度为 $5/16$ 的例子](profile-zh.md)在行数趋于无穷时逼近右端。它们有元素出现在超过半数的行中。[九行例子](triples-zh.md)总大小为 30，给出 $G=10/3-\log 3<7/4$。所以只需证明严格下界。由[内部行引理](truncation.md#1-internal-rows)，Frankl 猜想的严格反例必须满足 (1)。反例还要满足列频率限制，[更强的 $11/6$ 判据](adjacent-zh.md)用到了这条额外信息。这里确定的是仅凭并封闭性和 (1) 能得到的最优常数。一般 Frankl 猜想仍未解决。

[Lean 证明](../formal/Frankl/SharpGlobal.lean)显式假设 [90 条局部估计](../formal/Frankl/BlockCharts.lean)，合计 5,069 个证书叶节点。把这些估计归约成有限计算的论证和两套证书检查都在 Lean 之外。下面的分组引理、逼近构造和九行例子都无需这些假设。

## 1. 组大小在两层之间如何传递

取使 $|U_i(P,S)|$ 最小的列 $i$，记 $V=S\setminus\{i\}$。分成
$$
 A=P\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in P\}.
$$
在一般情形，两族 $A,B$ 都在底集 $V$ 上。如果 $B$ 并封闭且 $A\vee B\subseteq B$，称这一对稳定，其中 $\vee$ 表示各取一行求并得到的族。用 $\uparrow F$ 表示 $F$ 在其立方体内的向上闭包。

对 $X\subseteq V$，把包含的 $F$ 中各行与 $X$ 完全相同的所有 $W\subseteq V$ 放入同一组 $[X]_F$。若 $F$ 并封闭，在 $\uparrow F$ 内这相当于按包含的最大一行分组。对正整数 $k$ 记
$$
 T_k(F)=\{X\in\uparrow F:|[X]_F|\le k\},\quad
 t_k(F)=|T_k(F)|/2^{|V|},\quad h_F=|\uparrow F|/2^{|V|}.
$$
并封闭时 $T_1(F)$ 恰为[最大递增子族](quarter.md#2-the-split-and-the-certificates) $I(F)$。简记 $x_F=t_1(F)$。

**引理。** 对同一立方体上的任意稳定对和任意 $k$，
$$
 T_k(A)\vee B\subseteq T_k(B),\qquad
 t_k(A)h_B\le t_k(B). \tag{3}
$$
固定 $Y\in B$。对 $W\in[X\cup Y]_B$，必有 $Y\subseteq W$。将 $W$ 映到 $W\setminus(Y\setminus X)$。由于删去的是固定且必含的一部分，这是单射。任取 $R\in A$，有 $Y\cup R\in B$。于是
$$
 R\subseteq W\ \Longleftrightarrow\ R\subseteq X\cup Y.
$$
两边再要求 $R$ 与 $Y\setminus X$ 不交，就得到 $R\subseteq W\setminus(Y\setminus X)$ 当且仅当 $R\subseteq X$。所以目标落在 $[X]_A$，得到组大小的比较和第一个包含关系。再用[并集族大小不等式](README.md#1-size-of-a-family-of-unions)即得乘积界。若 $X\in\uparrow B$，取 $Y\subseteq X$ 还给出 $[X]_B\subseteq[X]_A$。

将两层还原成 $P$，有
$$
 2t_{2k}(P)\ge t_k(A)+t_{2k}(B). \tag{4}
$$
对下层点 $X$，同组的点删去 $i$ 后落在 $[X]_A$ 中，每点至多有两个原像。对 $X\in\uparrow B$ 对应的上层点，它的同组点都在上层，且单射到 $[X]_B$。两份贡献不交。见[单射的形式化](../formal/Frankl/ClassRefinement.lean)和[与取补后生成类的对应](../formal/Frankl/BlockLevels.lean)。

## 2. 局部估计

对 $n$ 点上的 $F$ 记
$$
 p_F=|F|/2^n,\quad S_F(u)=((n+u)|F|-2w(F))/2^n .
$$
则 $2S_P(L)=S_A(L+1)+S_B(L-1)$。最小上影分层给出稳定对，由 (1) 有 $h_B<1/3$。对 $j\in V$，投影得到 $2|U_j(A\cup B,V)|\ge2^{|V|}h_B$。下面各局部估计只要求稳定性、该投影条件和 $h_B\le1/3$。

沿用[带符号估计中的 50 条](signed.md#5-the-remaining-local-estimates)，其中已包含更早的五条和十九条，再加[从 P21 到 Z28 的七条](endpoint.md#1-an-upper-score-at-115)，合计 $2737+332$ 个叶节点。若 $x_B\le1/9$，由 $.2\,\mathrm{Q2}+.8\,\mathrm{Q9y}$ 已得 $.0994<.1$，足以推出 P11。这一步已[写入 Lean](../formal/Frankl/DenseGap.lean)。

下面为上层族 $F$ 增加 33 条估计，字母 B 和 D 代表第三节中的用途。每行的含义为
$$
 l\le h_F\le r,\quad t_1(F)\ge a h_F,\quad
 t_2(F)\ge z h_F,\quad t_1(F)\le v
 \quad\Longrightarrow\quad S_F(u)\le c . \tag{5}
$$
若 $a=z$，第二个下界由第一个自动推出。

| 编号 | $u$ | $l$ | $r$ | $a$ | $z$ | $v$ | $c$ | 叶节点 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B17a | 117/100 | 0 | 1/3 | 0 | 0 | 1 | 99/5000 | 291 |
| B17b | 117/100 | 0 | 1/3 | 1/40 | 23/400 | 1 | 33/2000 | 57 |
| B17c | 117/100 | 0 | 1/3 | 33/1000 | 7/100 | 1 | 23/2000 | 62 |
| B17d | 117/100 | 0 | 1/3 | 1/25 | 17/200 | 1 | 1/200 | 43 |
| B17e | 117/100 | 0 | 1/3 | 43/1000 | 19/200 | 1 | 1/500 | 55 |
| B17n | 117/100 | 1/64 | 1/3 | 23/500 | 1/10 | 1 | 0 | 62 |
| B17q | 117/100 | 0 | 1/3 | 9/250 | 3/40 | 1 | 39/5000 | 75 |
| B17t | 117/100 | 0 | 1/3 | 3/100 | 13/200 | 1 | 13/1000 | 86 |
| D17 | 217/100 | 0 | 1/3 | 3/25 | 3/25 | 23/200 | 73/800 | 24 |
| D17a | 217/100 | 0 | 1/3 | 0 | 0 | 23/200 | 47/500 | 58 |
| D17r | 217/100 | 0 | 1/4 | 0 | 0 | 1 | 9/125 | 12 |
| D17s | 217/100 | 0 | 3/10 | 0 | 0 | 1 | 79/1000 | 62 |
| D17t | 217/100 | 0 | 1/5 | 0 | 0 | 1 | 1/25 | 54 |
| D17v | 217/100 | 0 | 23/100 | 0 | 0 | 1 | 57/1000 | 12 |
| B40n | 7/5 | 1/64 | 1/3 | 11/100 | 11/100 | 1 | 0 | 21 |
| B40q | 7/5 | 0 | 1/3 | 6/125 | 1/10 | 1 | 79/5000 | 109 |
| B40r | 7/5 | 0 | 1/3 | 11/200 | 11/100 | 1 | 119/10000 | 88 |
| B40t | 7/5 | 0 | 1/3 | 39/1000 | 2/25 | 1 | 19/1000 | 60 |
| D40b | 12/5 | 0 | 1/3 | 0 | 0 | 3/50 | 129/1000 | 35 |
| D40r | 12/5 | 0 | 6/25 | 0 | 0 | 1 | 79/1000 | 14 |
| D40s | 12/5 | 0 | 3/10 | 0 | 0 | 11/50 | 23/200 | 18 |
| D40t | 12/5 | 0 | 11/40 | 0 | 0 | 11/50 | 13/125 | 26 |
| D40v | 12/5 | 0 | 8/25 | 0 | 0 | 11/50 | 51/400 | 37 |
| D40y | 12/5 | 0 | 1/3 | 0 | 0 | 11/50 | 67/500 | 37 |
| B60l | 8/5 | 0 | 1/3 | 7/200 | 2/25 | 1 | 33/1000 | 81 |
| B60n | 8/5 | 0 | 1/3 | 39/500 | 27/200 | 1 | 13/500 | 34 |
| B60q | 8/5 | 0 | 1/3 | 13/250 | 13/250 | 1 | 3/100 | 401 |
| B60s | 8/5 | 0 | 1/3 | 13/100 | 13/100 | 1 | 17/2500 | 26 |
| B60w | 8/5 | 0 | 1/3 | 1/8 | 17/100 | 1 | 17/2000 | 17 |
| D60q | 13/5 | 0 | 6/25 | 0 | 0 | 1 | 103/1000 | 7 |
| D60s | 13/5 | 0 | 3/10 | 0 | 0 | 9/40 | 4/25 | 7 |
| D60v | 13/5 | 0 | 1/3 | 0 | 0 | 11/100 | 859/5000 | 19 |
| D60y | 13/5 | 0 | 1/3 | 0 | 0 | 9/40 | 9/50 | 10 |

沿用[此前的有限计算](quarter.md#2-the-split-and-the-certificates)，其基础是[延迟转移估计](../layers/README.md#4-the-score-and-five-certificates)和 [Aguilera](https://hexagonmath.org/pdf/2612.08211v1)、[Long 第 2 版](https://hexagonmath.org/pdf/2612.08301v2)的最小上影次序。这里作如下修改。对上影密度所在的区间 $[\ell,q]\subseteq[l,r]$，使用 $H\ge2$ 层，要求
$$
 a\ell\le t_1\le\min(v,q),\qquad z\ell\le t_2,\qquad
 t_1\le t_2\le\cdots\le t_H\le q .
$$
这些限制是 (5) 中前提的放宽。在共用网格中加入 $a\ell,z\ell,\min(v,q)$。在目标函数为仿射的每一片内，若一段连续相等的坐标在网格之外，取极大的一段整体移动，直到遇到网格点或相邻的一段。可以选择使目标值不降的方向。不断重复就能在网格上达到最大值。[证书树](refinement/)在每次分割时把共同端点留在两侧。[整数向外舍入](projected.py)与[精确有理数计算](projected_exact.py)都在[新增的全部 2,000 个叶节点](check_refinement.txt)给出严格比较。

还需要两条[解析补充](../formal/Frankl/BlockScores.lean)。

* 当 $h_F\le1/64$ 且 $x_F\ge.04h_F$ 时，取完整高度的[边界估计](levels.md#2-bounding-the-boundary-by-height)给出 $(2w(F)-n|F|)/2^n\ge6p_F-O/2^n$，其中 $O$ 为所有组的总代价。[代价的线性界](../formal/Frankl/OmissionCost.lean)取参数四给出 $O/2^n\le3p_F+h_F/16$。又 $h_F\le25p_F$，故 $S_F(1.4)\le0$。这把 B17n 和 B40n 的上影范围向下扩展到了零。
* 当 $x_F\ge.115$ 时，[单元素组估计](endpoint.md#1-an-upper-score-at-115)给出
$$
 S_F(2.17)\le .585 h_F-.415x_F-\max(0,\min(x_F/2,1/4-x_F))
 \le73/800 .
$$
最后一步用 $h_F\le1/3$，在 $1/6$ 和 $1/4$ 分段即可。于是 D17 与 D17a 均可去掉单元素组密度的上限。

## 3. 连续删两列得到三条直线

设 $s\ge7$。第一次按最小上影分出 $A,B$，再对 $A$ 按其自身最小上影分出 $C,D$。记
$$
 x=x_C,\quad h=h_D,\quad y=x_D,\quad a=x_A,\quad z=t_2(A).
$$
由[递增子族的估计](inside.md#1-how-the-two-faces-interact)、(3) 和 (4)，
$$
 hx\le y\le h\le1/3,\qquad 2a\ge hx+y,\qquad 2z\ge x+y. \tag{6}
$$
由 (3)，表中 B 类的两个下限只需对 $a,z$ 核实。D 类对 $x_D/h_D$ 的下限只需对 $x$ 核实，写成交叉乘积后也适用于 $h_D=0$。

由[离散估计](levels.md#4-parity-and-the-dense-range)和[递增子族的界](inside-zh.md)，
$$
 p_C\le\min(1/3,7/30+x/2),\quad
 S_C(4)+\max(0,\min(1/30,19/240-x/2))<2/3.
$$
第二式用到 $S_C(4)<2/3$。当维数至少为六时，套用[第一组二择一估计](spectrum.md#2-from-the-singletons-to-the-original-family)，并用 $5/16-p_C\ge19/240-x/2$。当维数为五时，$32S_C(4)\le\min(21,12+|C|)$。至多八行则上界至多为 20，至少九行则 [$32x\ge5$](../formal/Frankl/DenseSix.lean)。因此对 $L\ge2$，
$$
 S_C(L+2)<L/3-\delta_L(x),\qquad
 \delta_L(x)=\max(0,\min(1/30,19/240-x/2))+(L-2)(1/10-x/2)_+ .
 \tag{7}
$$

下面三次计算分别给出
$$
 S_D(L)+2S_B(L-1)\le r+\delta_L(x),\qquad
 S_P(L)<(L/3+r)/4=Q. \tag{8}
$$
因为 $4S_P(L)=S_C(L+2)+S_D(L)+2S_B(L-1)$，严格号来自 (7)。

| $L$ | $r$ | $Q$ | Lean |
|---:|---:|---:|---|
| 2.6 | .232 | 103/375 | [五种情形](../formal/Frankl/BlockLine60.lean) |
| 2.4 | 19/120 | 23/96 | [七种情形](../formal/Frankl/BlockLine40.lean) |
| 2.17 | 73/800 | 391/1920 | [五种情形](../formal/Frankl/BlockLine17.lean) |

复算 (8) 第一式时在表中补充以下数值。将 $S_D(2.2)\le.1$ 与 $S_D(3)\le1/3$ 插值，得到在 2.4 和 2.6 处的上界 $(7L-13)/24$。对 B 类，用 Q5 与 P 得 $S_B(1.4)\le.0276$，用 P 与 A18 得 $S_B(1.6)\le.03684$，若 $a\ge.11$ 则用 H3x 与 A18 得 $S_B(1.6)\le.0255$。

以下有限划分与 Lean 中的分情况证明互相独立。对 $h,y$ 所在的 $[0,1/3]^2$ 按每个 D 上限分割。下标 $0,1$ 分别表示左、右端点。舍去 $y_0>h_1$ 的矩形，令 $l'=\max(h_0,y_0)$ 和 $Y(x)=\max(y_0,l'x)$。对于阈值为 $i,j$ 的 B 类规则，检验 $2i\le l'x+Y(x)$ 和 $2j\le x+Y(x)$。将 $x$ 所在的 $[0,1/3]$ 按 D 类下限和以下可能改变检验结果的值分割，
$$
 (2i-y_0)/l',\quad i/l',\quad 2j-y_0,\quad 2j/(1+l') .
$$
略去分母为零或不在区间内的值。每个所得区间 $[x_0,x_1]$ 取 $x_0$ 处能用的最小上界 $b,d$ 分别用于 B 和 D，D 的上限检验取 $h_1,y_1$。由 (6)，两个上界在区间上都有效。因损失项不增，只需检验 $2b+d\le r+\delta_L(x_1)$。[有理数复算](check_refinement.py)依次覆盖 123、141 和 210 个区域，每条直线的最小余量均为零。

例如取 $L=2.17$，$.2\le h\le.23$。D17v 和 B17a 给出 $d+2b=.0966$。若 $x\le.155$，损失项至少为 $.0966-.09125$。若 $x\ge.155$，则 (6) 给出 $a\ge.031$ 和 $z\ge.093$，由 B17t 得 $d+2b\le.083$。[形式化证明](../formal/Frankl/BlockAssembly.lean)也使用这一思路。

第二条直线还能加强。若 $y\ge.22$，由 (6) 有 $a\ge.11$，由 B40n 得 $S_B(1.4)\le0$。若 $y\le.22$，这一范围的 106 个区域余量至少为 $1/1875$，故在该分支下可把 $r$ 换为 $79/500$。特别地，
$$
 S_B(1.4)\le0\qquad\text{或}\qquad S_P(2.4)<479/2000.
$$
[定量稳定性定理](concentration-zh.md)会用到这一点。

## 4. 插值与归纳

令 $R=2^s/m$，$E(P)=2w(P)-J(m)$。目标是 $E(P)>C_*m$。[密度五分之一的证明](endpoint-zh.md)已包括 $R\le5$ 及六点上至少十行的所有情形。由[离散估计](levels.md#4-parity-and-the-dense-range)可排除更小维数。当 $5\le R\le39/5$ 时，在下列分点给出的三个区间依次用 (8) 的三条直线，
$$
 5,\quad57/10,\quad32/5,\quad39/5 .
$$
于是 $E(P)/m>\log R+L-QR$，右端在每一段上都是凹函数。$32/5$ 处相邻两个表达式都恰为 $C_*$。其余三点的对数下界依次取 $65/28,118/47,649/219$。比较整数次幂即可验证这些下界，并得到至少 $709/200>C_*$，最后一步用 $(16/5)^{87}<2^{146}$。见[端点核验](../formal/Frankl/BlockKnots.lean)。

当 $R\ge39/5$ 时重新记 $a=|A|,b=|B|$。有
$$
 E(P)-E(A)\ge(709/200)b . \tag{9}
$$
若 $b=0$ 则等号成立。若 $R\ge16$ 或 $h_B\le1/11$，由[稀疏情形的估计](signed.md#4-uniform-estimates-for-sparse-faces)可得 $4b$。其余情形由并集族大小不等式得到 $a/b\le1/h_B\le11$。对[十五段](signed.md#5-the-remaining-local-estimates)中右端点为 $v$ 的一段，取参数 $u=3/2$ 下可用的上界 $D$。与[相邻行数的推导](adjacent.md#3-bounds-at-a-deletion)相同，在 $R=39/5,22$ 验证
$$
 5/2+\log R-v\log(1+1/v)-D(1+v)R/2\ \ge709/200 .
$$
再用凹性、$S_B(3/2)\le D$ 及 $t\log(1+1/t)$ 的单调性即可。见[形式化计算](../formal/Frankl/BlockTail.lean)。

对 $s$ 归纳。若 $10\le m\le12$，用 [$w\ge4m-5$](triples-zh.md) 并比较整数次幂。若 $a\ge10$，对 $A$ 用归纳假设，再用 (9)。若 $a\le9$ 且 $m\ge13$，则 $a/b\le9/4$。当 $39/5\le R\le8$ 时，上式取 $v=9/4,D=.03$，再用 $\log(13/9)\le8/15$，在两个端点均得到增量至少 $3.87b$。从 $R=8$ 起使用[已有增量界](adjacent.md#3-bounds-at-a-deletion) $3.87b-.074a$。两种情形均有
$$
 E(A)+3.87b-.074a>(709/200)(a+b).
$$
两边之差随 $b$ 增加，只需取 $b=13-a$。由[小行数的界](quarter-zh.md)，$a\le4$ 时 $E(A)\ge4(a-1)$，$5\le a\le9$ 时 $E(A)\ge8a-12-J(a)$。由凹性只需验 $a=0,4,5,9$，用 $\log5\le7/3$ 与 $\log9\le3.17$ 即可。[归纳完成](../formal/Frankl/BlockBase.lean)。

(2) 的等价整数形式为
$$
 (16m)^{15m}2^{28m}<5^{15m}2^{30w(P)}.
$$
[SharpGlobal](../formal/Frankl/SharpGlobal.lean)证明了这一形式、严格下界、自然数有限子集所成有限族上的精确下确界、不能取等，以及九行时的障碍。
