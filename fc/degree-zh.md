# 两个简化测试在最小可能最大度数上仍可同时失效

[英文预印本 · Hexagon 2612.10850v1](https://hexagonmath.org/2612.10850v1)

**未经独立人工同行评审的 AI 研究稿。** [English](degree.md) · [测试定义](uniform-zh.md) · [核心构造](critical-zh.md) · [核验范围](verification.md#degree-counterexamples)

**定理。** 固定 $k\ge4$，令 $r=k-1,\ D=2^r-1,\ d=\lceil D/r\rceil$。存在任意大的连通、线性、$k$ 部的 $k$ 元生成族，最大度数恰为 $d$，严格通过 Morris 和 Vaughan 两个测试，却不完备。关联图的最短圈长可以任意大。所有点的度数只有一和 $d$ 两种。

严格通过指存在正整数权重使所有 Morris 得分严格为正，并存在各项严格为正、总和严格小于一的有理数解满足 Vaughan 方程。根据[最大度数下界](sparse-zh.md)，即使允许任意相交，最大度数更小的 $k$ 元族也不可能通过弱 Morris 测试。Vaughan 的解会给出弱 Morris 不等式的非负实数解，同样受此下界约束。各测试族至少含一个完整的下半面，因此解不可能全为零。

[Long 的例子](https://hexagonmath.org/pdf/2612.01186v1#page=4)由通过同一点的十二个四元集组成。[七点例子](uniform-zh.md)把等大小生成集的个数做到了最少。本节考察最大度数能有多小。不完备指存在某个扩张使原点全部低于一半。新点仍可能出现至少一半。

## 1. 线性系统的方程

在 $n$ 个点的集合 $V$ 上对每个 $i$ 取所有不含 $i$ 的集合，再取所有包含某条过 $i$ 的边的集合。所得族为 $H_i$，大小为 $h_i$。记 $Q_{ij}=2|\{X\in H_i:j\in X\}|-h_i$，矩阵 $A$ 的非对角项为相应两点共同出现的边数，对角线为零。

设点 $i$ 的度数为 $s_i$，记 $p_i=(D/(D+1))^{s_i}$。由线性，过 $i$ 的各边删去 $i$ 后的集合两两不交。$H_i$ 缺掉的行含 $i$，在每个这样的集合上只取真子集，所以共有 $m_i=2^{n-1}p_i$ 行。在局部的 $D$ 个真子集中，每个点的出现次数减去不出现次数为 $-1$。自由点的偏差为零。从全立方体中减去这些行就有
$$
 Q_iq=\frac{m_i}{D}\big((Aq)_i-Dq_i\big),\qquad h_i=2^n-m_i .
$$
定义
$$
 B(s)=D\left(2\left(\frac{D+1}{D}\right)^s-1\right).
$$
若正有理权重 $q$ 满足
$$
 (Aq)_i-Dq_i=\sigma B(s_i)\quad(i\in V), \tag{1}
$$
则 $Q_iq=\sigma h_i$。若 $\sigma>0$，清除分母就给出严格正的 Morris 得分。向量 $q/(\sum_j q_j+\sigma)$ 满足 Vaughan 方程，总和严格小于一。若 $\sigma=0$，仍给出弱不等式和总和恰为一的等式解。[Lean 推导](../formal/Frankl/LinearMorris.lean)

以下写 $D=ar+h,\ 1\le h<r,\ d=a+1,\ b=r-h,\ x=ah-1$，并记
$$
 G=D-r+1=ar-(b-1),\qquad C=B(d),\qquad E=B(1)=D+2 .
$$
余数非零见[核心构造](critical-zh.md)。

## 2. 三类点的构造

取[参数为一的核心](critical-zh.md)。高点度数为 $d$，有 $dh$ 个高点邻居。低点度数为 $a$，有 $x$ 个高点邻居。每个低点添一条只含它和 $r$ 个私有新叶点的边。在其余各部各放一个新点。这个操作保留线性、连通性、分部和关联图的最短圈长，核心各点的度数现在全是 $d$。

在高点、低点、叶点分别赋值 $U,L,F$。把邻点权重之和减去本点权重的 $D$ 倍，得到三个数
$$
 b(dL-aU),\qquad x(U-L)-hL+rF,\qquad L-GF . \tag{2}
$$
其中高点有 $db$ 个低点邻居。叶点只看到自己的低点与同一边上的另 $r-1$ 个叶点。[计数公式](../formal/Frankl/ThreeRoles.lean)

**不完备性。** 任何符合完整判据的共同权重在所有叶点都必须为零。取叶点中的最大权重 $m$，在其唯一的边上用另 $r-1$ 个叶点作为 [Long 局部判据](https://hexagonmath.org/pdf/2612.01186v1)中的子集。于是 $m\le (r-1)m/(2^{r-1}-1)$，因 $r\ge3$ 只能 $m=0$。

取 $M=x+r+1$，并取严格正的比较向量
$$
 (U,L,F)=(dM+1,aM,1).
$$
其在 (2) 中的前两项分别为 $-ab,-1$。任何非零可行权重 $q$ 除以此向量后，最大比值为正，只能取在核心点。由这个点上的严格负值，立刻与 $Aq\ge Dq$ 矛盾。[叶点证明](../formal/Frankl/LeafLoss.lean) · [比较论证](../formal/Frankl/SparseFailure.lean)

**两个测试为何通过。** 在 (2) 中取 $(dG,aG,a)$ 得 $(0,b-1,0)$。再令 $t=b-1$，取
$$
 F=(ar-1)C+bE,\qquad L=GF+btE,\qquad
 U=L+\frac{L-tC}{a}.
$$
由于 $G\ge1,\ ar-1\ge t$，各项均为正。(2) 中第一、第三项分别为 $btC,btE$。中间一项乘以 $a$ 后为
$$
 -L-xtC+arF=t(F-bE-xC)=abtC .
$$
故 $\sigma=bt$。当 $b\ge2$ 时两个测试都严格通过。$b=1$ 时先得到弱解。[Lean 方程](../formal/Frankl/SparseVaughan.lean)

## 3. $b=1$ 时怎样严格通过

这时 $h=r-1$，有 $rd=2^r$。所以 $r$ 是二的幂且 $r\ge4$。写 $r=2^m$，则 $2m\le 2^m=r$，所以 $r^2\mid2^r$，从而 $d/r$ 为整数。并且 $a\ge3$。[整数条件](../formal/Frankl/MixedCounts.lean)

把低点分成甲、乙两类。在核心里使用下列边，规定每个点参与各类边的次数。

* 每个高点参与一条含 $h$ 个高点和两个甲点的边，参与 $d-2$ 条各含 $r$ 个高点和一个乙点的边，再参与一条纯高点边。
* 每个甲点参与 $a$ 条第一种边。每个乙点参与 $x/r$ 条第二种边及 $d/r$ 条纯乙点边。因 $x=ar-d$，这两个数是和为 $a$ 的整数。

有 $H$ 个高点时，取 $2H/(ah)$ 个甲点和 $(d-2)H/x$ 个乙点。第一种边有 $H/h$ 条，每条给甲点留两个位置。第二种边有 $(d-2)H/r$ 条，每条给乙点留一个位置。把 $H$ 放大到可以清除所有分母，包括两类纯边数的分母。匹配位置后用[分部与循环移位构造](critical-zh.md)，取连通分支，再给每个低点添一条含 $r$ 个私有新叶点的边。两种混合边保证每个分支都含有全部类型的点。

按高点、甲点、乙点、甲点的叶点、乙点的叶点依次赋权 $(U,V,L,W,F)$。式 (1) 的五种左边为
$$
 \begin{aligned}
 &2V+(d-2)L-aU,\\
 &(x+1)(U-V)-hV+rW,\\
 &x(U-L)-hL+rF,\\
 &V-GW,\qquad L-GF .
 \end{aligned} \tag{3}
$$
此时 $G=ar$。共同可行权重在所有叶点上仍必须为零。记 $M=x+1,\ K=r+1$。比较向量
$$
 ((dM+1)K,(aM+1)K,aMK,1,1)
$$
在 (3) 中前三项为 $(2-a)K,-hK+r,-1$，均严格为负。同样用最大比值可排除完备性。[Lean 证明](../formal/Frankl/MixedRoles.lean)

为解方程，令
$$
 \begin{aligned}
 Y&=aC+E,& T&=xC+Y,\\
 V_0&=d(x+1)T-2Y,& L_0&=V_0-T .
 \end{aligned}
$$
取
$$
 (U,V,L,W,F)=
 \left(r(dL_0+2Y),\,GV_0,\,GL_0,\,V_0-2xE,\,L_0-2xE\right).
$$
由于 $T>Y>E$ 且 $d\ge4$，有 $L_0>(d(x+1)-3)T>2xE$。故各项均为正。(3) 后两项均为 $2xGE$。第一项由 $V_0-L_0=T$ 化为 $2G(T-Y)=2xGC$。其余两项各减去 $2xGC$ 并除以 $r$，分别得到
$$
 \begin{aligned}
 &(x+1)(2Y-dT)+V_0-2xY=0,\\
 &2xY-2xY=0 .
 \end{aligned}
$$
因此式 (1) 成立且 $\sigma=2xG>0$。至此对所有 $k$ 都有严格解。[严格解](../formal/Frankl/StrictBudget.lean) · [给定局部计数的合并定理](../formal/Frankl/MixedCounts.lean)

## 4. 实例与整数证书

$k=4$ 时，取 [100 点上的 39 个四元集](examples/hundred.json)。四个高点组成一条边，每个高点另与两组三个低点组成两条边。把 24 个低点分成六个四元集，使此前每组三个低点都分开。每个低点的第三条边还含三个私有叶点。按高点、低点、叶点分别赋权 $33135,22317,4287$，则每行 $Q_i q=98h_i$。Vaughan 解的分母为 976,910。负证书的比较向量为 $(16,10,1)$。[证书](examples/hundred.blocks.json)

$k=5$ 的[严格实例](examples/strict.json)有 605 个点、280 条边，度数为四或一。高点、甲点、乙点及两类叶点的个数分别是 $180,40,45,160,180$。五种权重为 $(520514336,399900960,388593456,32407080,31464788)$。每行得分是 $h_i$ 的 648,000 倍，Vaughan 解的分母为 138,024,767,040。负证书的比较向量为 $(185,140,135,1,1)$。[证书](examples/strict.blocks.json)

两个实例的简化测试均从原始集合表按关联边做容斥，核对每一行。独立负证书检查器逐点枚举至多四个局部点上的子集。[复算与核验范围](verification.md#degree-counterexamples)
