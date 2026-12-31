# 逐面判定 Frankl 完备性

**未经独立人工同行评审的 AI 研究稿。** [English](README.md) · [Lean 等价定理](../formal/Frankl/FaceNetwork.lean) · [求解器与证书](algorithm.md) · [核验范围](verification.md)

[流判据与有限见证（12 页英文稿）](../docs/frankl-flow-v1.pdf) · [TeX 源码](../docs/frankl-flow-v1.tex) · [复编与表格复算](verification.md#flow-preprint)

[内部密度 31/128](thirty-one-zh.md) · [五列起的完备性](../formal/Frankl/ThirtyOneDensity.lean) · [严格多数区间](../formal/Frankl/ThirtyOneGap.lean) · [294 个恒等式](verification.md#density-at-31128)

[精确阈值](pair-optimum-zh.md) · [全维分类](pair-models-zh.md) · [十一列以内计数](pair-finite-zh.md) · [十二至十七列](pair-second-zh.md) · [Lean](../formal/Frankl/PairAll.lean) · [核验范围](verification.md#the-exact-fixed-pair-threshold)

[固定两列的极值比例](pair-limit-zh.md) · [433/512 判据](pair-433-zh.md) · [Lean](../formal/Frankl/PairLargest.lean) · [流证书与二进制递推](check_pair_limit.py) · [验证范围](verification.md#the-fixed-pair-limits) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1)

[固定两列的 217/256 判据](pair-density-zh.md) · [Lean](../formal/Frankl/PairDensity.lean) · [流证书核验](check_pair_density.py) · [核验范围](verification.md#the-217256-bound)

[固定两列的 55/64 判据](pair-face-zh.md) · [Lean](../formal/Frankl/PairFiftyFive.lean) · [独立程序](check_pair_face.py) · [核验范围](verification.md#density-over-a-pair)

[七列不完备族的唯一极值](seven-density-zh.md) · [C++ 检查程序](check_seven_density.cpp) · [整数证书](seven_density.weights) · [平票情形](check_seven_traces.py) · [核验范围](verification.md#seven-column-maximum) · [Hexagon 2612.12142v1](https://hexagonmath.org/2612.12142v1)

[两三元集的精确行数](overlap-zh.md) · [Blok 问题的全部规模](overlap-size-zh.md) · [外部频率与 Frankl 等价式](overlap-exterior-zh.md) · [Lean](../formal/Frankl/NearFrontier.lean) · [核验范围](verification.md#two-overlapping-triples) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1)

[五列起四分之一即足够](endpoint-zh.md) · [Lean 主定理](../formal/Frankl/SharpQuarter.lean) · [完整分类](../formal/Frankl/QuarterProduct.lean) · [核验范围](verification.md#inclusive-endpoint) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1)

[四分之一界及严格多数区间](quarter-zh.md) · [Lean 主定理](../formal/Frankl/FourthDensity.lean) · [端点结构](../formal/Frankl/FourthFree.lean) · [核验范围](verification.md#quarter-threshold)

[用三列计数将内部密度界降到 39/148](census-zh.md) · [55 个有理恒等式](triple-identities.md) · [Lean 主定理](../formal/Frankl/TripleDensity.lean)

[最小正差值的九倍下界与取等结构](ninefold-zh.md) · [Lean 最优界](../formal/Frankl/FreshMinimum.lean) · [取等分类](../formal/Frankl/RayRigidity.lean)

[从至多一半到同时恰好一半](neutral-zh.md) · [统一倍数的完整分类](multipliers-zh.md) · [Lean 最优性](../formal/Frankl/UniversalSharp.lean)

[逐列指定相对于一半的差值](bias-zh.md) · [有限规模上界](../formal/Frankl/NearColumns.lean) · [两个 17 列的构造](signed_seven.py) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1)

[指定全部内部行时严格多数的充要判据](atoms-zh.md) · [内部密度 11/40 与取等分类](sections-zh.md) · [44 个恒等式](section-identities.md)

指定一些集合后，能否保证每个包含它们的有限并封闭族中，都有一个**原底集内的元素**至少出现一半？下面把这个问题化为共用同一组元素权重的 $n$ 个网络流问题。指定集合之间的交集不受限制。若事先固定权重，化简前后这组权重的可行性也完全相同。

设 $V$ 是有 $n\ge1$ 个标记元素的有限集，$P\subseteq2^V$ 是任意指定的集合族。称包含 $P$ 的有限并封闭族 $F$ 为扩张，各行都是有限集，允许引入任意多个新元素。若每个扩张中都有某个标记元素至少出现一半，则称 $P$ 在 $V$ 上 **Frankl 完备**，简称 FC。常取 $V=\bigcup P$。不完备的配置仍允许新元素有高频率，因而不能由此得到 Frankl 猜想的反例。

给定 $q_i\ge0$，记
$$
 b_i(H)=2|\{X\in H:i\in X\}|-|H|,\qquad L_q(H)=\sum_{i\in V}q_i b_i(H).
$$
称 $H\subseteq2^V$ 为稳定测试族，若它并封闭，且任意 $X\in H$ 和 $Y\in P$ 都满足 $X\cup Y\in H$。允许 $H$ 为空族。

## 1. 两个等价定理

**定理 1。** 对每个固定的非负实向量 $q$，下列条件等价。

1. 任意扩张 $F$ 都有 $L_q(F)\ge0$。
2. 任意稳定测试族 $H$ 都有 $L_q(H)\ge0$。
3. 只要并封闭族 $P\subseteq H\subseteq2^V$ 对**某个** $i\in V$ 包含 $V\setminus\{i\}$ 的**全部**子集，就有 $L_q(H)\ge0$。
4. 下述 $n$ 个网络流问题在权重 $q$ 下都可行。

**定理 2。** $P$ 完备当且仅当存在满足 $\sum_i q_i=1$ 的权重通过定理 1 的测试。可用 $O(n^2 2^n)$ 个变量与约束的线性规划判定。若不完备，则存在概率向量 $u$、实数 $\epsilon>0$，以及按每个标记点 $i$ **各选一个**的第 3 项测试族 $H_i$，使 $H_i$ 包含避开 $i$ 的全部集合，且
$$
 L_u(H_i)\le-\epsilon\qquad(i\in V).
$$
反过来，这样的证书也足以证明不完备。

第 2 项沿用 [Poonen 判据](https://doi.org/10.1016/0097-3165%2892%2990068-6)的稳定测试，采用[作者对定理 1 的勘误](https://math.mit.edu/~poonen/papers/errata.pdf#page=2)中的包含关系。第 3 项允许上半面是满足指定条件的**任意**递增族。Morris 提议每个方向只测最小的上半面，[Pulaj 的命题 11、12 及推论 6](https://arxiv.org/pdf/1702.05947v2#page=19)已给出反例，见[七点比较](#5-七点例子)。对于两两相交至多一个点的线性系统，[Long 定理 1](https://hexagonmath.org/pdf/2612.01186v1)利用互不相交的花瓣给出了相对于关联表长度为多项式规模的判据。这里的一般线性规划相对于整个立方体的大小为多项式规模，相对于 $n$ 仍是指数规模。

## 2. 网络和割

固定 $i\in V$，令 $S=V\setminus\{i\}$，定义递增族
$$
 E_i=\{Y\subseteq S:\text{对每个含 }i\text{ 的 }X\in P,\ Y\cap X\ne\varnothing\}.
$$
在 $2^S$ 中，每当 $j\in S\setminus Y$ 就画一条向上弧 $Y\to Y\cup\{j\}$，容量为 $q_j$。每个 $Y\in E_i$ 的净流入至少为 $q_i$，在 $E_i$ 外不要求平衡。不同网络的流量独立选择。每条弧分配一个非负变量即可得到定理中的规模。

对 $D\subseteq2^S$，令 $c_q(D)$ 为进入 $D$ 的弧的容量之和。流量可行等价于
$$
 c_q(D)\ge q_i|D|\qquad(D\subseteq E_i). \tag{1}
$$
必要性由净流入求和得到。反过来，在满足容量限制的流中，使 $E_i$ 上各点净流入不足的正部的平方和最小。若尚有不足，记这些点为 $D$。则进入 $D$ 的弧全部饱和，离开 $D$ 的弧流量全为零。否则沿改善方向调节一个足够小的 $\delta>0$，会把某个缺口 $a>\delta$ 减至 $a-\delta$，另一端的损失至多 $\delta^2$，平方和严格下降。于是 $c_q(D)$ 就是 $D$ 的总净流入，与 (1) 矛盾。[Lean 流量证明](../formal/Frankl/DeficitEnergy.lean)

只需对递增的 $D$ 检查 (1)。取 $c_q(D)-q_i|D|$ 的最小解中最大的一个。沿任意方向 $k\in S$ 将其分为两面 $(A,B)$，考虑
$$
 (A,A\cup B),\qquad(A\cap B,B).
$$
二者都包含于 $E_i$，大小之和是原来的两倍。沿 $k$ 进入的容量均不变。其他方向的容量之和至多为原来的两倍，这是有向割容量的次模性，也可逐边验证。两者必然都是最小解，故由大小最大可知 $A\subseteq B$。这对每个 $k$ 都成立。

对递增的 $D\subseteq E_i$，从 $2^V$ 中删除 $\{V\setminus Y:Y\in D\}$，所得 $H_i(D)$ 包含 $P$ 和整个下半面，上半面递增，因此并封闭。反过来，第 3 项的任意此类族都有这种形式，因为同整个下半面取并会强制上半面递增。按方向 $j$ 配对可知
$$
 b_i(H_i(D))=-|D|,\qquad
 b_j(H_i(D))=\sum_{Y\in D}(2\mathbf1_{j\in Y}-1)=|\partial_j D|\quad(j\ne i).
$$
于是 $L_q(H_i(D))=c_q(D)-q_i|D|$。这证明了 $3\iff4$。显然 $1\Rightarrow3$。对于 $2\Rightarrow1$，按行在 $V$ 外的部分分组。每组在 $V$ 内的投影是稳定测试族，各组的 $b_i$ 相加正好还原原族的 $b_i$。

## 3. 为什么割不等式足以控制所有稳定测试族

下面证明 $4\Rightarrow2$。采用 [Aguilera 引理 7](https://hexagonmath.org/pdf/2612.08211v1) 和 [Long 引理 3、4](https://hexagonmath.org/pdf/2612.08301v2) 中的生成元转移思路，按方向给边赋予不同权重，保留走出定义域的贡献。对任意稳定测试族 $H$，将得到
$$
 L_q(H)\ge\sum_{X\in H}\sum_{j\in I_H(X)}q_j,\qquad
 I_H(X)=\bigcap_{\substack{T\in H\\T\subseteq X}}T. \tag{2}
$$

将 $H$ 的各行在 $V$ 中取补集，得到交封闭族 $C$。用 $K$ 表示它的下闭包。对 $y\in K$，令 $x(y)$ 为 $C$ 中包含 $y$ 的最小行。写 $G_X=\{y:x(y)=X\}$，$J_X=|G_X|$，$v(y)=1/J_{x(y)}$，在 $K$ 外取零。每类总权重为一。若 $C$ 中 $X\subseteq Z$，则添上 $Z\setminus X$ 把 $G_X$ 单射到 $G_Z$，所以 $v$ 递减。

把 $E_i$ 定义中的 $P$ 换成 $P\cup H$ 得到 $B_i\subseteq E_i$。对 $y\in K$，
$$
 y\in B_i \quad\Longleftrightarrow\quad i\in x(y)\setminus y .
$$
事实上，$V\setminus x(y)$ 是 $H$ 中与 $y$ 不交的最大一行。$P$ 中与 $y$ 不交的行可与这一行取并，因此无法增加新元素。

在 $2^{V\setminus\{i\}}$ 上对 $v\mathbf1_{B_i}$ 的各个正等高集应用 (1)，然后按高度积分，即有限个台阶宽度的加权求和。每条弧贡献函数增量的正部。由于 $v$ 递减，只有进入 $B_i$ 时才可能有贡献，且其值为终点的 $v$。记方向 $j$ 上的这些值之和为 $a_{ji}$，令 $a_{ii}=0$，便有
$$
 q_i\sum_{y\in B_i}v(y)\le\sum_{j\in V}q_j a_{ji}. \tag{3}
$$

令 $\Delta_j=\sum_{y\subseteq V}(v(y)-v(y\cup\{j\}))$。我们证明
$$
 \Delta_j\ge 2\sum_i a_{ji} +|\{T\in H:j\in I_H(T)\}| . \tag{4}
$$
从 $G_X$ 的生成元沿 $j$ 走出 $K$，恰好意味着 $V\setminus X$ 在 $H$ 中的每个子行都含 $j$。这是因为同该生成元不交的所有行恰好就是这些子行。每类总权重为一，故退出的边给出最后一项。同一类内部的边没有贡献。

剩下的边按两端生成的行 $X\to Z$ 分组。此时 $j\notin X$，$Z=x(X\cup\{j\})$。给 $X$ 的任一生成元添上 $j$ 都会生成 $Z$，因为先取闭包再添 $j$ 后取闭包，与先添 $j$ 再取闭包的结果相同。写 $u=J_X/J_Z$ 和 $h=|Z\setminus(X\cup\{j\})|$。该组对左边贡献 $1-u$，对右边两倍进入量贡献 $2hu$。在上端再添这 $h$ 个额外点的任意子集，仍生成 $Z$。与 $X$ 取交能还原起点，故 $2^hu\le1$。

* 若 $Z\setminus\{j\}\notin C$，每个起点还可只添上 $h$ 个额外点。闭包包含 $Z\setminus\{j\}$ 又包含于 $Z$，所以是 $Z$。这批额外生成元不含 $j$，故 $(2^h+1)u\le1$，从而 $2hu\le1-u$。
* 若 $Z\setminus\{j\}\in C$，对到达 $Z$ 的所有 $r$ 组求和。上端互不相交，故 $\sum u\le1$。其中来自 $Z\setminus\{j\}$ 的一组有 $h=0$。其他各组均有 $2hu\le1$，所以 $\sum 2hu\le r-1\le\sum(1-u)$。

这证明了 (4)。在方向 $j$ 上配对，并利用每类总权重为一，得到
$$
 b_j(H)=\Delta_j-2\sum_{y\in B_j}v(y).
$$
乘 $q_j$ 后求和，合并 (3) 和 (4) 即得 (2)，从而证明定理 1。[Lean 加权转移](../formal/Frankl/FaceTransfer.lean) · [扩张等价](../formal/Frankl/FaceExtensions.lean)

## 4. 共同权重与每点一个反向证书

如果有满足定理 2 的共同权重，直接加权平均就得到完备性。设不存在这样的权重。在概率单纯形上选取 $u$，使
$$
 t=\min_H L_u(H)
$$
最大，其中 $H$ 遍历定理 1 第 3 项的测试族。它们有限，且包括整个立方体。由连续性存在最大解，且 $t<0$。固定 $i$，令 $\delta=-t/(2\cdot 2^n)>0$。在 $(u+\delta e_i)/(1+\delta)$ 处至少有一个测试族 $H$ 的分数不超过 $t$，故
$$
 L_u(H)+\delta b_i(H)\le(1+\delta)t<t\le L_u(H).
$$
因此 $b_i(H)<0$，又因 $b_i(H)\ge-2^n$，可知 $L_u(H)\le t/2$。第 2 节的公式说明除指定方向外其余各列的差值都非负，故这个族必定以 $i$ 为指定方向。取其为 $H_i$，令 $\epsilon=-t/2$。

反过来，假定有上述反向证书。先取 $F=\bigcap_i H_i$，它并封闭且包含 $P$。只要仍有标记点 $i$ 在 $F$ 中至少出现一半，便选取该点的测试族 $H_i$。写 $S=V\cup\bigcup F$，另取新点 $a$，向 $F$ 加入下列各行
$$
 \{a\}\cup X,\qquad X\in(2^S\setminus2^V)\cup H_i .
$$
新上半面并封闭。同旧行取并也仍在上半面，因为只要出现 $V$ 外的旧点就自动入选，而旧族中完全位于 $V$ 内的行一直不变，均在 $H_i$ 中。两个完整立方体在每个标记点上的差值都为零，故差值向量恰好增加 $b(H_i)$。

每步使 $L_u(F)$ 至少减少 $\epsilon$。每个标记点的差值始终不低于 $-2^n$，因为初始满足，且仅选中的点可能下降，它在这一步前的差值非负。因此 $L_u(F)\ge-2^n$，过程必定在有限步后停止，所有标记点的差值都为负。定理 2 得证。[Lean 证明](../formal/Frankl/CompleteTest.lean)允许从无限标号集中取新点，所讨论的每一族和每一行都是有限的。

## 5. 七点例子

[Pulaj 的反例](https://arxiv.org/pdf/1702.05947v2#page=19)由 $23467,1234,1346,567,347$ 生成，数字串代表集合。用他的权重 $(7,5,12,12,10,14,16)$，Morris 七个测试的得分为 $(0,72,0,0,0,4,0)$。在第 3 个方向改取由 $\{4\}$ 和 $\{1,7\}$ 向上生成的 $D$，得到差值向量 $(8,0,-40,24,0,0,8)$，得分 $-8$。交换 3 和 4 后再次得到 $-8$。这排除了该权重。要排除所有权重，把原来第 3、4 个测试替换为这两个，按 $(38,4,109,109,32,40,80)$ 取线性组合，七个差值就都严格为负。

在仓库根目录使用 Python 3.10 或更新版本，无需第三方包。

```sh
python3 -IBS fc/solve.py fc/examples/pulaj.json > /tmp/pulaj-result.json
python3 -IBS fc/verify.py fc/examples/pulaj.json /tmp/pulaj-result.json
```

求解器会自动生成一组可行的整数系数，可能比上面手工简化的系数大。[核验记录](verification.md)列明了数学证明、程序和有限测试各自的范围。Frankl 猜想的一般情形仍然开放。
