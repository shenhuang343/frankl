# 排序停止后，各层以上的平均行大小

**AI 研究稿，未经独立人工同行评审。** [English](boolean.md) · [投影中的应用](orders-zh.md) · [小维数记录](rank-check.txt) · [复算说明](verification.md#rank-tails-and-fifteen-edges)

设 $S$ 含 $s\ge1$ 个元素，$K\subseteq 2^S$ 并封闭且含空集。对每个 $i\in S$ 要求
$$
 U_i=\{Y\subseteq S:\exists X\in K,\ i\in X\subseteq Y\},\qquad
 |U_i|\ge 2^{s-1}/3 . \tag{1}
$$
这是[按最小下影排序](fourteen-zh.md#1-六列从哪里来)时，剩下 $S$ 后停止选择的条件。由各点都有见证行及并封闭性得 $S\in K$。

取非空并封闭族 $R\subseteq2^S$，要求 $R$ 的任一行并入 $K$ 的任一行后仍属于 $R$。于是 $S\in R$。定义
$$
 c(R)=\sum_{X\in R}(2|X|-s),\qquad
 I_R(X)=\bigcap_{\substack{Y\in R\\Y\subseteq X}}Y \qquad (X\in R).
$$

**定理。** 在 (1) 下有
$$
 c(R)\ \ge\ \sum_{X\in R}|I_R(X)|\ \ge\
 \sum_{X\in\min_{\subseteq}R}|X|. \tag{2}
$$
对于 $0\le j\le s$，记 $R_j=\{X\in R:|X|\ge j\}$。则
$$
 \frac{c(R_j)}{|R_j|}\ \ge\
 \frac{j\binom sj}{\sum_{k=j}^s\binom sk} . \tag{3}
$$
右边正是从全部至少含 $j$ 个元素的子集中等概率抽取一行时，$2|X|-s$ 的均值。取 $K=R=2^S$ 时所有 $j$ 同时取等。在投影问题中，$K$ 是完全落在 $S$ 内的行，$R$ 是固定外部部分后的一组内部迹。

## 1. 把离开下影的边计入偏差

使用[转移不等式和入口估计 (A2)–(A4)](../audit/density-zh.md#3-从生成元到截断转移引理-4)。所需的 [Long 第 2 版](https://hexagonmath.org/2612.08301v2) 边界论证已在该处展开。这里只用单位权重，截断参数为零。

将 $R$ 的各行关于 $S$ 取补。补族的下影由至少与一条 $R$ 行不交的 $y\subseteq S$ 组成。与 $y$ 不交的所有行有最大者 $X(y)$，因为它们并封闭。于是 $x(y)=S\setminus X(y)$ 正是 $y$ 的闭包。令 $J_X$ 为生成 $S\setminus X$ 的点数，该集合本身就是一个生成元。给每个 $y$ 权重 $v(y)=1/J_{X(y)}$，下影外为零。每个生成元类的总权重为一。

记 $\partial_i v$ 为方向 $i$ 上所有边的两端权重差绝对值之和，再除以 $2^s$。对下影内的点令 $O(y)=x(y)\setminus y$。令 $B_{ij}$ 为在 $i\in y$、$j\in O(y)$ 且 $j\notin x(y\setminus\{i\})$ 的生成元上合计 $v(y)$ 后乘 $2^{-s}$。在 (A3) 中保留原先舍弃的、离开下影的边，得到
$$
 \partial_i v\ge 2\sum_j B_{ij}+
 2^{-s}\!\!\sum_{\substack{y\ \mathrm{in\ the\ downset}\\
                    y\cup\{i\}\ \mathrm{outside}}}v(y).
$$
这些边的上端权重为零，对 $B_{ij}$ 没有贡献。下影内部各组边的估计都不变。

在第 $j$ 位为零的面上，考虑递增事件“$K\cup R$ 中没有含 $j$ 的行与 $y$ 不交”。取补把该面映到第 $j$ 位为一的面，故由 (1) 知此事件的相对测度至多为 $2/3$。在下影内，该事件恰为 $j\in O(y)$。如果有 $K$ 中的行见证事件不发生，把这行与任一和 $y$ 不交的 $R$ 行取并，就得到了 $R$ 内的见证。因此可在 (A4) 中取常数 1，得到
$$
 \sum_i B_{ij}\ge 2^{-s}\sum_{y:\,j\in O(y)}v(y).
$$
这里用到 $z\le2/3$ 时的立方体边界下界 $\phi(z)\ge z$，见[入口估计](../audit/density-zh.md)。

由于 $v$ 递减，把偏差恒等式对各方向相加得
$$
 2^{-s}c(R)=\sum_i\partial_i v-2^{1-s}\sum_y v(y)|O(y)|.
$$
所以只计离开下影的边就给出了一个下界。生成 $S\setminus X$ 的点 $y$ 沿 $i$ 离开下影，当且仅当每条与 $y$ 不交的行都含 $i$。这些行恰是 $R$ 中包含于 $X$ 的行。因此**同一生成元类中每个点离开下影的方向集都恰为 $I_R(X)$**。每类总权为一，即得 (2)。

特别地，若 $\varnothing\notin R$ 且 $s\ge2$，则 $c(R)\ge2$。有两个极小行，或有一个极小行至少含两点，就已足够。若唯一的极小行是单点，它必包含于每一行，故每个 $I_R(X)$ 都有这个点，而连同 $S$ 至少有两行。

## 2. 从单层比较推到所有更高层

每个 $R_j$ 仍并封闭且与 $K$ 取并后保持在 $R_j$ 中。它的 $j$ 元行都是极小行。记 $n_j=|\{X\in R:|X|=j\}|$、$N_j=|R_j|$、$H_j=c(R_j)$，并令
$$
 a_j=\binom sj,\qquad A_j=j a_j,\qquad B_j=\sum_{k=j}^s a_k .
$$
这里的 $B_j$ 表示行数。由 (2) 有
$$
 H_j\ge j n_j,\qquad H_j=(2j-s)n_j+H_{j+1}.
$$
又由相邻两项相消可得 $\sum_{k=j}^s(2k-s)a_k=A_j$。令 $D_j=B_j H_j-A_j N_j$。有 $D_s=0$，且 $j<s$ 时，
$$
 (s-j)D_j=
 \big[(s-j)a_j-(2j-s)B_{j+1}\big](H_j-j n_j)+jD_{j+1}.
$$
代入递推式及 $A_{j+1}=(s-j)a_j$ 即得此恒等式。方括号等于 $\sum_{k>j}2(k-j)a_k\ge0$。倒推得 $D_j\ge0$，即 (3)。

当 $s\ge5$，设 $K$ 没有单点行，至多两条二点行。对 $R=K$ 取 $j=3$。有 $N_3\ge |K|-3$ 且 $H_3\le c(K)+s+2(s-4)$。故
$$
 3\binom s3(|K|-3)\le
 \left(2^s-1-s-\binom s2\right)(c(K)+3s-8). \tag{4}
$$

## 3. 验证范围

[RankBoundary](../formal/Frankl/RankBoundary.lean) 验证离开下影的方向刻画、见证转换，以及给定边界不等式后的推论，包含缺空行时的下界 2。[UpperRanks](../formal/Frankl/UpperRanks.lean) 验证二项式求和、倒推和 (4)。现已在 [StopRanks](../formal/Frankl/StopRanks.lean) 从上影条件证明边界不等式，直接得到 (2)、(3)。清掉分母后空的层尾也适用。另见[保留坐标限制的配对](matching-zh.md)及其局部推广。

另用 [rank_check.cpp](rank_check.cpp) 枚举至多五列上含顶行的所有带标号并封闭族 $R$。取 $K_{\max}=\{Y:\forall X\in R,\ X\cup Y\in R\}$。它并封闭，含空行和一切可能的 $K$，故对它检验 (1) 即涵盖全部合格的 $R$。程序对各层以上的族直接检查 (2)、(3)。五列上有 2,033,230 个族达到停止条件。未达到的族中有 13,470 个偏差为负。该枚举只作小维数交叉检查。
