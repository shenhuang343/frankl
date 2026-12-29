# 计算平均度阈值需要多细的网格

**AI 研究稿，未经独立人工同行评审。** [English](relative.md) · [有限规划](shares-zh.md) · [Lean 定理](../formal/Frankl/UniformGrid.lean) · [核验范围](verification.md#relative-margins)

[另一个上界规划](bracket-zh.md)从另一侧控制阈值，并给出不同的收敛估计。

## 1. 统一误差界

设一个非空线性族由 $m$ 个互异的 $k$ 元集组成，其并集有 $n$ 个点。称这些集合为边。线性指任意两条不同边至多交于一点。若每个包含该族的有限并封闭族都有某个原来的点出现于至少一半的成员，就称该族 Frankl 完备，简记 FC。扩大后的族允许有新点。不完备的见证仍可能有新点出现于至少一半的成员。

记 $\tau_k$ 为所有不完备线性族的平均度 $km/n$ 的上确界，$D_s=2^s-1$，$D=D_{k-1}$，$Q=\operatorname{lcm}_{1\le s<k}D_s$。对分母为 $M$ 的网格，记 $G_k(M)$ 为[单变量计分规划](shares-zh.md)的最小值。置
$$
 H_a=\max\{(3QD^2)^a,\ D^{4a+2}\}.
$$

**定理 1**　对任意整数 $k\ge3$、$a\ge1$，以及**每个**满足 $M\ge D(2a+1)H_a$ 的整数 $M$，都有
$$
 \boxed{\displaystyle 0\le \tau_k-G_k(M)\le \frac{k}{a+1}.} \tag{1}
$$

给定正误差 $\varepsilon$，可取 $a=\max(1,\lceil k/\varepsilon\rceil-1)$。固定 $k$，取上述充分条件允许的最小分母。规划有 $M$ 个变量，至多 $O_k(M^{k-1})$ 条约束，系数为小整数。所以当 $\varepsilon$ 趋于零时，变量数、约束数和二进制编码长度都有 $\exp(O_k(1/\varepsilon))$ 的上界。[先前的估计](shares-zh.md)在指数里还多一个 $\log(1/\varepsilon)$ 因子。

这是最坏情形的保证。例如四元族若指定误差 $1/10$，公式给出一个 139 位的分母。实际所需的分母可以小得多。对三元族，[直接证明](shares-zh.md)给出了所有分母的答案，每个 $M\ge87$ 都已达到精确值。

证明的关键是给每个点保留相同比例的预算。这样最大点权和最小点权的比值就不会出现在误差界里。

## 2. 有向图覆盖和最优半径

给定 $n$ 个顶点的有向图，记 $T_i(s)$ 为从 $i$ 出发至多走 $s$ 步可达的点集，包括 $i$ 自己。固定整数 $a\ge1$。设点集 $Z$ 满足
$$
 |T_i(a)|\le a\quad\Longrightarrow\quad T_i(a)\cap Z\ne\varnothing.
$$

**引理 2**　可以标记至多 $n/(a+1)$ 个顶点，使得任意顶点都能在 $a$ 步内到达 $Z$，或在 $2a$ 步内到达标记点。在这个标记数限制下，一般有向图上的 $2a$ 不能再小。

**证明**　若从一个点出发在 $a$ 步内到不了任何标记，就称它尚未覆盖。起初没有标记。只要某个顶点能被至少 $a+1$ 个未覆盖点在 $a$ 步内到达，就标记它。每步至少新覆盖 $a+1$ 个点。终止时记未覆盖点集为 $U$，则任意顶点都至多能被 $U$ 中的 $a$ 个点在 $a$ 步内到达。

假设 $i$ 在 $2a$ 步内到不了标记，则 $T=T_i(a)\subseteq U$。若从 $i$ 出发到某个点的最短有向距离恰为 $a$，那么一条最短路上的 $a+1$ 个不同顶点都在 $U$ 中，都能在 $a$ 步内到达该点，矛盾。因此 $T=T_i(a-1)$，从 $T$ 出发的每条弧都留在 $T$ 内。于是 $j\in T$ 时有 $T_j(a)\subseteq T$。双计数满足 $j\in T$、$l\in T_j(a)$ 的有序对 $(j,l)$，得到
$$
 \sum_{j\in T}|T_j(a)|\le a|T|.
$$
所以存在 $j\in T$ 满足 $|T_j(a)|\le a$，从而 $T$ 与 $Z$ 相交。

取长度为 $2a+1$ 的单向环和 $Z=\varnothing$。每个 $T_i(a)$ 恰有 $a+1$ 个点，且预算只允许一个标记。从标记的后继出发必须走 $2a$ 步才能回到标记。这里的最优性仅针对图论引理。[最短路](../formal/Frankl/DirectedSites.lean) · [选择标记](../formal/Frankl/DirectedCover.lean) · [两种半径](../formal/Frankl/DistanceLayers.lean)

## 3. 只保留有人选用的位置

从不完备线性族 $P$ 出发。由[严格势函数判据](threshold-zh.md)及其所用的 [Long 线性族判据](https://hexagonmath.org/pdf/2612.01186v1)，存在正权 $y_i$，使
$$
 \sum_{X\ni i}B_{Xi}<y_i,\qquad
 B_{Xi}=\min_{\varnothing\ne S\subseteq X\setminus\{i\}}
             \frac{\sum_{j\in S}y_j}{D_{|S|}}.
$$
在每条边 $X$ 上选定取到最小值的 $S_{Xi}$，只保留 $C_X=\bigcup_{i\in X} S_{Xi}$ 中的位置。这至少留下两个位置，每个保留位置的选择仍完整。

当 $i\in C_X$ 且 $j\in S_{Xi}$ 时令 $A^X_{ij}=1/D_{|S_{Xi}|}$，其余为零。置 $A=\sum_X A^X$，则
$$
 Ay<y,\qquad QA\ \text{为整数矩阵},\qquad
 A_{ij}>0\ \Longrightarrow\ A_{ij}\ge1/D,\quad y_i\le D y_j .
 \tag{2}
$$
事实上，[保留位置的费用引理](shares-zh.md)给出 $y_i<DB_{Xi}$。单点选择 $\{j\}$ 给出 $B_{Xi}\le y_j$。故以 $A_{ij}>0$ 定义有向弧 $i\to j$ 时，每条弧都满足这个权重比较。[Lean 证明](../formal/Frankl/ActiveOffers.lean)

## 4. 删边和传递余量

取
$$
 Z=\{j:y_j\le(3Q)^a(y_j-(Ay)_j)\}.
$$
当 $|T_i(a)|\le a$ 时，里面容不下长度为 $a$ 的最短路，所以它对所有出弧封闭。在这个点集上限制 $I-A$，应用[行列式估计](computable-zh.md)，可知 $T_i(a)$ 与 $Z$ 相交。具体来说，令 $d=|T_i(a)|$，用以 $y$ 为对角的矩阵共轭，使新矩阵的行和等于各点未花预算的比例。行列式绝对值至少为 $Q^{-d}$。若每个行和都小于 $(3Q)^{-d}$，把一列换成行和向量的 $(3Q)^d$ 倍后，行列式绝对值至少为 $3^d$。原矩阵各行的平方范数至多为 2，换列后至多为 3。由 Hadamard 不等式，行列式绝对值至多为 $2^d$，矛盾。[相对余量](../formal/Frankl/IntegralSlack.lean) · [应用](../formal/Frankl/RelativeWaste.lean)

按引理 2 选择标记。对每个标记 $j$，若存在边 $X$ 和点 $l$ 使 $A^X_{jl}>0$，就删除一条这样的边。不同标记可以共用一次删除。记剩余矩阵之和为 $N$。对每个标记都有
$$
 y_j-(Ny)_j\ge y_j/D^2 .
$$
没有出弧时显然成立，否则删去的费用由 (2) 至少为 $y_l/D\ge y_j/D^2$。[删边](../formal/Frankl/RelativeDelete.lean)

置 $g_t=y-N^t y$。这些向量非负，且随 $t$ 逐坐标不减。由 $y\ge Ay$ 和 $AN^t y\ge N^{t+1}y$，有 $g_{t+1}\ge A g_t$。因此沿每条原有的弧 $i\to j$ 都有
$$
 \frac{g_{t+1}(i)}{y_i}\ \ge\ \frac1{D^2}\frac{g_t(j)}{y_j}.
$$
即使该弧已删，这一步仍然有效。初始比例 $g_1(j)/y_j$ 在 $Z$ 上至少为 $(3Q)^{-a}$，在标记上至少为 $D^{-2}$。代入引理 2 的两种距离，均得 $g_{2a+1}(i)\ge y_i/H_a$。

改用权重 $x=\sum_{t=0}^{2a}N^t y$，逐坐标有
$$
 0<x\le(2a+1)y,\qquad x-Nx=g_{2a+1}\ge x/((2a+1)H_a).
$$
[传递余量](../formal/Frankl/RelativeGain.lean) · [从线性族得到相对余量](../formal/Frankl/RelativeSystems.lean)

## 5. 向上取整

在每条剩余边的保留位置上赋权 $x_i$，费用比例为 $(A^X x)_i/x_i$。每点至少还剩 $1/((2a+1)H_a)$ 的预算。此时按新权 $x$ **再做一次**保留位置的操作。费用只能下降，留下的每个比例都大于 $1/D$。于是每点至多有 $D-1$ 个位置。把各比例向上取整到网格，每点增加的总量至多为 $(D-1)/M<1/((2a+1)H_a)$。

因此所得 $m'$ 行、$n$ 点的表满足网格条件。由[有限计分定理和独立赋权构造](shares-zh.md)，
$$
 \frac{km}{n}\le \frac{km'}{n}+\frac{k}{a+1}
             \le G_k(M)+\frac{k}{a+1},\qquad G_k(M)\le\tau_k .
$$
取上确界即得 (1)。[读取费用](../formal/Frankl/MarginTable.lean) · [取整](../formal/Frankl/MarginGrid.lean) · [有限规划及误差界](../formal/Frankl/UniformGrid.lean)

[独立程序](check_radius.py)枚举了四个顶点以内的所有无自环有向图、相关半径、贪心算法所有可能的终止标记集，以及满足假设的目标集 $Z$。它还检查了长度至 101 的奇数环并给出[分母示例](check_radius.txt)。覆盖引理和 (1) 的一般情形均有 Lean 证明。
