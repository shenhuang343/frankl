# 没有标记列严格过半时的内部结构

**AI 研究稿，未经独立人工同行评审。** [English proof](equality.md) · [密度定理](prices-zh.md) · [Lean 分类](../formal/Frankl/DenseEquality.lean) · [计数推论](../formal/Frankl/MarkedGap.lean) · [核验说明](verification.md#piecewise-prices)

设 $H$ 是由有限集合组成的有限并封闭族，标记 $n=|V|\ge2$ 列。内部族 $G=H\cap2^V$ 只保留完全落在 $V$ 中的行。外部列数任意。

**定理。** 若 $|G|\ge(5/18)2^n$，且 $V$ 中每列在整个 $H$ 中都至多出现一半，则 $\varnothing\in H$。令
$$
 F=\{i\in V:\{i\}\in H\},\qquad N=V\setminus F .
$$
恰有以下三种可能，且均可实现。

| $N$ | 内部族 $G$ | 内部密度 |
|---|---|---|
| 空集 | $2^V$ | $1$ |
| 一列 | $2^F$ | $1/2$ |
| 两列 | $2^F\cup\{Y\cup N:Y\subseteq F\}$ | $1/2$ |

在三种情形中，$F$ 上的列在**整个扩张中**都能独立改变。对任意 $X\in H$ 和 $Y\subseteq F$，都有 $(X\setminus F)\cup Y\in H$。

特别地，**内部密度在 $[5/18,1/2)$ 时，必有标记列严格过半**。对给定族 $P$ 也有推论。若 $P\cap2^V$ 的内部密度达到 $5/18$，覆盖所有标记列，而且任意两列都能由某一行区分，即这行恰含两列之一，那么每个没有标记列严格过半的扩张都是与 $2^V$ 的直积。表中后两种情形分别被覆盖性和可区分性排除。

直接令 $H=G$ 即可实现表中每一种情形。加入外部列后，要注意结论的范围。取 $V=\{i,j\}$，再取外部列 $k$。令 $H$ 含 $\varnothing,\{i,j\}$ 和所有四个含 $k$ 的集合。这个族并封闭，两列 $i,j$ 都在六行中出现三次。在内部行中它们总是同时出现，含 $k$ 的行却能将它们区分开。

## 1. 单面的严格不等式传到整个检验族

沿用[单面证明第 3 节](proof-zh.md)。设非负权重 $q$ 对 $P\subseteq2^V$ 通过截集判据。检验族 $K\subseteq 2^V$ 自身并封闭，且与 $P$ 中行取并后仍在 $K$。定义
$$
 L_q(K)=\sum_{i\in V}q_i(2|\{X\in K:i\in X\}|-|K|).
$$
已知 $L_q(K)\ge0$。设 $\varnothing\in K$ 且 $L_q(K)=0$。用 $B_i$ 表示 $V\setminus\{i\}$ 中与 $P\cup K$ 里每条含 $i$ 的行都相交的全部子集。用 $c_q$ 表示进入一个点集的边的权重和。则
$$
 c_q(B_i)=q_i |B_i| \qquad (i\in V). \tag{1}
$$

在单面证明中，递减函数 $v$ 取各生成元类大小的倒数。由于 $K$ 含空集，取补集后的族含最大元 $V$。所有点都有所属的类，故 $v$ 在整个立方体上有正的最小值 $\epsilon$。在 $B_i$ 的权重比较中，对 $v-\epsilon$ 做同样的水平集分解。将常数部分加回得
$$
 \sum_{j\ne i} q_j\sum_{y\to y+j\ \mathrm{entering}\ B_i}v(y+j)
 -q_i\sum_{y\in B_i}v(y)
 \ \ge\ \epsilon\big(c_q(B_i)-q_i|B_i|\big).
$$
其中 $y+j$ 表示 $y\cup\{j\}$。只要有一个右端严格为正，对所有列求和就得到严格不等式。再用单面证明的逐方向估计和生成元类的平衡恒等式，将有 $L_q(K)>0$，矛盾。这就证明了 (1)。[Lean](../formal/Frankl/TightEntry.lean)

## 2. 稠密的标记立方体一定含小行

先对 $G$ 使用[密度定理](prices-zh.md)。若 $H$ 缺空集，则已有严格过半的标记列，所以 $\varnothing\in H$。取按包含关系极小且至少有两列的 $W\subseteq V$，使 $P=H\cap2^W$ 仍满足密度条件。若 $|W|=2,3$，直接计数就有单元素行或二元素行。

更高维时，分别删去一列和两列，得到[分段权重证明](prices-zh.md)中条件 (1)。采用其在 $W$ 上给出的权重。按 $W$ 以外的部分将 $H$ 的行分组。每组在 $W$ 上的迹都是检验族，其得分相加等于总得分。每组得分都非负，而各标记列至多出现一半，故总得分非正。因此外部为空的一组即 $P$，得分为零。

在 $W$ 上令 $K=P$，应用第 1 节。每个 $B_i$ 都递增。由[截集取等条件](prices-zh.md)，它只能为空，或者恰为含某个固定 $j\ne i$ 的全部子集。

* 若 $B_i$ 为空，$W\setminus\{i\}$ 与某条含 $i$ 的行不相交。这行只能是 $\{i\}$。
* 若为后一种情况，由 $\{j\}\in B_i$，每条含 $i$ 的行都含 $j$。又因 $W\setminus\{i,j\}\notin B_i$，有一条这样的行落在 $\{i,j\}$ 中，故恰好是该二元素行。

所以若标记列中没有单元素行，就一定有内部二元素行。[截集取等](../formal/Frankl/TightColumns.lean) · [外部为空的一组](../formal/Frankl/InternalBalance.lean) · [极小底集](../formal/Frankl/BalancedCore.lean)

## 3. 删去单元素行和二元素行

若 $i\in V$ 且 $\{i\}\in H$，则添加 $i$ 把所有不含 $i$ 的行单射到含 $i$ 的行。由列频率假设，这个单射必满。因此任意一行添加或删除 $i$ 后仍在 $H$ 中。这证明了 $F$ 上的自由组合性质。

若 $B=\{i,j\}\in H$ 且 $i,j\in V$，用 $a,b,c,d$ 分别记这两列上取值为 $00,10,01,11$ 的行数。与 $B$ 取并给出 $a\le d$。将两个列频率上界相加得 $d\le a$。所以这个单射也是满射。对任意 $X\in H$，将满射性用于 $X\cup B$，就得到 $X\setminus B\in H$。

只要集合 $B\subseteq V$ 可以这样从每一行中删去，就可用映射 $X\mapsto(X\setminus B,X\cap B)$ 得到
$$
 |H\cap2^V|\le |H\cap2^{V\setminus B}|\,2^{|B|}.
$$
因此从标记列集删除 $B$ 后，内部密度不会降低。对余下列的频率假设仍然是在同一个 $H$ 上计算。[单元素行](../formal/Frankl/BalancedPairs.lean) · [二元素行和密度](../formal/Frankl/PairRetraction.lean)

## 4. 至多余下一对

从标记列集删去 $F$。剩余的 $N$ 上内部密度至少为 $5/18$，且没有单元素行。对这样的标记列集归纳证明，要么 $|N|\le1$，要么 $|N|=2$ 且 $N\in H$。

若 $|N|\ge2$，第 2 节给出内部二元素行 $B$。由第 3 节，可以对 $W=N\setminus B$ 使用归纳假设。每条 $X\in H\cap2^N$ 都满足 $X\cap B\in H$。这是因为若 $|W|\le1$，则 $X\setminus B$ 是落在 $W$ 中的行，由于没有单元素行，它只能为空。另一种情形下 $W$ 本身是二元素行，可从 $X$ 中删去。

于是 $X\cap B$ 只能为空或等于 $B$。若 $W$ 非空，由归纳结论和没有单元素行可知，$W$ 上的内部密度至多为 $1/2$。因而
$$
 |H\cap 2^N|\le 2|H\cap 2^W|\le 2^{|W|}=2^{|N|}/4,
$$
与密度下界矛盾。故 $N=B$。对空行以及存在时的二元素行，自由添加 $F$ 中的任意列，便得到开头的分类表。[归纳证明](../formal/Frankl/TwinRemainder.lean) · [内部族的精确描述](../formal/Frankl/DenseEquality.lean) · [计数与直积](../formal/Frankl/MarkedGap.lean)
