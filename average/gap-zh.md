# Frankl 反例的平均行大小至少超过 Reimer 下界五分之一

**AI 研究稿，未经独立人工同行评审。** [English](gap.md) · [Lean 证明](../formal/Frankl/NearAverage.lean) · [复核范围与命令](verification.md#one-fifth-gap)

[后续证明](cone-zh.md)把间隔提高到一个单位以上。本文同时给出仅要求内部行数稀疏的版本。

设 $P$ 是有限个互异有限集组成的并封闭族，其中至少有一个非空成员。记 $m=|P|$，$w(P)=\sum_{X\in P}|X|$，全文对数以二为底。

**定理 1。** 若
$$
 \frac{w(P)}m < \frac12\log m+\frac15 ,
$$
则存在一个元素，出现在至少一半的成员中。

假设用的是严格小于。这个结论对行数和列数都没有上限，也允许空集不在族中。平均行大小更大时，一般的 Frankl 猜想仍未解决。

Reimer 定理给所有并封闭族的平均行大小下界 $\tfrac12\log m$。本稿研究逼近该下界时会发生什么。先把上移映射产生的下集与某个立方体比较。二者越接近，原族就越需要满足以下两个条件中的至少一个。要么有很多原始行完全落在这组列内，要么有很多上移区间较短。以下命题把内部行的限制与平均大小联系起来。

**定理 2。** 设并封闭族 $P$ 有 $m\ge5$ 行。若
$$
 3|P\cap2^S|\le 2^{|S|} \qquad\text{对所有 } |S|\ge2 \text{ 的列集 }S\text{ 成立}, \tag{1}
$$
则 $w(P)/m\ge\tfrac12\log m+\tfrac15$。这里 $P\cap2^S$ 只计完全包含在 $S$ 内的原始行。跨到 $S$ 外面的行不计入，即使它们在 $S$ 上有不同投影。

## 1. 严格反例内部的行数

假设每个元素的度数都严格小于 $m/2$。若 $m\le4$，则每个度数至多为一。任一非空行与其他任一行的并只可能是自己，故非空行只有一行。于是 $m\le2$，这一行的任一点都达到一半，矛盾。因此 $m\ge5$。

任取非空列集 $S$，令 $K=P\cap2^S$，再令
$$
 U_i=\{Y\subseteq S:\exists X\in K,\ i\in X\subseteq Y\}.
$$
至少有一个 $i\in S$ 满足 $6|U_i|<2^{|S|}$。否则，按 $S$ 外的部分把 $P$ 分组，每组在 $S$ 内的迹组成族 $R$，由[局部秩不等式](../rows/boolean-zh.md)有
$$
 \sum_{A\in R}(2|A|-|S|)\ge0.
$$
这是因为 $R$ 并封闭，且与 $K$ 的行取并仍在 $R$ 中。可先给 $K$ 补入空集，这不改变 $U_i$ 或上述稳定性。对各组求和得到 $\sum_{i\in S}(2\deg_P(i)-m)\ge0$，矛盾。[Lean 版局部不等式](../formal/Frankl/StopRanks.lean)本身就不要求 $\varnothing\in K$。

从 $S$ 中删去这个 $i$，至多损失 $|U_i|$ 行。若 $|S|=1,2$，损失只能为零。从空列集内至多一行出发便得两列时的 (1)。当 $s=|S|\ge3$ 时，用归纳假设和 $2^{s-1}/3+2^s/6=2^s/3$ 即得 (1)。这就把定理 1 化为定理 2。参见 [InsideDensity](../formal/Frankl/InsideDensity.lean)。

## 2. 两侧误差取不同权重

设 $H\subseteq2^V$ 是任一非空下集，即一个成员的任一子集仍是成员。本节记 $m=|H|$。设
$$
 E(H)=m\log m-2w(H),\qquad
 D(H,S)=2|H\setminus2^S|+|2^S\setminus H|.
$$
约定 $0\log0=0$。我们证明存在 $S\subseteq V$ 满足
$$
 E(H)\ \ge\ \tfrac7{15}D(H,S). \tag{2}
$$

按某一列分为下层 $A$ 和上层 $B$，在上层删去这列。则 $B\subseteq A$。记 $a=|A|, b=|B|$。若 $b=0$，可直接删去这一列。以下设 $b>0$。用 $D_*$ 表示对所有列集选取的最小代价。把下层的最优立方体原样保留，代价为 $D_*(A)+2b$。也可以把下层或上层的最优立方体复制到两层。由 $A$ 改为 $B$ 每少一行至多增加一个单位，由 $B$ 改为 $A$ 每多一行至多增加两个单位。两种复制方法的代价分别至多为 $2D_*(A)+(a-b)$ 和 $2D_*(B)+2(a-b)$。对这两项取平均，再与第一种方法比较，所以
$$
 D_*(H)\le D_*(A)+D_*(B)+\min\{2b,\,3(a-b)/2\}. \tag{3}
$$

令 $p=b/m$，$h_2$ 为二元熵。直接计算得 $E(H)-E(A)-E(B)=m(h_2(p)-2p)$。在 $p=3/10$ 处，由
$$
 2^{44}3^{15}7^{35}<10^{50}
$$
知 $h_2(p)\ge22/25$。在 $[0,3/10]$ 和 $[3/10,1/2]$ 内分别用凹性，利用两个外端点处的值 0 和 1，得到
$$
 h_2(p)-2p\ \ge\ \tfrac7{30}\min\{4p,\,3(1-2p)\}.
$$
因此 $E$ 的增量至少是 (3) 中最后一项的 $7/15$。空底集上的非空下集 $\{\varnothing\}$ 代价为零，归纳即得 (2)。参见 [AsymmetricGap](../formal/Frankl/AsymmetricGap.lean) 与 [CubeApprox](../formal/Frankl/CubeApprox.lean)。

## 3. 短区间有多少

回到 $P\subseteq2^V$。固定它的一个[上移映射](relative-zh.md)。区间 $[X,f(X)]$ 两两不交，且 $H=\{V\setminus f(X):X\in P\}$ 为有 $m$ 个成员的下集。取满足 (2) 的 $S$，记
$$
 r=|S|,\quad t=|V|-r,\quad N=2^r,\quad B=|H\setminus2^S|,\quad L=|2^S\setminus H|.
$$
有 $N+B=m+L$。令 $\ell_X=|f(X)\setminus X|$，记 $u$ 为 $\ell_X<t$ 的行数。以下证明
$$
 m\le B+|P\cap2^S|+L+u. \tag{4}
$$

恰有 $B$ 行的 $Y_X=V\setminus f(X)$ 不在 $2^S$ 内。对其余行，有 $V\setminus S\subseteq f(X)$ 且 $Y_X\subseteq S\setminus X$。若 $Y_X\ne S\setminus X$，则把该行映到 $S\setminus X$。这是 $H$ 在立方体里缺少的一行。事实上，$X\cup(V\setminus S)$ 在 $[X,f(X)]$ 中且不是其顶点 $f(X)$，所以不可能是任何区间的上端点。它的补集正是 $S\setminus X$。区间不交还说明这个映射是单射，因而至多有 $L$ 行。余下的等号情形满足 $f(X)=X\cup(V\setminus S)$，故或是 $X\subseteq S$，或是 $\ell_X<t$。这证明了 (4)。

当 $r\ge2$ 时，代入 (1) 得 $u/2\ge N/3-L$。这是区间论证中唯一使用 (1) 的地方。参见 [IntervalLoss](../formal/Frankl/IntervalLoss.lean)。

## 4. 两个整数下界

记
$$
 G=\sum_{X\in P}(t-\ell_X)=w(P)+w(H)-rm .
$$
区间两两不交给出 $\sum_X 2^{\ell_X-t}\le N$。由 Jensen 不等式，$G+m\log(N/m)\ge0$。还要用两个更具体的估计。对任意整数 $j$，
$$
 2^j\ge 1+j/2,\qquad
 2^j\ge1+j+\tfrac12\mathbf1_{\{j<0\}}.
$$
当 $j=-1$ 时两式都取等，$j\le-2$ 时右侧都非正，$j\ge0$ 时用 $2^j\ge1+j$ 即可。以 $j=\ell_X-t$ 代入并求和，得到
$$
 G\ge2(m-N),\qquad G\ge m-N+u/2. \tag{5}
$$
[整数证明](../formal/Frankl/IntervalBudget.lean)先乘以二的幂消去分母再求和。

## 5. 四段弦线

令 $s=N/m$，$b=B/m$，$c=L/m$，故 $b=1-s+c$。由 (2)，
$$
 \frac{w(P)}m-\frac12\log m
 =\frac{E(H)}{2m}+\frac Gm+\log s
 \ \ge\ \frac7{30}(2b+c)+\frac Gm+\log s . \tag{6}
$$
若 $s\le1/2$，则 $b\ge1/2$。若 $s\ge2$，则 $c\ge1$。两种情况下用 Jensen 不等式即得至少 $7/30$。

当 $1/2\le s\le2$ 时，有 $N\ge m/2>2$，所以 $r\ge2$。由 (4) 和 (5)，
$$
 \frac Gm\ \ge\ \max\{2(1-s),\,1-s,\,1-2s/3-c\}. \tag{7}
$$
在 (6) 代入 (7)，固定 $s$，对 $c\ge\max(0,s-1)$ 求最小值。当最大值由第三项给出时，关于 $c$ 的斜率是 $-3/10$，之后是 $7/10$。所以下表四个相邻区间中，取到最小值的 $c$ 依次为 $0,\,4s/3-1,\,s/3,\,s-1$。

用表中各点处的对数下界做线性插值。由凹性与 $2^{19}<3^{12}$，所得的弦线在 $\log s$ 下方。代入使式子最小的 $c$ 后，其余项在各区间都是仿射函数，只需检查端点。

| $s$ | $b$ | $c$ | (7) 右端 | 对数下界 | (6) 给出的下界 |
|---:|---:|---:|---:|---:|---:|
| $1/2$ | $1/2$ | $0$ | $1$ | $-1$ | $7/30$ |
| $3/4$ | $1/4$ | $0$ | $1/2$ | $-5/12$ | $1/5$ |
| $1$ | $1/3$ | $1/3$ | $0$ | $0$ | $7/30$ |
| $3/2$ | $0$ | $1/2$ | $-1/2$ | $7/12$ | $1/5$ |
| $2$ | $0$ | $1$ | $-1$ | $1$ | $7/30$ |

这就证明了定理 2，从而也证明了定理 1。参见 [GapLines](../formal/Frankl/GapLines.lean) 与 [NearAverage](../formal/Frankl/NearAverage.lean)。

## 6. 文献与核验范围

* D. Reimer，*An Average Set Size Theorem*，Combinatorics, Probability and Computing **12** (2003)，89–93。所用的上移构造来自这项工作。仓库中有[构造与证明](relative-zh.md)。
* D. Ellis，[离散立方体上接近等周最优的集合](https://arxiv.org/abs/1310.8179)，尤其是定理 7 至 9，研究了边界接近最小时集合与子立方体的对称差。对下集而言，边界超过对数下界的量恰好是 $E(H)$。这里直接证明了对这一超额没有大小限制的非对称估计 (2)。
* K. Lu 与 A. Raz，[关于并封闭集猜想与 Reimer 定理的注记](https://arxiv.org/abs/2405.10639)，见定义 2 及其后有关只满足 Reimer 条件却没有高频点的例子。本文第 1 节单独使用了并封闭性。
* 第 1 节所用的[局部不等式](../rows/boolean-zh.md)在 [Long 第 2 版](https://hexagonmath.org/pdf/2612.08301v2) 的生成元与进入代价论证中保留了离开事件的项。该步已有仓库内的 [Lean 证明](../formal/Frankl/StopRanks.lean)。

两个定理都有从有限集合族假设出发的 Lean 证明。不依赖此前的反例行数界、熵数值估计或计算证书。[额外枚举](verification.md#one-fifth-gap)用于复核公式和小规模情形。
