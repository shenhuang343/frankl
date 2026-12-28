# 并封闭族中缺位与新增位置的配对

**AI 研究稿，未经独立人工同行评审。** [English](matching.md) · [各层比较](boolean-zh.md) · [Lean 定理](../formal/Frankl/LabelExtension.lean) · [复算](verification.md#labelled-matchings)

设 $V$ 有 $s$ 个元素，$H\subseteq 2^V$ 对并封闭。另给 $P\subseteq2^V$，只要求 $Y\in H,W\in P$ 时 $Y\cup W\in H$。可以取 $P=\varnothing$。若 $H$ 是在 $V$ 外固定取值后得到的一组行，$P$ 可以包括原族中完全落在 $V$ 内的行。

对 $Y\in H$ 和 $j\in V\setminus Y$，称 $(Y,j)$ 为缺位。目标是把缺位一对一地送到行中已经存在的位置。下面的定理还约束每对位置之间的关系。

## 1. 配对定理

对每个要使用的坐标 $j$，选定一个基集 $L_j\subseteq V\setminus\{j\}$，其余自由坐标为 $R_j=V\setminus(L_j\cup\{j\})$。在 $R_j$ 上均匀随机取子集 $A$。检验下式

$$
 \Pr[\exists W\in P\cup H,\quad j\in W\subseteq L_j\cup\{j\}\cup A]\ \ge\ 1/3. \tag{1}
$$

可以给不同坐标选不同的基集。同一个坐标的所有非一步请求共用一个基集。

**定理 1。** 同时选取以下缺位，或它们的任意子集。

* 若 $Y\cup\{j\}\in H$，选取 $(Y,j)$，无需检查 (1)。
* 若 $j$ 通过 (1) 且 $L_j\subseteq Y$，选取 $(Y,j)$。

存在一个单射 $(Y,j)\mapsto(X,i)$，满足

$$
 X\in H,\quad Y\subseteq X,\quad i,j\in X\setminus Y,\quad
 \forall W\in H,\quad j\in W\subseteq X\ \Longrightarrow\ i\in W. \tag{2}
$$

所有一步扩张可以同时固定，即 $Y\cup\{j\}\in H$ 时像恰为 $(Y\cup\{j\},j)$。任一其余配对都有 $|X\setminus Y|\ge2$。若把所有一步扩张都选入，剩余目标还满足 $X\setminus\{i\}\notin H$。

因此，若 (1) 对所有 $j$ 都以空基集成立，则可配完全部缺位。左边此时正是含 $j$ 的半个立方体上被上影覆盖的比例。只用 $P$ 的上影给出的[停止条件](boolean-zh.md)已足够。即使只要求 (1) 对一个坐标成立、只配该坐标的缺位，(2) 仍约束可以用哪些行、哪些位置。

**为什么需要允许换坐标。** 取 $V=\{1,2\}$，$H=\{\varnothing,\{1\},V\}$。坐标 2 通过空基集测试，却有两个缺位、仅一个实位。固定两个一步扩张后，$(\varnothing,2)$ 必须配给 $(V,1)$。在 $V$ 内含 2 的每行都含 1，符合 (2)。

## 2. 每个未覆盖缺位的代价

记 $T$ 为定理 1 选取的缺位集。设 $U\subseteq H$ 在 $H$ 内向上封闭，即 $Y\in U,Y\subseteq X\in H$ 推出 $X\in U$。定义

$$
 e(U)=|\{(Y,j)\notin T:Y\in U,\ j\in V\setminus Y\}|,\qquad
 I_U(X)=\bigcap_{Y\in U,\ Y\subseteq X}Y,\qquad
 c(U)=\sum_{X\in U}(2|X|-s).
$$

**定理 2。** 有

$$
 c(U)+e(U)\ \ge\ \sum_{X\in U}|I_U(X)| . \tag{3}
$$

令 $H_k=\{X\in H:|X|\ge k\}$。对 $0\le k\le s$，

$$
 \left(\sum_{\ell=k}^s\binom{s}{\ell}\right)
          \big(c(H_k)+e(H_k)\big)
 \ \ge\ k\binom{s}{k}|H_k| . \tag{4}
$$

特别地，若 $s>0,H$ 非空，且 $e(H)=0$，则 $H$ 至少有一个元素出现在一半或更多的行中。一般的严格反例仍可能有未覆盖缺位。

**证明。** 每个源行在 $U$ 中的请求都只能用 $X\in U$ 的目标，且 $i\notin I_U(X)$。将 $\sum_{Y\in U}(s-|Y|)-e(U)$ 与 $\sum_{X\in U}(|X|-|I_U(X)|)$ 比较即得 (3)。令 $n_\ell$ 为第 $\ell$ 层行数。固定 $k$，所有 $\ell\ge k$ 均有

$$
 c(H_\ell)+e(H_k)\ge c(H_\ell)+e(H_\ell)\ge\ell n_\ell .
$$

在[从单层到全层的递推](boolean-zh.md#2-从单层比较推到所有更高层)中给所有 $c(H_\ell)$ 加上**同一个** $e(H_k)$。相邻差保持不变，顶层剩余量非负。逐层推出 (4)。

若所有缺位都覆盖，另有一个带权形式。任取实函数 $w$，置

$$
 M(X,i)=\max\big(\{0\}\cup\{w(Y):Y\in H,\ Y\subseteq X\setminus\{i\}\}\big).
$$

每个缺位的分数 $w(Y)$ 不超过其目标的 $M(X,i)$。因此

$$
 \sum_{X\in H} w(X)(2|X|-s)\ \ge\
 \sum_{X\in H}\sum_{i\in X}\big(w(X)-M(X,i)\big). \tag{5}
$$

对非负递增的 $w$，右边每项非负。把 (4) 用于 $w$ 的各个上水平集再按层宽相加，也得到将 $H_k$ 中每行按 $w$ 加权的平均大小比较。上水平集在 $H$ 内向上封闭，故原配对限制在其上仍然有效。

## 3. 证明 Hall 条件

先只考虑按 (1) 选入的请求。任取它们的子集 $S$，包括一步请求也可以。要证明它们按 (2) 能使用的不同目标至少有 $|S|$ 个。以下计数都不除以立方体大小。

### 3.1 在补族上标记坐标

令 $\mathcal A=\{V\setminus Y:Y\in H\}$，它对交封闭。对 $Z\in\mathcal A$ 置

$$
 D(Z)=\{j\in Z:\exists(Y,j)\in S,\quad Y\subseteq V\setminus Z\}.
$$

于是 $|S|\le\sum_Z|D(Z)|$，且若 $X\subseteq Z$ 是补族的另一行，则 $X\cap D(Z)\subseteq D(X)$。另有 $j\in D(Z)$ 推出 $Z\setminus\{j\}\subseteq R_j$，这是共用基集的用处。

对于包含在某行中的 $y\subseteq V$，记 $x(y)$ 为 $\mathcal A$ 中包含 $y$ 的最小行。令 $J_X$ 为满足 $x(y)=X$ 的生成元个数，$v(y)=1/J_{x(y)}$，没有上界行时置 $v(y)=0$。每类权重之和为一。由[生成元计数](../audit/density-zh.md#3-从生成元到截断转移引理-4)，$v$ 随包含关系递减。定义

$$
 v_j(y)=v(y)\,\mathbf1\{\exists Z\in\mathcal A:\ y\subseteq Z,\ j\in D(Z)\}.
$$

这仍然递减。当 $x(y)=X$ 且 $j\in X$ 时，它恰为 $v(y)\mathbf1\{j\in D(X)\}$。

在缺 $j$ 的面上取递增事件 $B_j$，要求 $P\cup H$ 中不存在含 $j$ 且与 $y$ 不交的行。在支持集上，$y\in B_j$ 等价于 $j\in x(y)\setminus y$。事实上 $V\setminus x(y)$ 是避开 $y$ 的最大原行，若 $P$ 中有见证，可将它并入这行。令

$$
 G_j=\sum_{j\in y}v_j(y),\qquad F_j=\sum_{y\in B_j}v_j(y).
$$

由每类总权重为一，$\sum_Z|D(Z)|=\sum_j(G_j+F_j)$。

### 3.2 直接进入与额外进入

考察含 $j$ 的生成元 $z$，删去 $j$ 得到 $y$。若 $j\in x(y)$，则 $x(y)=x(z)$，这部分与 $F_j$ 一一对应。于是

$$
 G_j+F_j=2F_j+\sum_{\substack{y:\ j\notin y\\ y\notin B_j}}v_j(y\cup\{j\}). \tag{6}
$$

若某坐标从未标记，各项都为零。否则 $F_j$ 的非零项全在 $2^{R_j}$ 上。取 $R_j$ 内的补集，(1) 给出 $|B_j\cap2^{R_j}|\le(2/3)2^{|R_j|}$。在此面上应用[带权入边界](../formal/Frankl/StopProfile.lean)，随后把右边扩展到整个立方体，得到

$$
 F_j\le\sum_{i\in V}\sum_{y:\,y\notin B_j,\ y\cup\{i\}\in B_j}
               v_j(y\cup\{i\}). \tag{7}
$$

这里使用的边界事实是对任意递增事件 $B$，若相对大小不超过 $2/3$，则对非负递减权重，$B$ 的总权重不超过所有进入 $B$ 的边在上端点的权重之和。证明见[入边估计](../audit/density-zh.md#2-进入递增事件的代价引理-3)。

### 3.3 按上端点的闭包合计

固定修改的坐标 $i$ 和上端点闭包 $Z$。写 $X\to_i Z$ 表示 $X\in\mathcal A,\ i\notin X,\ x(X\cup\{i\})=Z$。记

$$
 E=Z\setminus(X\cup\{i\}),\qquad u_X=J_X/J_Z .
$$

对 $X$ 类每个生成元 $y$，加入 $i$ 都到达同一类 $Z$。如果闭包不变，或上端点在支持集外，(6) 的直接项和 (7) 的加权入边都没有贡献。每条箭头在 (6) 及两倍 (7) 中的总贡献恰为

$$
 \left(\mathbf1_{\{i\in D(Z)\}}+2|D(Z)\cap E|\right)u_X . \tag{8}
$$

这是因为直接项只看 $i$，其余标签 $j$ 在这一步进入 $B_j$ 当且仅当 $j\in E$，再以 $j\in D(Z)$ 筛选。称 $D(Z)\setminus X\ne\varnothing$ 的箭头可用。证明固定 $i,Z$ 时 (8) 的和不超过可用箭头数。

* 若 $i\in D(Z)$，所有箭头都可用。[成组不等式](../formal/Frankl/Transfer.lean) `arrows_pay` 在参数零给出 $\sum_X2|E|u_X\le\sum_X(1-u_X)$。加上 $\sum_Xu_X$ 即可。这里必须整组合计。
* 若 $i\notin D(Z)$，不可用箭头的贡献为零。每条可用箭头单独满足 $2|D(Z)\cap E|u_X\le 2^{|E|}u_X\le1$。最后一步把 $X$ 的任何生成元加上 $i$ 和 $E$ 的任意子集，得到互异的 $Z$ 类生成元。

每条可用箭头给出位置 $(V\setminus X,i)$。它们两两不同，因 $X,i$ 已决定 $Z$。取 $j\in D(Z)\setminus X$ 及其见证 $(Y,j)\in S$。有 $Y\subseteq V\setminus Z$，且 $i,j\in Z\setminus X$。若某行 $W\subseteq V\setminus X$ 避开 $i$，其补集包含 $X\cup\{i\}$，故也包含 $Z$。所以 $W$ 避开 $j$。这就验证了 (2) 的最后一项。所有可用箭头都在 $S$ 的邻域中，Hall 条件得证。

### 3.4 固定一步扩张

设 $a=(Y,j)$ 有一步目标 $b=(Y\cup\{j\},j)$。能使用 $b$ 的请求 $p=(U,k)$ 必满足 $U\subseteq Y$ 且 $k=j$。否则 $k\in Y$，取子行 $Y$ 即违反 (2)。所以 $p$ 能使用 $a$ 的任何目标。特别地，若 $p$ 通过了基集测试，则 $a$ 也通过了同一测试。

对任一请求子集，先计算通过基集测试那部分的邻域。其余的一步请求各有互异的一步目标，且都在上述邻域外。故加入这些请求仍满足 Hall 条件。用有限 Hall 婚配定理取一个单射。若 $a$ 尚未配到 $b$，把 $a$ 改配到 $b$，原来占用 $b$ 的请求如有则改用 $a$ 的旧目标。已固定的不同一步目标不会受影响。逐一处理即得定理 1。

若选入全部一步请求，任何目标 $(X,i)$ 只要 $X\setminus\{i\}\in H$，就已被一步请求占用。这也证明了关于剩余配对的断言。

## 4. 适用范围的两个例子

**七行的正例。** 用数字串表示集合，取 $V=12345$，

$$
 H=\{1,234,1234,15,1235,145,12345\},\qquad P=\varnothing.
$$

逐对取并仍在 $H$ 中。坐标 2 和 3 的空基集覆盖数都是 $5/16$，这时见证是含 $234$ 或 $1235$ 的集合。即便允许最大的稳定族 $P_{\max}=\{A:\forall X\in H,\ X\cup A\in H\}$，也只会在 $H$ 之外增加空集，故全局停止测试不能通过。

两个坐标的非一步请求都来自 $1,15,145$。取 $L_2=L_3=\{1\}$，覆盖率都变为 $3/8$。坐标 1、4、5 的空基集覆盖率分别为 $16/16,7/16,8/16$。定理 1 因此给出全部缺位的配对。

**基集不能任意逐行更换。** 取六点集 $B$ 和一个新点 $j$。令 $V=B\cup\{j\}$，$H$ 含有 $B$ 的所有子集，并另含 $\{j\}\cup A$，其中 $A\subseteq B,\ |A|\ge5$。这是一个并封闭族。若给每个请求 $(Y,j)$ 取 $L_j=Y$，当 $Y\subseteq B$ 且 $|Y|\ge3$ 时，剩余至多三位，只须其中至多一位不选，成功率至少为 $1/2$。共有 $20+15+6+1=42$ 个请求。它们必须使用含 $j$ 的目标行。六个大小为 6 的行贡献至多 36 个位置。顶行中只有位置 $j$ 可用，因为删去任一原坐标仍有含 $j$ 的行，违反换坐标所需的局部蕴含。至多 37 个目标，无法完成。

## 5. 核验范围

从事件的边界下界、生成元计数直到各层比较，现有一条不再假设边界结论的 [Lean 证明](../formal/Frankl/StopRanks.lean)。[不限制原坐标的配对](../formal/Frankl/RankMatching.lean)等价于对所有相对向上封闭子族的无误差 (3)。[带权形式](../formal/Frankl/WeightedMatch.lean)给出 (5)，[加权层比较](../formal/Frankl/WeightedRanks.lean)处理全局停止条件。

带局部蕴含的证明依次见 [MarkedWeight](../formal/Frankl/MarkedWeight.lean)、[MarkedEntry](../formal/Frankl/MarkedEntry.lean)、[MarkedArrow](../formal/Frankl/MarkedArrow.lean)、[LabelledMatch](../formal/Frankl/LabelledMatch.lean) 和 [LocalLabels](../formal/Frankl/LocalLabels.lean)。[LabelExtension](../formal/Frankl/LabelExtension.lean)（Lean 名称 `Frankl.Labelled.assign`）给出定理 1。[RankDefect](../formal/Frankl/RankDefect.lean) 给出 (3)、(4)。例子、枚举和 701 行论证中的其他步骤另行核查。

[构造程序](matching.cpp)在五列上枚举 2,747,402 个含顶行的标号并封闭族。2,033,230 个通过全局停止测试。其余族上又检查了 1,586,217 种极大的局部请求组合，其中有 6,180 个族可以配完全部缺位。见[构造记录](matching.txt)。另一程序用[逐面分解](matching_check.py)独立复算[覆盖数和两个例子](matching-check.txt)。
