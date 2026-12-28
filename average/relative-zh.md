# 对另一集合族取并保持稳定时的平均大小下界

**AI 研究稿，未经独立人工同行评审。** [English](README.md) · [复算](verification.md) · [Lean 定理](../formal/Frankl/RelativeSize.lean)

**后续结果。** [五分之一间隔](gap-zh.md)给出 Frankl 猜想成立的一个充分条件，附[完整 Lean 证明](../formal/Frankl/NearAverage.lean)。

在有限底集 $V$ 上取两个非空集合族 $P,Q$。假设 $P$ 并封闭，并且
$$
 X\in P,\quad Y\in Q\quad\Longrightarrow\quad X\cup Y\in P.
$$
称 $P$ 对与 $Q$ 中的行取并保持稳定。对 $Q$ 本身没有封闭性或包含关系的要求。记 $e=|P|$，$q=|Q|$，$w(P)=\sum_{X\in P}|X|$。全文对数以二为底。记 $F(e)$ 为 $0,\ldots,e-1$ 的二进制表示中数字一的总数。

**定理。**
$$
 \frac{w(P)}e\ \ge\ \log q-\frac{F(e)}e
 \ \ge\ \log q-\tfrac12\log e. \tag{1}
$$
首尾取等的充要条件是存在 $C\subseteq B\subseteq V$ 使
$$
 P=\{X:C\subseteq X\subseteq B\},\qquad Q=2^B .
$$
对每个整数 $r\ge0$ 还有整数形式
$$
 q\,(w(P)+F(e))\ \ge\ e\big((r+1)q-2^r\big). \tag{2}
$$
$r$ 增加一时括号内增加 $q-2^r$，所以可取 $r=\lceil\log q\rceil$。当 $q$ 是二的幂时，这恰好给出 (1) 的第一步。介于相邻两个幂之间时，整数形式可以更强。

取 $Q=P$ 即得 Reimer 平均集大小定理。若 $Q$ 并封闭，$P$ 是其中任一非空上集，也满足假设。这里上集指 $Q$ 中包含 $P$ 的某个成员的行都在 $P$ 中。例如可取所有大小不低于某阈值的行。第四节还给出固定外部迹的应用。

## 1. 所有两两并集的个数

对任意 $A,B\subseteq2^V$，写
$$
 A\vee B=\{X\cup Y:X\in A,\ Y\in B\},\qquad
 \uparrow B=\{Z\subseteq V:\exists Y\in B,\ Y\subseteq Z\}.
$$
若 $C\supseteq A\vee B$，$n=|V|$，则
$$
 2^n|C|\ \ge\ |A|\,|\uparrow B|. \tag{3}
$$

底集为空时直接成立。按任一点将每个族分成不含和含该点的两层，从上层删去该点。在剩余底集上有
$$
 \begin{aligned}
 (A_0\cap A_1)\vee B_0&\subseteq C_0\cap C_1,\\
 (A_0\cup A_1)\vee(B_0\cup B_1)&\subseteq C_0\cup C_1 .
 \end{aligned}
$$
记 $a,b$ 分别为 $A$ 两层的交、并大小，$u,v$ 分别为 $\uparrow B_0$ 和 $\uparrow(B_0\cup B_1)$ 的大小。后两族恰为 $\uparrow B$ 的两层。对两式用归纳假设再相加，
$$
 2^{n-1}|C|\ge au+bv\ge\tfrac12(a+b)(u+v)
$$
因 $(b-a)(v-u)\ge0$。故 (3) 成立，输入族也可以为空。取 $A=Q,B=C=P$，得
$$
 |\uparrow P|\le 2^n e/q. \tag{4}
$$
参见 [UnionImage.product](../formal/Frankl/UnionImage.lean)。

## 2. 上移得到的不交区间

采用 Reimer 的上移映射。Rodaro 在[定理 1、推论 1、命题 2 和第 5.2 节](https://arxiv.org/pdf/1208.5371v2)研究了上移映射在理想上的限制和局部平均大小。他的定理 3 已在区间估计中使用向上闭包的大小。这里进一步以 (4) 控制这个量，并保留二进制边数的精确值。

从 $P$ 开始，任意排列各点，每点处理一次。处理 $i$ 时，当且仅当 $X\cup\{i\}$ 不在当前族中，才把 $X$ 换成 $X\cup\{i\}$。同一步的替换同时进行。每次移动都到原来空着的位置，且不同的行不会相撞。记原来行 $X$ 的最终位置为 $f(X)$。

* 处理 $i$ 后可以给任意行添加 $i$ 而不离开当前族。较早处理过的 $j$ 也保留此性质。刚移动的行所需的 $j$ 扩张，由原来的 $j$ 扩张在本步添 $i$ 得到。若行留在原位，则原来该行和它的 $i$ 扩张都有 $j$ 扩张，所以该行的 $j$ 扩张也留在原位。
* 每一步当前族都对与**原始** $P$ 中的行取并保持稳定。初始时由并封闭性成立。移动的行可以用原并集的 $i$ 扩张，留下的行则可用原来同时存在的并集及其 $i$ 扩张。
* 若 $Y\in P$ 且 $Y\subseteq f(X)$，则 $Y\subseteq X$。否则在某次移动后首次包含 $Y$。移动前的行与 $Y$ 的并恰是原来缺少的 $i$ 扩张，矛盾。

故 $f(P)$ 向上封闭。各区间 $[X,f(X)]$ 两两不交，因为两个区间相交就会推出两行相互包含。这些区间全在 $\uparrow P$ 中。设 $\ell_X=|f(X)\setminus X|$，$H=\{V\setminus f(X):X\in P\}$。于是
$$
 \sum_{X\in P} 2^{\ell_X}\le |\uparrow P|\le 2^ne/q,\qquad
 w(P)=ne-w(H)-\sum_{X\in P}\ell_X. \tag{5}
$$
下集 $H$ 有 $e$ 行。其总大小就是内部立方体边数，至多为 $F(e)$。这也可直接由[两层不等式](../formal/Frankl/Profile.lean) $F(a)+F(b)+\min(a,b)\le F(a+b)$ 归纳得到，因为下集的两层嵌套，两层之间的边数就是较小一层的大小。参见 [IsIdeal.total_size](../formal/Frankl/Fibre.lean) 和[上移构造](../formal/Frankl/Rising.lean)。

## 3. 取整和等号

在 (5) 用 Jensen 不等式得 $\sum_X\ell_X\le e(n-\log q)$，这给出 (1) 的第一步。要得 (2)，在 $k=r+\ell_X$ 处使用整数不等式
$$
 (k+1)2^n\le n\,2^n+2^k .
$$
$k<n$ 时显然。否则令 $d=k-n$，使用整数不等式 $1+d\le2^d$。对各行求和并用 (5) 即得。

对第二步，证明 $2^{2F(e)}\le e^e$，约定 $0^0=1$。按奇偶性分组有
$$
 F(2k)=2F(k)+k,\qquad F(2k+1)=F(k)+F(k+1)+k.
$$
偶数时把 $k$ 的不等式平方再乘以 $2^{2k}$。当 $2k+1>1$ 时，归纳假设给出左端至多为
$$
 (4k(k+1))^k(k+1)<(2k+1)^{2k+1}.
$$
零和一为起点。特别地，正整数取等时必为二的幂。

若 (1) 首尾相等，则 $w(H)=\tfrac12 e\log e$。达到此值的下集必为某个 $2^D$。事实上，在任一用过的点上分层，设上层占比为 $p$。分别估计两层，离等号至少还差 $e(h_2(p)/2-p)$，其中 $h_2$ 是以比特为单位的二元熵。因为 $0<p\le1/2$，由严格凹性知 $p=1/2$。嵌套的两层必相同，且本身也取等。归纳即得。

于是每个 $f(X)$ 都含有 $V\setminus D$。若 $X\cap D\subseteq Y\cap D$，则 $X\subseteq f(Y)$，从而 $X\subseteq Y$。投影到 $D$ 在 $P$ 上单射，由行数知也满射。$X\cap D$ 和 $f(X)\cap D$ 都遍历 $2^D$，由逐行包含知二者逐行相等。Jensen 等号要求所有 $\ell_X$ 相等，故 $|X\setminus D|$ 为常数。与投影为空的行比较可知 $X\setminus D$ 固定为某个 $C$。故 $P=[C,B]$，其中 $B=C\cup D$。稳定性要求 $Q$ 的每一行都包含于 $B$，而 (1) 取等又要求 $q=2^{|B|}$。反过来，这些区间和立方体确实取等。

## 4. 两项应用

**固定外部迹。** 在并封闭族 $\mathcal A$ 中固定一组列 $S$ 和一个实际出现的外部迹 $Z$。令
$$
 P=\{X\cap S:X\in\mathcal A,\ X\setminus S=Z\},\quad
 Q=\{X\cap S:X\in\mathcal A,\ X\setminus S\subseteq Z\}.
$$
两个族中都只计互异的迹。第一类行与第二类行取并后仍有外部迹 $Z$，因此 (1) 中的 $q$ 可以把更小外部迹对应的内部投影也算进去。

**投影边。** 令 $Q$ 为所有遗漏 $i$ 的行，$P$ 为其中满足 $X\cup\{i\}$ 也出现的行 $X$。对边的两端同时与 $Q$ 的某行取并就得稳定性。全局极小严格反例由 [731 行证明](../rows/band-zh.md)满足 $q\ge366$。在 (2) 中取 $r=9$ 得
$$
 J=w(P)\ge 10e-F(e)-\lfloor512e/366\rfloor .
$$
特别地，**十五条完整边的基行大小之和至少为 102**。

若全局极小反例有十五列，删去 $i$。当[最小上影排序](../rows/orders-zh.md)能全部完成时，有符号得分满足 $8T\le5149$。每个剩余列 $j$ 的偏差至少为 $1-e+2d_j$，其中 $d_j$ 为包含 $j$ 的基行数。这些下界的和为 $14(1-e)+2J$，每个都至多为 $1+e$。得分中各系数非负，把三项扣减应用于下界，得
$$
 8T\ge8(m-e)+112(1-e)+16J-13(1+e)
       \ge8\cdot731+99-133e+16J .
$$
在 $5\le e\le26$ 上它都大于 5149。因此**边数至多为 26 时，投影排序必须提前停止**。[十五条边定理](../rows/orders-zh.md)已经排除了 $e<15$。本论证仍留下 $15\le e\le26$ 时提前停止的情形。

## 5. 来源及核验范围

* D. Reimer, *An Average Set Size Theorem*, Combinatorics, Probability and Computing **12** (2003), 89–93。
* E. Rodaro, [*Union-Closed vs Upward-Closed Families of Finite Sets*](https://arxiv.org/abs/1208.5371v2)，特别是第 3 节和第 5.2 节。

[Lean](../formal/Frankl/RelativeRows.lean) 覆盖了并集计数、区间构造、(1) 和 (2)、上集和固定外部迹的应用，以及投影中的整数比较。取等分类仍为书面证明。极小反例的行数和有符号排序输入也用到了较早的书面论证与证书。另有[小规模检验](verification.md)。一般的 Frankl 猜想仍未解决。
