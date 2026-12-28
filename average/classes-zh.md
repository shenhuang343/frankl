# 用生成元类改进 Frankl 猜想的平均大小判据

**AI 研究稿，未经独立人工同行评审。** [English](classes.md) · [Lean 主定理](../formal/Frankl/ClassCriterion.lean) · [局部最优常数](../formal/Frankl/ThirdSharp.lean) · [核验范围](verification.md#generator-classes)

后续的[最小上影证明](minimum-zh.md)对非空成员的平均大小给出 $7/5$ 判据。

设 $\mathcal F$ 是有限个互异有限集组成的并封闭族，至少含一个非空成员。称成员为行。令 $m=|\mathcal F|$，$w(\mathcal F)=\sum_{X\in\mathcal F}|X|$，所有对数以 2 为底，$0\log 0=0$。记
$$
 c=2\log(3/2)=1.1699250014\ldots,\qquad
 d=13-\tfrac{15}{2}\log 3=1.1127812445\ldots .
$$

**定理 1。** 若
$$
 \frac{w(\mathcal F)}m\ \le\ \frac12\log m+c+\frac d m ,
 \tag{1}
$$
则有元素至少出现在一半的行中。行数和列数均不限。也可以补入空集后再检验。对 $m\ge5$，(1) 等价于
$$
 2^{2w(\mathcal F)+4m}\le 2^{26}m^m3^{4m-15}.
 \tag{2}
$$

[前稿](lines-zh.md)给出的常数项是 $53/48$。其中第 6 节证明，以前稿的增量为上限，即使每步放宽一个整数单位，符合该条件的任意递推也只能得到至多 $281/252=1.115079\ldots$ 的常数项。这里通过重新估计含选定列的那些行的总大小，提高了可用的增量。Frankl 猜想的一般情形仍未解决。

## 1. 上影密度至多三分之一的族

设 $P\subseteq 2^V$ 是非空并封闭族，$n=|V|, b=|P|$。令
$$
 D=\uparrow P=\{Y\subseteq V:\exists X\in P,\ X\subseteq Y\},\qquad h=|D|.
$$
设 $F(j)$ 为 $0,\ldots,j-1$ 的二进制表示中 1 的总数。若 $k\ge0$ 满足
$$
 2F(j)+kj\le nj\qquad(1\le j\le h),
 \tag{3}
$$
则对满足 $qh\le b2^n$ 的每个正数 $q$，有
$$
 2w(P)\ge b(\log q+k). \tag{4}
$$
事实上当 $3h\le2^n$ 时可以取 $k=2$，见[二进制边数估计](../stability/proof-zh.md#3-二进制边数函数)和 [StopProfile](../formal/Frankl/StopProfile.lean)。

**定理 2。** 在所有 $3h\le2^n$ 的上述族中，
$$
 \inf\left(\frac{w(P)}b-\frac12\log b\right)
   =1+\frac12\log 3 .
 \tag{5}
$$
每个有限族都严格超过这个值。这个最优性结论针对上影密度条件。它没有断言 (1) 的常数对 Frankl 问题最优。

## 2. 生成元分层

用 $V$ 中的补集把 $P$ 变成闭于交的族 $A$。它的下影 $K=\{y:\exists X\in A,\ y\subseteq X\}$ 有 $h$ 个成员。对 $y\in K$，令 $x(y)$ 为所有包含 $y$ 的 $A$ 中成员的交。记
$$
 G_X=\{y\in K:x(y)=X\},\qquad J_X=|G_X|,\qquad
 v(y)=1/J_{x(y)} ,
$$
并在 $K$ 外令 $v=0$。每个类都含 $X$ 本身，权重之和为 1。

这个权重随包含关系递减。事实上若 $X\subseteq Z$ 且二者在 $A$ 中，映射 $y\mapsto y\cup(Z\setminus X)$ 把 $G_X$ 单射到 $G_Z$。新集合在 $Z$ 内，闭包包含 $X$ 及 $Z\setminus X$，取交 $X$ 可以恢复 $y$。再用闭包的单调性即得。

对 $t>0$，令 $H_t=\{y:v(y)\ge t\}$。这是下集，大小至多 $h$。任意 $j$ 个顶点诱导的立方体内部边最多 $F(j)$ 条，证明见[二进制递推](../audit/density-zh.md)。下集的总大小恰为其内部边数。由 (3)，
$$
 \sum_{y\in H_t}(n-2|y|)\ge k|H_t|.
$$
按高度积分，或对权重的有限个不同取值逐层相加，可得
$$
 \sum_{y\in K}v(y)(n-2|y|)\ge kb.
$$

对 $y\in G_X$，遗漏集合 $X\setminus y$ 也组成下集，因为在 $X$ 内增大 $y$ 会保持其闭包。故
$\sum_{y\in G_X}|X\setminus y|\le F(J_X)$。把上式按类相加，利用 $n-2|X|=2|V\setminus X|-n$，得
$$
 (n+k)b\le 2w(P)+\sum_{X\in A}\frac{2F(J_X)}{J_X}.
 \tag{6}
$$
这一步采用 [Aguilera 第 7.3 节](https://hexagonmath.org/pdf/2612.08211v1)和 [Long 第 2 版命题 6](https://hexagonmath.org/pdf/2612.08301v2)的生成元计数与分层思想。这里只需未截断的权重。上面直接证明了对任意 $P$ 的形式。

用 $2F(j)\le j\log j$ 和对数的凹性，(6) 最后的和至多为 $b\log(h/b)$，因为 $\sum_X J_X=h$。代入 $h/b\le2^n/q$ 就得到 (4)。取 $q=3b,k=2$ 即得 (5) 的下界。若取等，则 $2^{2w(P)}=(12b)^b$，右侧可被 3 整除，矛盾。

## 3. 逼近下确界

从零维的空族出发。每次加入两个新元素，把旧行放在新坐标的 $10$ 面，把原立方体的全部子集放在 $11$ 面，另外两面留空。所得族向上封闭，因而也并封闭且 $h=b$。若旧维数为 $n$，新行数是 $b+2^n$，新总大小是
$$
 w(P)+b+(n/2+2)2^n.
$$
所以在 $n=2t$ 维有 $3b+1=2^n$ 和 $2w(P)=(n+2)b$。当 $t\ge1$ 时，(5) 左侧被取下确界的表达式比右侧多出
$\tfrac12\log(1+1/(3b))$，趋于零。这给出[任意误差下的构造](../formal/Frankl/ThirdModel.lean)。这些例子有高频点。

## 4. 用到内部行

称所有列都少于一半为严格反例。对非空有限列集 $S$ 与 $i\in S$，记
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
严格反例一定满足
$$
 \text{对每个非空 } S,\quad \exists i\in S,\quad 6|U_i(S)|<2^{|S|}.
 \tag{7}
$$
否则在这个 $S$ 上按外部部分分组，每组投影到 $S$ 后并封闭，且与内部行取并保持稳定。由[局部秩不等式](../rows/boolean-zh.md)，每组的平均投影大小至少为 $|S|/2$，相加矛盾。

我们证明，只要 $\mathcal F$ 并封闭且满足 (7)，对每个 $S$ 中的内部行 $R=\mathcal F\cap2^S$，若 $m=|R|\ge3$，就有
$$
 w(R)\ge G(m),\qquad G(x)=\tfrac12 x\log x+cx+d .
 \tag{8}
$$
对 $|S|$ 归纳。每个非空行至少三元，任意两个不同非空行的并至少四元，所以 $w(R)\ge3m-2$。这足以处理 $m=3,4$，其中 $G(3)=7$、$G(4)=9+\tfrac12\log3<10$。

设 $m\ge5$，按 (7) 选 $i$，令 $V=S\setminus\{i\}$。拆为不含该列的行 $A=\mathcal F\cap 2^V$ 和含该列并删去它的行 $B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}$。记 $a=|A|,b=|B|$。若 $b=0$ 用归纳。否则 $B$ 并封闭，且 $A$ 中的任意行与 $B$ 中的行取并所得仍在 $B$。由[并像不等式](relative-zh.md)和 (7)，
$$
 a|\uparrow B|\le b2^{|V|},\qquad 3|\uparrow B|<2^{|V|}.
$$
令 $q=\max(a,3b)$。用 (4) 得
$$
 w(B)+b\ge b(2+\tfrac12\log q). \tag{9}
$$
记 $J(x)=x\log x$。由凸性，先把增量的起点移到 $q$，再用 $[q,4q/3]$ 上的弦，
$$
 J(a+b)-J(a)\le J(q+b)-J(q)
 \le b\log q+4b\log(4/3).
$$
从 (9) 扣去其一半，至少余下 $cb$。所以当 $a\ge3$ 时，$w(R)=w(A)+w(B)+b\ge G(a)+G(m)-G(a)$。

当 $a\le2$ 时，直接用 $w(A)\ge J(a)/2+2(a-1)$。再用 $J(m)-J(a)-J(b)\le m$ 和 (9) 的较弱形式 $w(B)+b\ge J(b)/2+8b/3$，得
$$
 w(R)-J(m)/2\ge2(a-1)+8b/3-m/2
 \ge 6m/5+9/8\ge cm+d.
$$
中间一步用 $a\le2,m\ge5$，最后一步用 $19/12\le\log 3\le8/5$。这就证明了 (8)。

严格反例至少有五行，因为四行以内每个元素至多出现一次，任意非空行就只能等于顶行，立刻矛盾。把 (8) 用于整个族。取等会使 (2) 两侧相等，只有右侧能被 3 整除。故 (1) 足以推出有高频点。补入空集保持并封闭和严格反例性质。

## 5. 整数增量

对 $j\le 2^n$，二进制边数还满足
$$
 nj-2F(j)\ge 2j(1-j/2^n).
$$
用 $j\leftrightarrow2^n-j$ 的对称性化到 $j\le2^{n-1}$ 后，由较小一维的同一不等式即得，零维直接验证。因此任意非负整数 $r$ 和 $1\le j\le 2^n$ 满足
$$
 \frac{2F(j)}j\le n-r-1+\frac{2^r j}{2^n}.
$$
在 $r=0$，上一式的二次估计足够。由 $r$ 变到 $r+1$，若 $2^r j\ge2^n$ 则右侧不减。否则 $r\le n$，在 $n-r$ 维使用二次估计即可。

代回 (6)，得到 $2w(P)\ge(k+r+1)b-2^rh/2^n$。第 4 节中含所选列的那些行因而满足
$$
 w(B)+b\ \ge\ \frac b2\left(r+5-\frac{2^r}{q}\right),
 \qquad r=\lceil\log q\rceil .
 \tag{10}
$$
这一步也可和[前稿的整数增量](lines-zh.md)逐次取大。按[逐步取整的递推](cone-zh.md#7-保留逐步取整)使用初值 $0,0,3,7,10$，各步先向上取整再对所有拆分取小。例子如下，各列为严格反例的总大小下界。

| 行数 | 前稿逐步取整 | 本文对数式 | (10) 逐步取整 | 合并两种增量 |
|---:|---:|---:|---:|---:|
| 64 | 268 | 268 | 273 | 273 |
| 128 | 598 | 599 | 607 | 608 |
| 731 | 4,326 | 4,334 | 4,360 | 4,360 |
| 1,024 | 6,270 | 6,320 | 6,358 | 6,358 |

**核验范围。** 定理 1、局部下确界、内部行归纳及 (10) 均已在 Lean 中证明。(3)、(4) 的形式化版本用自然数 $k$ 与正整数 $q$，涵盖本文应用。逐步取整表是书面递推及程序计算。详见[核验记录](verification.md#generator-classes)。
