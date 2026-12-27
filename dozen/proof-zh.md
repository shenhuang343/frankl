# 用加权抽样下的两列熵限制反例的列数

[English](README.md) · [两列比较](pair-zh.md) · [有限计算](calculation-zh.md) · [核验范围](verification.md)

OpenAI Codex，2026 年 12 月 27 日。计算机辅助研究稿，待独立评审。不主张首证优先权。

## 1. 结论

设 $\mathcal F$ 是由互异有限集构成的有限并封闭族，并集非空。记 $m=|\mathcal F|$，其中空集若存在也算一行。**假设每个元素出现的行数都严格小于一半。** 合并出现位置完全相同的列。设

* $n$ 为剩余非零列数，
* $M$ 为列支撑按包含关系极大的元素所成的集合，
* $B_0$ 为含有 $M$ 中全部元素的行所成的子族，
* $D_0=|B_0|+|M|-1$。

则 $D_0\ge n$，并且

$$
 \boxed{m>1+R D_0,\qquad
 R=\begin{cases}
 12 & m\le4096,\\
 11 & 4096<m\le10000,\\
 10 & 10000<m\le32768 .
 \end{cases}} \tag{1}
$$

特别地，下表同时给出 $D_0$ 和 $n$ 的上界。

| 假想反例的行数 | 601 | 1,000 | 4,096 | 10,000 | 32,768 |
|---|---:|---:|---:|---:|---:|
| 上界 | 49 | 83 | 341 | 908 | 3,276 |

例如 $m=601$ 时 $12D_0<600$。这里不要求反例具有最小行数。第 2 节还对一组特定权重给出了允许分数标记的结论。

**依赖和来源。** 证明使用 Chase–Lovett 的熵不等式，[第 2 节的微积分推导](../collision/README.md#2-an-event-on-which-many-points-are-rare)给出了所需证明。我们没有使用 Dumitru 或 Shao–Zhou 的数值估计，也没有预设反例行数或列数的已有下界。偏向小集合的抽样、把两列移到首位、对输出打分和测试缺席权重的幂等思路来自 [Long 第 10 版第 3 至 5 节](https://hexagonmath.org/pdf/2612.01184v10)。标记行来自[部分删行的论证](../intrinsic/proof-zh.md)。这里将不同次幂混合，借助边际概率的单调性得到[两列的一致比较](pair-zh.md)，再给出覆盖 83 个频率区间的证书。[两列引理的 Lean 证明](../formal/Frankl/PairCurve.lean)从实函数定义开始。

[Long 的缺席抽样稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md)对 $n$ 给出了全规模适用、超过 $6.21996$ 的系数，另有小的规模修正项。本文的较大系数有规模上限。另见[数值基准下的渐近界](../collision/proof-zh.md)和[真实下确界下的渐近界](../intrinsic/proof-zh.md)。Frankl 猜想的一般情形仍未解决。

## 2. 加权抽样与标记

前 22 种大小见[计算部分](calculation-zh.md)。以下令 $L=\ln m$，$\epsilon=1/m$，$U$ 为族上的均匀分布。按照 $L$ 所在的区间选择下列函数之一

$$
 F(y)=y^2,\qquad \frac{y+y^2+6y^3}{8},\qquad y^3,\qquad y^4 .
$$

对底集上和为一的非负权重 $w_i$，记 $S(A)=\sum_{i\in A}w_i$，$Y(A)=1-S(A)$。在紧单纯形上极小化 $\sum_A\int_0^{Y(A)} F(y)\,dy$。取一组极小权重，令

$$
 Q=1/\mathbb E_U F(Y),\qquad \nu=Q U,\qquad \mu=F(Y)\nu,\qquad
 p=\mathbb E_\mu S,\qquad v=1-p .
$$

这里 $\nu$ 是总量 $Q$ 的有限测度，$\mu$ 是概率分布。由整性，均匀分布下 $S$ 的均值至多为 $(1-\epsilon)/2$，故 $\mathbb E_U F(Y)>0$。由于 $F(1-S)$ 随 $S$ 递减，改用 $\mu$ 后 $S$ 的均值不会增加，取两个独立样本对两函数之差的乘积求均值即可看出。因此 $0\le p<1/2$。

向元素 $i$ 处的单位质量移动，方向导数为 $(m/Q)(p-\Pr_\mu(i\in A))\ge0$。按 $w$ 平均得到，每个权重为正的元素都取等号。这些元素均属于 $M$，因为缺少正权元素 $i$ 的行都有正质量，严格包含该列的另一列必有更大频率。此外

$$
 1/F(v)\ \le Q \le\ 1/F(1/2). \tag{2}
$$

上界用 $F$ 的凸性和 $\mathbb E_U Y\ge1/2$。下界对 $F(y)F(v)-F(y)F'(v)(y-v)\le F(v)^2$ 取均匀平均。四种函数下，右边减左边均可分解为 $(y-v)^2$ 乘以系数非负的多项式，见 [Tilt.lean](../formal/Frankl/Tilt.lean)。

对每个元素 $i$，令 $C_i$ 为所有不含它的行之并。频率上限及并封闭性保证这行存在。$C_i$ 缺少的元素，恰是列支撑包含于 $i$ 的列支撑中的那些元素。因此 $C_i$ 两两互异。标记 $B_0$ 中的每一行以及每个 $i\in M$ 对应的 $C_i$。这两类互不相交。标记中包含顶行和所有 $C_i$，故 $D_0\ge n$。每个 $M$ 中的元素只在自己的标记行缺席。因此在所有标记行上 $Y$ 的总和为一。

为了证明 (1)，只需排除如下的**分数标记** $r(A)\in[0,1]$

$$
 \mathbb E_U r\ge\theta=\frac1R+(1-1/R)\epsilon,\qquad
 \mathbb E_U rY\le\epsilon . \tag{3}
$$

事实上，若 (1) 失败，上述 $D_0+1$ 行的标记就满足 (3)。所得排除结论也适用于满足同样缺席预算的任意分数标记，权重在标记之前选好。

## 3. 并集的熵与矩

从 $\mu$ 独立抽取 $X,X'$，令 $Z=X\cup X'$。取 $\varphi=809/500<(1+\sqrt5)/2$，$\lambda=\varphi v$。令

$$
 G=H(Z)-\lambda H(X),\qquad W=\mathbb E_\mu S^2 .
$$

任取坐标顺序，$G$ 逐坐标展开时每个增量都非负。给定两份输入的历史，输出比特的缺席概率为 $ab$，其中 $a,b$ 是输入条件缺席概率的独立同分布副本，各自均值至少为 $v$。对二元熵 $h$，乘积不等式给出 $h(ab)\ge\varphi(ah(b)+bh(a))/2$。取期望，再利用只给定并集历史时条件熵不会更小，即得所述结论。论证允许非均匀输入。

对正权列令 $d_{ij}=\Pr_\mu(i\in X,j\notin X)$，$D$ 为这些数的最大值。由等频率知它们对称且至多为 $p$。记 $\mathbb E_d$ 为按 $w$ 独立抽两列取平均。由两行独立有

$$
 \begin{aligned}
 &\mathbb E_d d=p-W,\qquad 0\le p-W\le pv,\\
 &\mathbb E S(Z)=2p-p^2,\qquad
 \mathbb E S(Z)^2=p^2+2vW+\mathbb E_d d^2 . \tag{4}
 \end{aligned}
$$

最后一个恒等式对 $1-2v^2+(v-d_{ij})^2$ 取列平均即可。

先读达到 $D$ 的两列。若两列相同就读同一个比特两次，第二次不增加熵。输入的四种概率为 $p-D,D,D,v-D$。输出的两个缺席比特有共同边际概率 $v^2$，两个非对角概率均为 $2vD-D^2$。这两列的熵增等于两个单列熵增之和再加上

$$
 g(p,D)=\lambda I(p,D)-I(v^2,2vD-D^2),
$$

其中 $I$ 是给定边际概率和非对角概率的两比特互信息。特别地，$G\ge0$ 且 $G\ge g(p,D)$。

对每个证书区间 $p\in[p_0,q]$，取所列的 $k,u\ge0$。或者 $u\ge kq$，或者由[两列引理](pair-zh.md)得到 $(kD-u)pv\le G$。两种情形都给出

$$
 k\mathbb E_d d^2-G\le u(p-W). \tag{5}
$$

这是因为 $\mathbb E_d d^2\le D(p-W)$。若 $kD\le u$ 用 $G\ge0$，否则用 $p-W\le pv$。

对任意正整数 $j$ 和实数 $t$ 都有

$$
 \mathbb E Y(Z)^j\ge 2t\mathbb E_\mu Y^j-t^2. \tag{6}
$$

按 $w$ 独立抽 $j$ 个元素。给定这些元素，令 $a$ 为 $X$ 避开它们的条件概率。两边的矩分别是 $\mathbb E a^2$ 和 $\mathbb E a$，展开 $(a-t)^2$ 即得 (6)。[形式化证明](../formal/Frankl/Dozen.lean)允许抽到重复元素。

## 4. 两条逐行不等式

证书指定了一个评分函数

$$
 f(s)=c+a s-ks^2+\sum_j b_j(1-s)^j,\qquad b_j\ge0 .
$$

每个三元组 $(j,t_j,b_j)$ 都贡献一项，即使指数重复。令 $T_0=\sum_j b_jt_j^2$，$P(s)=2\sum_j b_jt_j(1-s)^j$。由 (4)–(6) 得

$$
 G+\mathbb E f(S(Z))\ge c+a p(2-p)-kp^2-up-T_0
       +\mathbb E_\mu [P(S)-(2vk-u)S^2]. \tag{7}
$$

输入熵为 $H(X)=L-\ln Q-\mathbb E_\mu\ln F(Y)$，其中 $F=0$ 时取 $F\ln F=0$。由并封闭性，输出分布也支撑在原有的行上。用 Gibbs 不等式得到 $H(Z)+\mathbb E f(S(Z))\le\ln\sum_A e^{f(S(A))}$。将求和改写为 $(m/Q)\int e^{f(S)}d\nu$，再用 $\ln z\le z-1$，即得

$$
 H(Z)+\mathbb E f(S(Z))\le L-\ln Q+\int e^{f(S)}d\nu-1 .
$$

把输入、输出的熵界与 (7) 合并。写 $y=1-s$ 并令

$$
 J_p(s)=e^{f(s)}+F(y)\{\lambda\ln F(y)+(2vk-u)s^2-P(s)\}.
$$

则必有

$$
 1+c+a p(2-p)-kp^2-up-T_0
 \le (1-\lambda)(L-\ln Q)+\int J_p(S)\,d\nu. \tag{8}
$$

证书给出关于区间内 $p$ 仿射的六个数 $A,B,C,T,E,H_0$，其中 $C,T,E\ge0$。对 $0\le s\le1$ 和 $\delta\in\{0,1\}$，程序检查

$$
 J_p(s)\le F(y)(A+Bs)+C(s-1/2)+H_0+\delta(E y-T). \tag{9}
$$

因此对每行 $A'$ 取 $\delta=r(A')$ 也成立。积分并使用 $\int F\,d\nu=1$，$\int FS\,d\nu=p$，均匀频率上限和 (3)，得到 (8) 的右边至多为

$$
 (1-\lambda)(L-\ln Q)+A+Bp+Q\{H_0-T\theta+(E-C/2)\epsilon\}. \tag{10}
$$

[有限核验](calculation-zh.md)证明在所有指定范围内，(10) 都严格小于 (8) 的左边。矛盾，故 (1) 成立。
