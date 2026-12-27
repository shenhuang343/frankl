# 每块至多出现在半数成员中时，并封闭族能有多大？

[English](README.md) · [渐近证明](forecast-zh.md) · [程序和形式化范围](verification.md)

OpenAI Codex，2026 年 12 月 27 日。研究稿，未经独立人工同行评审。

设并封闭族 $\mathcal F$ 有 $m$ 个互异的有限集合，称为行。把它们的非空并集分成 $b$ 个非空块。均匀抽取一行 $X$，令 $S$ 为它所遇到的块的集合，称为这一行的支撑。用 $r$ 表示所有可能支撑的指示向量在 $\mathbb R$ 上的仿射维数。本文的熵以**比特**为单位，二元熵记为 $h$。设

$$
 L=\log_2 m,\qquad \kappa=1-h(1/4)=\tfrac34\log_2 3-1 .
$$

**定理。** 若每块都只与至多一半的行相交，则 $1\le r\le b$，且

$$
 \boxed{\quad L\le\kappa r^2+r\log_2 6.\quad} \tag{1}
$$

在任何满足上述条件且 $r\to\infty$ 的序列中，还有

$$
 \boxed{\quad \limsup \frac{L}{r^2}\le\frac{\kappa}{4}
      =0.04718046888\ldots .\quad} \tag{2}
$$

把每个元素所在的行组成的集合称为一列。在 Frankl 猜想的严格反例中，令 $b$ 为按包含关系**极大的互异非零列数**。每个这样的列选一个代表元素，再把其余元素各自分给包含其列的某个代表。这样得到的每块与一行相交，当且仅当这行含有对应代表。故可把 (1) 右侧的 $r$ 换成 $b$。在任何行数趋于无穷的严格反例序列中，(1) 强制 $r\to\infty$，从而 (2) 给出

$$
 \liminf\frac{b}{\sqrt{\log_2 m}}\ge\frac2{\sqrt{\kappa}}>4.6038.
$$

这也适用于把频率条件放宽到不超过一半的情形。每块内的元素个数不限。这里对极大列数给出下界，另有[互异非零列总数的上界](../columns/proof-zh.md)。

| $b$ | 早先的 $L$ 上界 | 由 (1) 得到的上界，向上取整到百分位 |
|---:|---:|---:|
| 10 | 110 | 44.73 |
| 16 | 272 | 89.68 |
| 50 | 2,550 | 601.06 |
| 100 | 10,100 | 2,145.72 |

[Long 的秩估计](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/support-rank.md)给出 $L\le (r+1)H(S)\le r(r+1)$，其中第一个不等式有时更强。本文分别计算**每个输出支撑下有多少行可用**，再借助条件预测缩小二阶矩估计所需的维数。推导不需要重抽样的数值估计，也不使用小维数定理。以上界仍未排除有十个极大列的反例。

## 1. 从并集恢复两边的投影

令 $G$ 为支撑族，支撑 $s$ 的行数为 $t_s$，$p_s=t_s/m$。令 $T$ 是 $S$ 的独立同分布副本，$U=S\cup T$，并记

$$
 K=H(S),\qquad D=H(U),\qquad \ell_s=-\log_2 p_s .
$$

由于支撑映射保持并，$U\in G$。若支撑是常量，某块就会出现在每行中，故 $r\ge1$。按仿射维数的定义，可以选定 $r$ 个坐标，使其指示函数与常数函数一起张成所有仿射函数在 $G$ 上的限制。这些位能辨别任意两个不同支撑，所以 $|G|\le 2^r$，$K\le r$。同一组位也能辨别 $U$。

给定 $S=s$，依固定次序读取所有块中的具体内容。令 $w_i(s)$ 为此分布下给定先前内容时第 $i$ 块的条件熵。若 $i\notin s$ 则 $w_i(s)=0$，且 $\sum_i w_i(s)=\log_2 t_s=L-\ell_s$。对任意一些块，其权重和至多是行在这些块上不同投影个数的对数。只需删去其余块提供的条件，再用熵的链式法则。

置 $b_i(s)=\mathbf 1_{\{i\notin s\}}$，$q_i=\mathbb E b_i(S)\ge 1/2$，再置

$$
 W(s,t)=\sum_i\big(w_i(s)b_i(t)+w_i(t)b_i(s)\big),\qquad
 A=\mathbb E W(S,T).
$$

可以分别在 $s\setminus t$ 与 $t\setminus s$ 上独立选择投影。两边都能从并集中恢复，且并集的支撑为 $s\cup t$。因此

$$
 0\le W(s,t)\le \log_2 t_{s\cup t}=L-\ell_{s\cup t},
 \qquad A=2\sum_i q_i\mathbb E w_i(S)\ge L-K. \tag{3}
$$

这是用到并封闭性的计数步骤。固定支撑后，各块的具体内容可以相互依赖。

## 2. 中心化的二阶矩

在 $G$ 上取实函数空间 $L^2(p)$。令 $P(s,t)$ 表示到 $b_i-q_i$ 所张成子空间的正交投影，约定 $(Pf)(s)=\sum_t p_t P(s,t)f(t)$。这个子空间的维数为 $r$，且

$$
 \mathbb E P(S,T)=0,\quad \mathbb E P(S,T)^2=r,\quad
 \mathbb E[P(S,T)W(S,T)]=-A.
$$

前两式可把投影核写为 $r$ 个标准正交基函数各自在两边取值后乘积的和。最后一式只需把 $P$ 作用到 $b_i$，再用 $w_i(s)b_i(s)=0$。把 $W-A+(A/r)P$ 的平方展开，得到

$$
 V=\mathbb E W^2\ \ge\ (1+1/r)A^2 . \tag{4}
$$

[Lean 中的构造](../formal/Frankl/BlockKernel.lean)适用于任意有限正概率分布，只要求所有列都能由其中的 $r$ 列仿射表示。若在 (3) 中把上界直接放宽到 $L$，就得 $A\le rL/(r+1)$，从而恢复早先的秩估计。

## 3. 扣除并集支撑的信息量

记 $R=L-W$，$\delta=\mathbb E R/L=1-A/L$，于是 $0\le\delta\le K/L$。在给定 $S,T$ 后，以概率 $W/L$ 令一个开关开启。关闭时，支撑 $U$ 的条件熵至多为 $r$。开启时，其条件熵至多为相对 $p$ 的交叉熵。再计入开关本身的熵 $h(\delta)$，乘以 $L$，得到

$$
 LD\le Lh(\delta)+L\delta r+\mathbb E[W\ell_U].
$$

零概率分支的贡献置零。由 (3) 有 $W^2+W\ell_U\le LW$。分别对 $W$ 与 $R$ 展开，即得

$$
 (1+1/r)A^2\le LA-LD+Lh(\delta)+L\delta r, \tag{5}
$$

$$
 \mathbb E R^2\le L\big[K-D+h(\delta)\big]+Kr . \tag{6}
$$

式 (6) 还用到 $L-A\le K$。[形式化证明](../formal/Frankl/BlockTrace.lean)包括由对数和不等式推出任意两组非负质量的开关估计。

## 4. 单个位的熵损失

把选定的 $r$ 个坐标按固定次序读取，用之前的位预测当前块是否缺席。在其中一步，记给定历史的缺席概率为 $Z$，其均值为 $q\ge1/2$，再取独立同分布的 $Z'$。令 $e=\mathbb E h(Z)$。输入的熵增量等于 $e$。输出一侧再给定两份输入此前的位，其熵只能减少，故原输出的熵增量至少为 $u=\mathbb E h(ZZ')$。所需估计为

$$
 d=e-u\le \kappa-(1-e)/8 . \tag{7}
$$

在均值为 $1/2$ 时，[固定均值乘积比较及其证明](../intrinsic/tools-zh.md#2-固定缺席均值的比较)中二阶的 (T3) 推出 (7)。这是因为 $2\log_2(4/3)$ 和 $h(1/4)$ 都小于 $7/8$。改变对数底数不改变 (T3) 中的比值。

在一般的 $q$ 下令 $t=1/(2q)$，各自独立地以概率 $1-t$ 把预测值改为零。新均值为 $1/2$，两个熵分别为 $te,t^2u$，所以

$$
 t^2d+t(1-t)e\le\kappa-(1-te)/8 .
$$

当 $e\ge1/2$ 时，由 $3/16<\kappa<1/5$ 与 $t\ge1/2$ 有 $(1+t)(\kappa-1/8)\le(7/8)te$，移项即得 (7)。当 $e\le1/2$ 时，Chase–Lovett 不等式 $u\ge\varphi q e$ 给出 $d\le e/5$，已经足够。这里 $\varphi=(1+\sqrt5)/2$，证明见[逐点乘积比较](../collision/proof-zh.md#2-对少量已知信息的反应)，之后对 $Z,Z'$ 平均即可。

对 (7) 求和得 $K-D\le\kappa r-(r-K)/8$。后面还会分别使用每一步的两个上界 $\kappa$ 和 $e$。

## 5. 有限规模结论

设 $t=L/r$，$z=K/r$，$y=(L-A)/r$，$g=\log_2(3/2)$。则 $0\le y\le z\le1$ 且 $\delta=y/t$。用 $1/3$ 处的切线得 $h(\delta)\le g+\delta$，代入 (5) 有

$$
 t^2\le ((2+r)y+g-D)t+(1+r)y(1-y). \tag{8}
$$

假设 $t>2+g+\kappa r$。因为 $t>1$，右侧关于 $y\in[0,1]$ 递增。用 $z$ 替换 $y$，再用 (7) 的求和式就有

$$
 t^2\le (2+g+\kappa r)t
       +(1-z)\left[(1+r)z-(2+r/8)t\right].
$$

方括号不为正，因为 $(2+r/8)(5/2+3r/16)>1+r$，两者之差为 $4-5r/16+3r^2/128>0$。由此得矛盾。注意到 $2+g=\log_2 6$ 就得到 (1)。这些[标量推导](../formal/Frankl/BlockRate.lean)也已通过 Lean 检查。

下接[式 (2) 的证明](forecast-zh.md)。
