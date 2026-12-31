# 含固定两列的内部并最多有多少个仍可能失败

**AI 研究稿，未经独立人工同行评审。** [English](pair-limit.md) · [必要条件](../formal/Frankl/PairDualEquivalence.lean) · [构造](../formal/Frankl/PairObstructions.lean) · [极限](../formal/Frankl/PairLargest.lean) · [核验](verification.md#the-fixed-pair-limits)

[英文预印本与引用](https://shenhuang343.github.io/frankl/fc-fixed-pair.html) · [Hexagon 2612.12137v1](https://hexagonmath.org/2612.12137v1) · [PDF](../docs/fc-fixed-pair-v1.pdf)

设 $V=W\sqcup\{p,q\}$，$p\ne q$，$n=|V|$。取指定族 $P$ 中各子族的并，保留包含 $p,q$ 且包含于 $V$ 的行，再删去这两列，得到 $A\subseteq 2^W$。所谓失败，是指存在包含 $P$ 的有限并封闭扩张，使 **$V$ 中每个元素都出现不到一半**。扩张可以使用任意多个额外元素。这样的例子并未否定 Frankl 猜想。

**结果。** 有一个显式定义的数 $L$，满足
$$
 0.844744041715625600724382725848<L<0.844744041715625600724382725849.
$$
对**每个** $n\ge5$，都能构造含固定两列的内部并恰有 $\lfloor L2^{n-2}\rfloor$ 个的失败例子。结合[上界](pair-433-zh.md)，得到十二列以内的精确值。

| 标记列数 $n$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---|---|---|---|---|---|---|---|
| 失败时最多 | 6 | 13 | 27 | 54 | 108 | 216 | 432 | 865 |
| 保证完备性的最小数量 | 7 | 14 | 28 | 55 | 109 | 217 | 433 | 866 |

失败时 $|A|/2^{n-2}$ 的最大值随 $n$ 单调不减，极限 $R$ 满足
$$
 L\le R\le433/512,\qquad 0\le R-L<0.0009591 .
$$
[精确阈值证明](pair-optimum-zh.md)进一步得到 $R=L$ 和每个维数的精确行数。

## 1. 降维后的权重判据

先只指定 $P_A=\{X\cup\{p,q\}:X\in A\}$，这里 $A$ 可以是 $W$ 上的任意族。对立方体上的向上封闭族 $D$，记 $u=1-\Pr(D)$，并记
$$
 d_j=\Pr(D,j\in X)-\Pr(D,j\notin X),\qquad s(D)=\sum_j d_j,\qquad C_w(D)=\sum_j w_j d_j.
$$
概率均指均匀概率。第 $i$ 列的辅助检验在 $W\setminus\{i\}$ 的立方体上进行，记 $A_{i1}=\{X\setminus\{i\}:i\in X\in A\}$。

若 $P_A$ 在 $V$ 上 Frankl 完备，则 $W$ 上存在非负权重，使得
$$
 \begin{aligned}
 C_w(D)&\ge75u &&(D\supseteq A\text{ 向上封闭}),\\
 (3+t)w_i&\le75(1-t)+C_w(E)
 &&(E\supseteq A_{i1}\text{ 向上封闭},\ t=1-\Pr(E)).
 \end{aligned} \tag{1}
$$
反过来，若所有辅助检验的缺失比例 $t$ 都不超过 $1/3$，这两个条件也充分。例如 $|A|\ge(5/6)2^{|W|}$ 时，每个上半面最多缺三分之一，因而满足此条件。

**证明。** 对 $P_A$ 取总权重为一的[单面证书](proof-zh.md)，权重记作 $f$，令 $F=f_p+f_q$。在第 $p$ 列的检验中，下半面全取，上半面要求含 $q$ 且在 $W$ 上的部分属于 $D$。得分不等式为 $(1+u)f_p\le(1-u)f_q+C_f(D)$。交换 $p,q$ 再相加，得 $Fu\le C_f(D)$。在第 $i$ 列的检验中，下半面全取，上半面要求同时含 $p,q$ 且其余部分属于 $E$，得 $(3+t)f_i\le F(1-t)+C_f(E)$。取 $E$ 为整个立方体，则每个 $i\in W$ 满足 $3f_i\le F$，所以 $F>0$。令 $w_i=75 f_i/F$ 即得 (1)。

反向证明中，给 $p,q$ 各取权重 $270$，给第 $i$ 列取 $\max(135,540w_i/75)$。由于 $w_i\le25$，后者至多 180。给权重加下限只会增大或保持右侧的方向加权和。若被检验列的权重因下限而上调，用 $s(E)\ge2t$ 得
$$
 (3+t)135\le540(1-t)+135s(E)\qquad (t\le1/3).
$$
于是可用[两个充分条件](pair-density-zh.md)。这样便证明了上述假设下的等价性。

[单面代入](../formal/Frankl/PairFixedCosts.lean) · [必要性](../formal/Frankl/PairDualCuts.lean) · [缩放权重](../formal/Frankl/PairDualScale.lean) · [充分性](../formal/Frankl/PairDualEquivalence.lean)

## 2. 三列的权重被迫取到上限

设 $A$ 的每行都与 $J\cup\{i\}$ 相交，其中 $J=\{j,k\}$ 且 $i,j,k$ 互异。在第一项检验中取所有与这三列相交的集合。缺失比例为 $1/8$，这三列的 $d$ 均为 $1/8$，其余均为零。于是 $w_i+w_j+w_k\ge75$。三个权重只能都等于 25。

在三列以外任取 $\ell$，对其辅助检验仍取所有与这三列相交的集合，则 $(3+1/8)w_\ell\le75(7/8)+75/8$，所以 $w_\ell\le24$。由此得到第 $i$ 列的必要条件
$$
 100t\le24s(E)+d_j(E)+d_k(E) \tag{2}
$$
它适用于每个向上封闭的 $E\supseteq A_{i1}$。这里仅用到 (1) 的必要性。

[三列计算](../formal/Frankl/PairTripleWeights.lean) · [排除完备性](../formal/Frankl/PairNeeded.lean)

## 3. 二进制末段给出的失败例子

令 $d=n-3\ge2$，把 $W\setminus\{i\}$ 标成二进制位 $0,\ldots,d-1$，其中 $j,k$ 是最低两位。给定 $0\le b\le2^d$，取
$$
 \begin{aligned}
 A_{i0}&=\{X:X\cap J\ne\varnothing\},\\
 A_{i1}&=E=\{X:\textstyle\sum_{\ell\in X}2^\ell\ge b\}.
 \end{aligned}
$$
两个半面都向上封闭。只要并集涉及上半面的行，结果就仍在上半面，故 $A$ 并封闭。指定 $P_A$ 和空集，含固定两列的内部并恰有 $7\cdot 2^{d-2}-b$ 个。加入空行仍然失败，因为可以在见证扩张中一并加入空行。

设 $F(b)$ 为 $0,\ldots,b-1$ 的二进制表示中所有 1 的总数，$\Phi_d(b)=db-2F(b)$。在缺失的初段内，把各列的零数减去一数并求和，得 $2^ds(E)=\Phi_d(b)$。第 $\ell$ 位的完整周期互相抵消，故 $2^dd_\ell(E)\le2^\ell$。于是 (2) 蕴含 $100b\le24\Phi_d(b)+3$。只要
$$
 G_d(b)=25b-6\Phi_d(b)>0, \tag{3}
$$
就有整数 $4G_d(b)\ge4$，与 (2) 矛盾。特别地，取 $d=9,b=31$，有 $\Phi_9(31)=129$ 和 $G_9(31)=1$，在 $100b\le24\Phi_d(b)+3$ 中恰好相差一个单位。

[并封闭性](../formal/Frankl/PairChoiceRows.lean) · [最低两位](../formal/Frankl/PairSegmentCost.lean) · [一般维数](../formal/Frankl/PairObstructions.lean) · [五到十二列的精确值](../formal/Frankl/PairExactTwelve.lean)

## 4. 计算第一个严格为正的点

令 $b_d$ 为满足 $G_d(b)>0$ 的最小 $b$。因 $G_d(2^d)>0$，它总存在。按奇偶分组计算 $F$ 得
$$
 G_{d+1}(2b)=2G_d(b),\qquad
 G_{d+1}(2b+1)=G_d(b)+G_d(b+1)-6 .
$$
记 $p_d=G_d(b_d)>0$，$q_d=G_d(b_d-1)\le0$。从 $(b_0,p_0,q_0)=(1,25,0)$ 开始，令 $z=p_d+q_d-6$，取
$$
 (b_{d+1},p_{d+1},q_{d+1})=
 \begin{cases}
  (2b_d-1,z,2q_d)&z>0,\\
  (2b_d,2p_d,z)&z\le0 .
 \end{cases}
$$
由两个恒等式，所有更早的点都非正，包括每两个非正旧点之间插入的奇数点。无需假设 $G_d$ 单调。

区间
$$
 [L_d,H_d]=\left[\frac78-\frac{b_d}{2^{d+1}},\ \frac78-\frac{b_d-1}{2^{d+1}}\right]
$$
逐层嵌套，长度为 $2^{-d-1}$。定义 $L$ 为唯一公共点。它严格位于每个区间内部，否则从某步起某个端点将永远固定。若右端点固定，$p$ 每步至少减六，不可能一直为正。若左端点固定，$p$ 每步加倍，$q$ 每步增加 $p-6$，最终会成为正数，同样矛盾。

因此对所有 $d\ge2$ 有 $7\cdot2^{d-2}-b_d=\lfloor L2^{d+1}\rfloor$。开头给出的三十位小数由 $d=128$ 时的区间确定，此时左端点分母为 $2^{129}$，分子为 $574903003914706116764186660732578768276$。

[第一个正值](../formal/Frankl/PairGridGreedy.lean) · [嵌套区间](../formal/Frankl/PairBinaryLimit.lean) · [严格端点](../formal/Frankl/PairGridStrict.lean) · [取整与小数位](../formal/Frankl/PairLimitDigits.lean)

## 5. 最大失败比例的极限

令 $M_m$ 为 $m=|W|$ 时仍可能失败的含固定两列的内部并的最大数量。它在零和 $2^m$ 之间。只指定空行就给出数量为零的失败例子。只考虑 $A$ 并封闭的 $P_A$ 也有同样的最大值。因为从任意失败例子出发，只保留含固定两列的内部并作为指定行，原来的扩张仍然见证失败，保留的行也已并封闭。

对每个指定行，在一个新标记列上允许两种取值，使行数翻倍。若扩充后的族有证书，它在所有旧标记列上的总权重必须为正，否则空集和所有与旧标记列相交的行组成的族得分为负。把旧检验族与新列的两种取值作直积进行检验，就能得到旧标记列上的证书，矛盾。

故 $M_{m+1}\ge2M_m$，有界序列 $M_m/2^m$ 单调趋于上确界 $R$。比例大于 $R$ 保证完备。对每个 $c<R$，在每个充分大的维数 $m$ 都有比例大于 $c$ 的失败例子。第 4 节的构造给出 $R\ge L$，而 [433/512 判据](pair-433-zh.md)给出另一侧的界。

[归约](../formal/Frankl/PairLimitClass.lean) · [直积](../formal/Frankl/PairLimitProduct.lean) · [最大值的极限](../formal/Frankl/PairLargest.lean) · [独立脚本](check_pair_limit.py) · [运行结果](check_pair_limit.txt)
