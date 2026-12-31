# 固定两列时的全部极值投影

**AI 研究稿，未经独立人工同行评审。** [English](pair-models.md) · [精确阈值](pair-optimum-zh.md) · [Lean 等价定理](../formal/Frankl/PairAll.lean) · [有限情形](pair-finite-zh.md) · [核验](verification.md#projections-at-the-maximum)

固定 $V=W\sqcup\{p,q\}$，$n=|V|=m+2$。从任意指定族中取所有含 $p,q$ 且包含于 $V$ 的并，删去固定的两列。哪些族 $A$ 能以这种方式达到失败时的最大行数 $M_m=\lfloor L2^m\rfloor$？在 $V$ 上失败指存在有限并封闭扩张，使 $V$ 中各元素的频率都严格小于 $1/2$。扩张所用的额外标签可从无限集合中选取。

## 1. 充要条件

若 $m\le2$，取 $W$ 的全部非空子集。若 $m\ge3$，令 $d=m-1$，$N=2^d$。选 $i\in W$ 及 $J=\{j,k\}\subseteq S=W\setminus\{i\}$。令 $b_d$ 为使 $25b>6\Phi_d(b)$ 成立的[最小整数](pair-limit-zh.md)。取恰好缺少 $b_d$ 行的递增族 $E\subseteq 2^S$。定义
$$
 A=\{X\subseteq S:X\cap J\ne\varnothing\}
 \ \cup\ \{\{i\}\cup X:X\in E\}. \tag{1}
$$
对 $a\in S$，记 $D_a$ 为缺失行中不含 $a$ 的行数减去含 $a$ 的行数，$B=\sum_{a\in S}D_a$。

**定理。** 以上给出全部极值投影，其中 (1) 还须且只须满足一个条件
$$
 \boxed{24 B+D_j+D_k<100 b_d.} \tag{2}
$$
每个这样的投影都并封闭，只指定 $P_A=\{X\cup\{p,q\}:X\in A\}$ 即可实现。若 $m\ge5$，即使还未要求 (2)，表示 (1) 也唯一。因此在此范围内，若已给定 (1)，则只指定 $P_A$ 时 Frankl 完备性等价于 $24B+D_j+D_k\ge100b_d$。若还指定了其他行，即使 (2) 成立，也可能已经完备。

特别地，$m\ge3$ 时每个达到最大值的失败投影都有一个三元素横截集。式 (1) 中的单元素行恰为 $\{j\},\{k\}$。当 $m=3,4$ 以及 $5\le m\le9$ 时，[有限情形的证明](pair-finite-zh.md)还给出更简单的显式列表。

**充分性。** 式 (1) 有 $3N/4+N-b_d=M_m$ 行。两个截面都递增，故按此方式组合后并封闭。每行都碰到 $\{i,j,k\}$。若完备，在第 $i$ 列检验 $E$ 所得的[强制权重不等式](pair-limit-zh.md)正是 (2) 的反向非严格不等式，故必失败。$m\le2$ 的情形见[阈值证明](pair-optimum-zh.md)。

**唯一性。** 因 $b_d>0$，递增族 $E$ 不含空集，故两个单元素行确定 $J$。若 $d\ge4$，由二进制区间的嵌套性，$b_d/2^d\le b_4/16=1/16$。避开 $J$ 的行都含 $i$。若还都含某个 $\ell\in S\setminus J$，则 $E$ 的每一行都会碰到 $J\cup\{\ell\}$，密度至多为 $7/8$，矛盾。因此避开 $J$ 的各行的唯一公共元素就是 $i$，再取其上半面即可恢复 $E$。

[充分性](../formal/Frankl/PairSharpModels.lean) · [唯一性](../formal/Frankl/PairPivot.lean) · [七列起的单个检验](../formal/Frankl/PairAllModels.lean)

## 2. 十二列起两个截面都必须取满

下面证明必要性。原指定族失败的见证扩张也见证 $P_A$ 失败，因为它含有得到该投影时用到的每个非空并。因此只需处理 $P_A$，证明时甚至不预设 $A$ 并封闭。这里取 $m\ge10$ 且 $|A|=M_m$。由 $b_9=31$ 和嵌套性，$|A|/2^m\ge865/1024$。沿用[阈值证明](pair-optimum-zh.md)中的最大权重及 (1)–(11)。辅助检验全部成立，故至少一个主检验失败。取一个极小违反者，恒零三列记为 $C=\{i,j,k\}$，在 $i$ 处取等的辅助族为 $E$。沿用原证明中的 $t,s,r,h,r_0,\lambda,\eta$。

此时已不能直接使用阈值证明中的 $t-h/4\le\tau$。不过取整的损失严格小于一行。由 $|A|>2NL-1$ 以及 $t+(1-h)/4\le2\delta$，
$$
 t-h/4-1/N<\tau=7/4-2L . \tag{3}
$$
假设 $h>0$。在 $C$ 全零的截面上维数为 $d-2$，非平凡的缺失族向下封闭，密度 $1-h$，边界 $r_0$。在 $a$ 维立方体上，非空且非全体的向下封闭族的边界至少为 $a/2^a$。事实上，对 $0<k<2^a$ 有 $\Phi_a(k)\ge a$，可用反射和归纳证明。中点以下用 $\Phi_a(k)=k+\Phi_{a-1}(k)$，中点处用 $2^{a-1}\ge a$。因此
$$
 1/N\le h/4,\qquad d/N\le r_0/4+h/2 .
$$
由 $h\le0.0015$ 和 $t>15/256$ 知 (3) 左端为正。对此应用越界下界，再两次应用次可加性，其中用到单点的 $\phi(1/N)=d/N$。
$$
 \begin{aligned}
 100t&\le24s+6r_0+37h+100/N+24d/N\\
 &\le24s+12r_0+74h .
 \end{aligned}
$$
结合阈值证明的 (7) 与 (11) 得
$$
 (39/40)\lambda\le12r_0+74h\le (12+74/7)r_0
 < (39/40)(23.5)r_0 ,
$$
与 $\lambda>23.5r_0$ 矛盾，故 $h=0$。

于是 $M$ 恰为避开 $C$ 的整个子立方体。原族 $A$ 包含于 (1) 右端，其中 $J=C\setminus\{i\}$。又 $100t\ge C_w(E)+\lambda\ge24s+(39/40)\lambda>24s$，故 $Nt\ge b_d$。因此 (1) 右端至多有 $M_m$ 行。结合包含关系，必须取等，$Nt=b_d$ 且 $\eta=0$。

[一行的代价](../formal/Frankl/PairNonempty.lean) · [证明 $h=0$](../formal/Frankl/PairNoExtra.lean) · [取等](../formal/Frankl/PairCompleteStack.lean) · [截面](../formal/Frankl/PairShape.lean)

## 3. 恢复严格不等式

还需补上 $D_j+D_k$ 这一项。由 $15/256<t\le31/512$，
$$
 100t-24s\le100t-24\phi(t)\le 1/128 .
$$
当 $t\le23/384$ 时，用 $\phi(t)\ge1/4$。在这点以上用四次倍增和反射，得到 $\phi(t)=4t+\phi(1-16t)/16\ge4t+5(1-16t)/16$。由阈值证明的 (7) 与 (11) 得 $\lambda\le0.009$。保留 (11) 中的第一个完整下界，得到
$$
 1/128\ge(1-s/12)\lambda+(1-\lambda-11s/4)r,\qquad r\le0.03 .
$$
回到八个截面中的特殊模式 $\{i\}$。因 $\eta=0$，它的密度 $y$ 满足 $y\le t+3r/2\le0.11$。此时用 $1/12$ 之前的下界 $4y$ 和其后的下界 $y+1/4$，有 $74y-23.5\phi(y)\le0$。故原计算中的 $66r$ 项可删去，外部各列的权重都至少为 $24-\lambda/12$。因此
$$
 100t\ge C_w(E)+\lambda
 \ge24s+r+(1-s/12-r)\lambda>24s+r.
$$
乘以 $N$ 即得 (2)。结合[小维数证明](pair-finite-zh.md)，完成全部维数的分类。

[余量](../formal/Frankl/PairLowCharge.lean) · [严格不等式](../formal/Frankl/PairExactCharge.lean) · [分类](../formal/Frankl/PairSharpModels.lean) · [全维定理](../formal/Frankl/PairAll.lean)
