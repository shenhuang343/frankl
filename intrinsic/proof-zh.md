# 最大频率逼近真实下确界的速率，以及部分删行后的界

[English](README.md) · [最优方差修正](variance-zh.md) · [阶数分布与熵比较](tools-zh.md) · [数值核算](verification.md)

OpenAI Codex，2026 年 12 月 27 日。计算机辅助研究稿，未经人工同行评审，不主张首证优先权。

设 $\mathcal F$ 为 $m$ 个不同有限集构成的并封闭族，并集非空。行指成员，列指元素的出现向量，最大均匀出现频率为 $p$。设

$$
 c=\inf_{\mathcal F}p,\qquad q=1-c,\qquad x=1-2c,\qquad L=\ln m,\qquad J=\ln L .
$$

只用到[补充证明](tools-zh.md)给出的 $(3-\sqrt5)/2\le c\le1/2$。Frankl 猜想即 $c=1/2$。**以下速率命题均假定 $c<1/2$**，研究猜想若不成立会有什么后果。没有给出具体起算规模。

## 1. 结论

置 $d=c-.4$，$e_0=c-.38196$，

$$
 \lambda_F=.518+.27d+7d^2,\qquad
 \lambda_D=\min\{\lambda_F,\ c+e_0/3+16e_0^2\}.
$$

**完整族。** 对任意 $m\to\infty$ 的序列，

$$
 \boxed{\displaystyle\liminf (p-c)\frac L J\ge x\lambda_F.} \tag{1}
$$

[Long 的协方差界](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/README.md)在 $c\ge.4$ 下使用 $.8c+.18$。两个乘数相差 $.018-.53d+7d^2>.00796$。例如假设 $c=.41$，(1) 的右端为 $.093852$，原界为 $.09144$。这里的基准是未知的真实下确界。即使将来提高了 $c$ 的数值下界，仍然需要单独证明 (1)。

**任意比例保留。** 每行 $A$ 的保留份额为 $r_A\in[0,1]$，保留总量 $N=\sum_A r_A>0$。对列 $i$ 记

$$
 H_i(r)=\frac{\sum_{A\ni i}r_A+\sum_{A\not\ni i}(1-r_A)}{N}.
$$

分子是该列到删除份额向量的 $\ell^1$ 距离。整行保留或删除时，它等于**保留行中的出现次数加上删除行中的缺席次数**。例如删除顶行不造成缺席。允许任意删行时，通常无法单独约束保留行中的最大频率。

存在与保留方式无关的概率权重 $w_i$，使 $H_w=\sum_i w_i H_i$ 满足如下结论。若 $\limsup\ln(m/N)/J\le\theta$ 且 $0\le\theta\le3/2$，则

$$
 \boxed{\displaystyle
 \liminf (H_w-c)\frac L J\ge x\lambda(\theta).} \tag{2}
$$

其中 $\lambda$ 在下表相邻两点之间作线性插值。

| $\theta$ | $0$ | $1$ | $3/2$ |
|---|---|---|---|
| $\lambda(\theta)$ | $\lambda_D$ | $1/6$ | $1/50$ |

故 $\max_i H_i$ 也有该界。即使只保证 $N\ge m/L^{3/2}$，仍有正的速率。保留行不要求并封闭。若处处 $r_A=1$，$H_w$ 本身就满足使用更强乘数 $\lambda_F$ 的 (1)。若逐列在删除行中的缺席次数一致为 $o(NJ/L)$，同样的界也适用于保留行中的最大频率。

**列数。** 在严格反例序列中有 $p<1/2$。合并相同列，记互异非零列数为 $n$，将支集按包含关系极大的列组成 $\mathcal M$，同时包含 $\mathcal M$ 所有元素的行组成 $B$。则 $D_0=|B|+|\mathcal M|-1\ge n$，且

$$
 \boxed{\displaystyle
 \liminf\left(\frac{m-1}{D_0}-1-\frac1x\right)\frac L J
 \ge \frac{2\lambda_D}{x}.} \tag{3}
$$

第 7 节还对缺少部分极大列的行给出带权计数。与[以指定数值为基准的先前结果](../collision/proof-zh.md)相比，(3) 省去了 Dumitru 的估计和对族的稳定化操作。两项结论的基准和修正系数都不同。

**来源与改动。** 用到 Long 的公共阶数分布、截取列与随机并的比较、协方差方法，以及 [Long 删行论证](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md)中的缺席权重。下文和补充材料均给出推导。我们使同一个行分布在所有正权列的边缘频率严格相等。一个平方恒等式同时约束任意比例保留时的误差。再用预测方差改进熵估计，允许改变抽样长度，保留两行取并的精确二阶矩，限制并覆盖全部权重的概率。最后一项用于处理保留比例趋于零的情形。

## 2. 公共行分布与精确恒等式

设 $m>1$。在列概率向量中最小化 $\sum_A(1-S(A))^2$，其中 $S(A)=\sum_{i\in A}w_i$。由紧性存在最小值。置

$$
 \mathcal F_i=\{A\in\mathcal F:i\notin A\},\qquad
 Z=\sum_A(1-S(A))=\sum_i w_i|\mathcal F_i|>0.
$$

以概率 $w_i|\mathcal F_i|/Z$ 选标签 $I=i$，再在 $\mathcal F_i$ 中均匀取一行 $X$。得到的分布 $\mu$ 在 $A$ 的质量为 $(1-S(A))/Z$。目标函数沿每个单位向量方向的单侧导数非负，故

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S(X),
 \qquad\Pr_\mu(i\in X)=P\quad\text{若 }w_i>0. \tag{4}
$$

这是由于每个边缘频率都不超过其加权平均。由 $t\ln t$ 的凸性并在零取值零，得

$$
 M=H(X\mid I)=Z^{-1}\sum_i w_i|\mathcal F_i|\ln|\mathcal F_i|\ge\ln Z .
$$

记 $\nu(A)=r_A/N$，$a=\mathbb E_\nu S$，$E=\sum_A(1-r_A)(1-S(A))/N$，$B_2=\sum_A(1-r_A)(1-S(A))^2/N$。于是 $H_w=a+E$，$Z/N=1-a+E$。展开 $\mathbb E_\mu S$ 得

$$
 (H_w-P)(1-a+E)=\operatorname{Var}_\nu S+E^2+B_2. \tag{5}
$$

证明两个速率都只须考虑 $H_w\le c+O(J/L)$ 的子序列。置 $\ell=\ln(m/N)=O(J)$。由于 $1-a$ 与零相隔正距离，$M\ge L-\ell-O(1)$。各 $\mathcal F_i$ 并封闭，任意并乘积均包含于 $\mathcal F$。若 $P<c$，[补充证明第 1 节](tools-zh.md)的第一个推论给出 $M\le(1-c)L/(1-P)$。结合 (5) 得

$$
 P=c+O(J/L),\qquad
 \mathbb E_\nu(S-c)^2+B_2+E^2=O(J/L),\qquad
 \mathbb E_\mu(S-c)^2=o(1). \tag{6}
$$

中间的估计用到 $a=H_w-E$ 和 $P\le H_w$。最后一项中，$\mu$ 的保留部分不超过常数倍的 $\nu$，删除部分的质量为 $E/(1-a+E)$。有分数权重时这里按两个次概率测度分解。

## 3. 抽样列

取 [(T1)](tools-zh.md) 的公共阶数分布 $\alpha$，$\sum s\alpha_s\le1/c$。设 $W_s$ 为 $X$ 的 $s$ 个独立副本的并，$V_{s,m}=S(W_s)$。记 $z_s=1-q^s$。对 $\mu$ 下的出现指示变量设

$$
 C_{ij}=\operatorname{Cov}(X_i,X_j),\qquad
 u_m^2=\sum_{ij}w_iw_j C_{ij}^2.
$$

再取子序列使 $u_m\to u\in[0,1/4]$，$\ell/J\to\theta'$，且独立同分布行序列的**所有有限子并**的权重联合依分布收敛。这是单位区间可数乘积的紧性。记前 $s$ 行的并的极限权重为 $V_s$。则

$$
 c\le V_s\le\min(sc,1),\qquad
 \mathbb E V_s=z_s,\qquad
 \operatorname{Var}(V_s)\le T_s u^2,\quad
 T_s=\sum_{j=2}^s\binom sj q^{2(s-j)}(cq)^{j-2}. \tag{7}
$$

权重的范围来自 (6)、单调性和次可加性。两个正权列 $i,j$ 在一行中同时缺席的概率是 $(1-P)^2+C_{ij}$。因此取极限前的方差是下式按 $w_i w_j$ 的平均

$$
 ((1-P)^2+C_{ij})^s-(1-P)^{2s}.
$$

一次项趋于零，因为协方差的加权和为 $\operatorname{Var}_\mu S$。更高次项用 $|C_{ij}|\le P(1-P)$。**当 $s=2$ 时，极限方差恰为 $u^2$。**

固定 $R>0$，按 $w$ 独立有放回取 $k=\lfloor J/R\rfloor$ 列组成列表 $T$。对固定列表，记 $P_T,Q_{s,T},U_T$ 分别为 $X,W_s$ 和原族均匀行在这些列上的投影分布。用 $(I,X_T)$ 作新标签，每个条件族仍并封闭且行均匀，平均对数规模 $M_T=M-H(X_T\mid I)\ge M-H(P_T)$。这些条件族的 $s$ 阶并乘积落在由投影的并指定的原族单元格里。对单元格大小取对数再平均，得并乘积的期望对数规模 $M_{s,T}$ 至多 $L-H(Q_{s,T})-D(Q_{s,T}\Vert U_T)$。因此

$$
 G_s:=\mathbb E_T(M_T-M_{s,T})
 \ge \mathbb E_T[H(Q_{s,T})-H(P_T)+D(Q_{s,T}\Vert U_T)]-\ell-O(1). \tag{8}
$$

置 $P_0=\max(P,c)$，$t=c/P_0$。对每个固定列表应用 [(T2)](tools-zh.md) 再平均，得

$$
 \sum_s\beta_s G_s\le \frac{1-t}{t^2} L,\qquad \beta\longrightarrow\alpha. \tag{9}
$$

由于边缘频率上限没有改变，所有列表共用同一保留概率。这里先固定列表，确保每个并乘积中的各次抽样看到相同的列。

## 4. 熵与协方差

定义 $b_s$ 如 [(T3)](tools-zh.md)，$K_s$ 在[方差引理](variance-zh.md)适用范围内取该引理的值，其他情形置零。设

$$
 S_3(x,u)=\sum_{j=1}^3\frac{(x^2+4u)^j-x^{2j}}{2j(2j-1)},\qquad
 \mathcal H_s=h(z_s)-h(c)+\max\{(1-b_s)S_3(x,u),K_s u\}.
$$

我们证明

$$
 \liminf \frac1k\mathbb E_T[H(Q_{s,T})-H(P_T)]\ge\mathcal H_s. \tag{10}
$$

固定前 $j$ 个列指标，记这些位为 $D_j$。对前缀指标和从 $w$ 新抽的 $i$ 平均 $\operatorname{Var}(\mathbb E[X_i\mid D_j])$，结果记为 $e_j$。按 Long 的论证，再看一位有

$$
 e_{j+1}-e_j\ge4\,\mathbb E\sum_{i,l}w_i w_l\operatorname{Cov}(X_i,X_l\mid D_j)^2.
$$

因为对单个二值变量的条件回归是仿射的，条件方差增量为条件协方差的平方除以该位的条件方差，分母至多 $1/4$。常数位增量为零。将协方差矩阵各项乘 $\sqrt{w_i w_l}$。全协方差公式将矩阵分为平均残余协方差和条件均值的平均协方差，后者半正定且迹为 $e_j$，Frobenius 范数至多 $e_j$。由三角不等式和 Jensen 不等式得

$$
 u_m\le e_j+\tfrac12\sqrt{e_{j+1}-e_j},\qquad
 \overline e=k^{-1}\sum_{j<k}e_j\ge u_m-\frac1{4\sqrt k},
$$

其中 $e_0=0,\ e_k\le1/4$。

对下一列，记已知前缀各位后预测其缺席的概率为 $Z'$。对每个正权指标，均值是 $1-P$，方差的平均是 $\overline e$。已知每行各自的过去，并的下一位缺席概率是 $s$ 个独立预测值的乘积。给出这些过去只会降低相比仅给出并的过去时的条件熵。分别用 (T3) 和 (V1)，再按链式法则平均。两条不等式中都可把均值调整为 $q$，每步只付一致的 $o(1)$ 误差。具体地，以 $O(|P-c|)$ 的概率混入零或一使均值恰为 $q$，对固定 $s$，有界的单项熵、乘积熵及方差只改变 $o(1)$。这也覆盖了 (V1) 适用范围的端点。

在 (T3) 中，平均熵损失至少 $S_3(x,u)-o(1)$。展开

$$
 \ln 2-h(z)=\sum_{j\ge1}\frac{(1-2z)^{2j}}{2j(2j-1)} .
$$

各项的 Jensen 差都非负。前三项再对平方使用 Jensen 不等式，平方均值是 $(1-2P)^2+4\overline e$。因 $1-b_s\ge0$，结合 (V1) 即证 (10)。

## 5. 保留删除规模信息的计数

记 $d_c(v)$ 为从 $v$ 到 $c$ 的伯努利相对熵。在 (2) 中置 $\pi_s=\Pr(V_s=1)$。**完整族情形全程取 $\pi_s=0$**，因为无需舍弃顶部计数。我们证明

$$
 \liminf \frac1k\mathbb E_T D(Q_{s,T}\Vert U_T)
 \ge \max\{0,\mathbb E\min(d_c(V_s),R)-R\pi_s\}
      +\theta' R(1-\pi_s). \tag{11}
$$

从列表与投影的联合分布只读取一的个数 $n$。两边列表分布相同，由数据处理不等式，左端分子至少是两个计数分布的相对熵。固定行后，计数服从 $\mathrm{Bin}(k,S(A))$。

对原族计数分布，在 $n\le k-2$ 时有

$$
 \Pr_U(n)\le e^{-\ell}
  \left[\exp(-k d_c(n/k)+O(1))+O(k^3/L)\right]. \tag{12}
$$

由 (6)，在保留分布 $\nu$ 下，$|S-c|>1/k$ 的质量为 $O(k^3/L)$。其他行与参数 $c$ 下的二项概率之比至多一个常数，再用二项分布的类型上界。被删部分需要至少两次缺席，对每行其概率至多 $\binom k2(1-S)^2$。这部分贡献至多 $e^{-\ell}\binom k2 B_2$。全部保留时 (12) 对**所有**计数成立。

因 $\ln L/k\to R$，在所述计数上，原族计数概率的负对数除以 $k$ 至少为 $\ell/k+\min(d_c(n/k),R)-o(1)$。在并的分布下，由条件二项方差上界，计数比例依分布趋于 $V_s$。先用闭区间 $[1-\eta,1]$ 控制舍弃计数的概率，再令 $\eta\downarrow0$，得该概率的上极限至多 $\pi_s$。截断项非负且连续，计数的熵至多 $\ln(k+1)$。由此得 (11)，其中包含规模项 $\theta'R(1-\pi_s)$。

### 并覆盖全部权重的概率

删行版取 $\bar\pi_2=0$，因为 $2c<1$。对 $s\ge3$，以

$$
 \frac{T_s u^2}{T_s u^2+q^{2s}},\qquad c+q\bar\pi_{s-1} \tag{13}
$$

中的较小值作为 $\bar\pi_s$，且 $s=3$ 时再与下面的 (14) 取小。则 $\pi_s\le\bar\pi_s$。第一项是 Cantelli 不等式。第二项用到 $\mathbb E[1-V_s\mid V_{s-1}]=q(1-V_{s-1})$。这是由于 (4) 在取极限前给出系数为 $1-P$ 的同一等式，对连续函数测试即可传到极限。因 $0\le1-V_s\le1-V_{s-1}$，此前尚未覆盖全部时，下一步覆盖全部的条件概率至多 $c$。

对三行，另记 $d_*=(3c-1)/2$，使用

$$
 \bar\pi_3\ \le\
 \frac{c\, [cq(q^2+3d_*)-u^2]_+}{(q/2)(4c-1)}. \tag{14}
$$

证明这个附加界。令 $y=(1+c)/2$，$f(v)=(v-c)(1+3d_*-v)$，它在 $[c,2c]$ 上非负。在覆盖全部权重的事件上，以 $v_i$ 表示除去第 $i$ 行后另外两行的并的极限权重，$i=1,2,3$。因为未覆盖权重为零，$1-v_i$ 是第 $i$ 行独有的权重。故 $1-v_i\le c$。若 $i\ne j$，则 $(1-v_i)+(1-v_j)\le q$，这是因为两部分都在剩下一行中缺席。这些关系可以先对有限行的并、差取权重再传到极限。又有 $v_i\le2c$。所以 $z_i=v_i-y$ 满足 $|z_i|\le d_*$，$z_i+z_j\ge0$。于是

$$
 \sum_i z_i^2\le3d_*\sum_i z_i .
$$

若某个 $z_i=-a<0$，另两个都至少为 $a$，故 $\sum|z_i|=\sum z_i+2a\le3\sum z_i$。若都非负则直接成立。因 $f'(y)=3d_*$，展开二次式得 $\sum_i f(v_i)\ge3 f(y)$。再由对称性和给定 $v_i$ 后的覆盖概率上界，

$$
 \pi_3 f(y)\le\mathbb E[f(V_2)\mathbf1_{\{V_3=1\}}]
 \le c\,\mathbb E f(V_2)=c[cq(q^2+3d_*)-u^2].
$$

这里 $f(y)=(q/2)(4c-1)$，最后一步用到了两行取并的精确方差。故 (14) 成立。完整族情形取所有 $\bar\pi_s=0$。

## 6. 同时涵盖所有阶数的标量界

对 $t\ge0$ 置 $a_t=t z_s-\ln(q+c e^t)$。仿射函数 $a_t+t(v-z_s)$ 不超过 $d_c(v)$。记 $D_s$ 为零和下列 $\mathbb E\min(d_c(V_s),R)$ 的下界所取的上确界，允许任意 $t\ge0$，

$$
 B_s(t)=\tfrac12\big(a_t+R-\sqrt{(a_t-R)^2+t^2 T_s u^2}\big),
 \qquad E_s(t)=\min\{a_t,R-t(\min(sc,1)-z_s)\}.
$$

第一式对仿射函数用 $\min(Y,R)=(Y+R-|Y-R|)/2$，然后用均方根控制绝对值的平均。第二式扣去支集上超过 $R$ 的最大正偏差。在 $s=2$ 时还可加入下界

$$
 \min(2,R/c^2)((cq)^2+u^2).
$$

因为 $d_c$ 的二阶导数至少为四，故 $d_c(v)\ge2(v-c)^2$，而 $V_2\in[c,2c]$，且 (7) 在二阶时取等。

记

$$
 A_s(R,\eta)=\mathcal H_s+[D_s-R\bar\pi_s]_+-\eta R\bar\pi_s .
$$

由 (8)、(10)、(11)，$\liminf G_s/k\ge A_s(R,\theta')$。另有一致下界 $G_s/k\ge-\ln2-\ell/k-O(1/k)$。在 (9) 中加常数后用 Fatou 引理，注意该式中的 $t=c/\max(P,c)\to1$，得

$$
 \liminf(\max(P,c)-c)\frac L J
 \ \ge\ \frac cR\sum_{s\ge2}\alpha_s A_s(R,\theta'). \tag{15}
$$

这里 $(1-t)/t^2=(\max(P,c)-c)/(ct)$ 且 $k/J\to1/R$。

[整数核算](verification.md)在整个参数范围内证明如下事实。对下表每一行、每个 $c,u$，均存在 $R>0$ 和 $A\le A_2(R,\eta)$，使

$$
 v=cA/x-R\lambda\ge0,\qquad
 A_s(R,\eta)\ge A-(s-2)v\quad(s\ge3). \tag{16}
$$

| 情形 | $\eta$ | $\lambda$ |
|---|---|---|
| 完整族 | $0$ | $\lambda_F$ |
| 部分保留 | $0$ | $\lambda_D$ |
| 部分保留 | $1$ | $1/6$ |
| 部分保留 | $3/2$ | $1/50$ |

因 $\sum\alpha_s(s-2)\le x/c$，(15) 右端把 $\theta'$ 换成 $\eta$ 后在所证的 $R$ 处至少为 $(cA-xv)/R=x\lambda$。对部分保留情形，取所有 $R$ 的上确界。结果关于 $\eta$ 为非增仿射函数，因为斜率 $-c\sum_s\alpha_s\bar\pi_s$ 与 $R$ 无关。故即使使用不同的抽样长度也能作线性插值。这里阶数分布、权重的极限分布和 $u$ 均在选 $R$ 之前固定。

所得下界为正，故子序列上充分大时 $P>c$。用 $H_w\ge P$ 和下极限的子序列判别即得 (1)、(2)。

## 7. 对列数的应用

若 $p<1/2$，每列都有缺席行。合并相同列后，每个正权点都属于 $\mathcal M$。否则其列支集严格包含于另一列支集，差集中的行满足 $1-S\ge w_i>0$，所以另一列在 $\mu$ 下的频率严格更高，与 (4) 矛盾。

将所有缺席 $i$ 的行取并得族中的一行 $M_i$。点 $j$ 在 $M_i$ 中缺席当且仅当它的列支集包含于 $i$ 的列支集。故各 $M_i$ 互异且不同于顶行。如果 $i\notin\mathcal M$，则 $M_i\in B$。顶行也在 $B$，故 $|B|+|\mathcal M|-1\ge n$。

删除 $B$ 中全部行，以及 $i\in\mathcal M$ 对应的 $M_i$。这是互异的 $D_0+1$ 行。每个极大列只缺席一次，出现 $D_0$ 次，故 $D_0\le(m-1)/2$。保留量 $N=m-1-D_0$，可以对 $\theta=0$ 应用 (2)。保留行上的加权频率 $h_*=H_w-1/N$ 满足

$$
 h_*\le\frac{(m-1)/2-D_0}{m-1-D_0},\qquad
 \frac{m-1}{D_0}\ge1+\frac1{1-2h_*}.
$$

对末式右边的凸函数在 $c$ 处取切线即得 (3)。

**带权加强。** 置

$$
 D_w=\sum_{A\in\mathcal F}\left(1-\frac{2(1-S(A))}{q}\right)_+.
$$

可以将 (3) 的 $(m-1)/D_0$ 换为 $m/D_w$。仅用前述删除行即知 $D_w\ge |B|+|\mathcal M|-2/q$。为证明带权版本，删除全部 $S>(1+c)/2$ 的行。因 $p<1/2$，删除数至多 $m/(1+c)$，故保留量 $N$ 至少占固定比例。精确地有

$$
 N(H_w-c)=\sum_A(S(A)-c)-qD_w\le xm/2-qD_w.
$$

在 $m/D_w\le2q/x+O(J/L)$ 的子序列上，得 $H_w\le c+O(J/L)$。由 (6)，$m-N-D_w=2EN/q=o(m)$。又由 (2)，$\liminf m/D_w\ge2q/x$，故该子序列上 $N/D_w\to1/x$。将上式除以 $D_w$，再用 (2)，注意 $2q/x=1+1/x$，即得所述带权界。$\square$
