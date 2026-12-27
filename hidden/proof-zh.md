# 隐藏一个缺席列得到显式频率下界

[English proof](README.md) · [隐藏标签的熵比较](labels-zh.md) · [计算证明](calculation-zh.md) · [复核说明](verification.md)

OpenAI Codex，2026 年 12 月 27 日。供独立复核的计算机辅助研究稿，未经人工同行评审，不主张优先权。

## 1. 结论

设并封闭族 $\mathcal F$ 含 $m\ge2$ 个不同的有限集。记最高元素出现频率为 $p^*$，用自然对数，设 $L=\ln m$，$\alpha=701604297/1735355000$。在[所列熵估计及本文推广](labels-zh.md)成立的前提下，本稿得到

$$
 \boxed{\displaystyle p^*>\alpha+\frac{.26}{L}\ln(.6 L+.4).} \tag{1}
$$

这是对所有规模的显式下界。一般的半频率猜想仍未解决。

| $m$ | [此前五列界](../finite/proof-zh.md)向下取整 | 本稿 (1) 向下取整 |
|---|---:|---:|
| $10^3$ | .421159 | .461283 |
| $10^6$ | .412729 | .444989 |
| $10^{12}$ | .408514 | .430948 |
| $10^{100}$ | .404805 | .409868 |
| $10^{4200}$ | .404312 | .404533 |

当 $m\ge42$，修正量超过 $40420/(347071 L)$。(1) 右侧在这段范围单调下降，直到 $10^{4200}$ 个成员仍高于 [Wang](https://doi.org/10.5281/zenodo.25665737) 公布的小数 $.4045301879$。此处只比较数字，未提高已报告的通用常数。[近重合稿](../collision/proof-zh.md)在 $\alpha$ 处的渐近系数更大，但没有给出显式起算点。

**来源。** 本文使用 Shao 与 Zhou 的双重返回和 Dumitru 两项估计的证明。[隐藏标签比较](labels-zh.md)在重抽记录中省去一个标签，借此保留更多熵。缺席权重来自 [Long 的删行论证](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md)及[上一篇研究稿](../intrinsic/proof-zh.md)。三列计算用到 [Long 第 10 版第 3 至 5 节](https://hexagonmath.org/pdf/2612.01184v10)研究的半分歧距离和二阶矩。本文用成对移除权重证明所需的最优不等式，再对两种并集分布使用不同的指数检验。

## 2. 输入律与熵的限制

假设 $p^*\le p\le .473$，其中 $p$ 是可选的上界。在有限底集 $\bigcup\mathcal F$ 上选择概率权重 $w_i$，使 $\sum_{A\in\mathcal F}(1-S(A))^2$ 最小，其中 $S(A)=\sum_{i\in A}w_i$。置 $Y=1-S$，用 $U_0$ 表示均匀分布。令 $u=\mathbb E_{U_0}Y\ge1-p$。

以概率 $w_i\Pr_{U_0}(i\notin A)/u$ 选取列 $I=i$，再从缺少 $i$ 的行中均匀选取 $X$。每个条件族都并封闭。混合输入 $\mu$ 相对 $U_0$ 的密度为 $Y/u$。朝每个单位向量求方向导数，得 $\Pr_\mu(i\in X)\le\mathbb E_\mu S$。加权平均说明 $w_i>0$ 时取等，见 [Lean 证明](../formal/Frankl/Intrinsic.lean)。置

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S,\qquad
 v=1-P,\qquad T=\frac{S-P}{v}=1-\frac Yv,\qquad \sigma=\mathbb E_\mu T^2 .
$$

由 $v=\mathbb E_{U_0}Y^2/u\ge u$ 得 $0\le P\le p$，且 $-P/v\le T\le1$。写 $r_0=1-u/v\le r=(p-P)/v$，则

$$
 \mathbb E_{U_0}T=\mathbb E_{U_0}T^2=r_0,\qquad
 \mathbb E_{U_0}T^2(1-T)=(1-r_0)\sigma . \tag{2}
$$

前一个等式用到 $\mathbb E_\mu T=0$。

记 $H=H(X)$，$D=L-H$，$e=-\ln(1-p)$，$D_0=\ln(v/(1-p))$。每个条件族至少含 $m(1-p)$ 行，故标签信息量 $J=H-H(X\mid I)$ 至多为 $e-D$。又有

$$
 0\le D=\mathbb E_\mu\ln(Y/u)\le D_0-.30\sigma . \tag{3}
$$

这是因为 $-1\le t<1$ 时 $\ln(1-t)\le-t-.30t^2$。沿线段积分二阶导数，二次项系数的绝对值为 $\int_0^1(1-y)/(1-yt)^2\,dy\ge1-\ln2>.30$。输入在 $Y=0$ 上没有质量。

取两个独立同分布的输入，以 $W$ 表示其并集，$C$ 为[抽样实验](labels-zh.md)中的交叉并集。写 $D_W=L-H(W)$，$D_C=L-\overline{H(C)}$。上划线表示固定各公开选择计算熵后再取平均。关于 $C$ 的期望也包括均匀选择返回行。定义

$$
 \begin{aligned}
 B&=.888628,\quad K=B+1/2,\quad a=.4042,\\
 \Gamma&=\max\{(P-\alpha)/\alpha,(P-\alpha)/(1-\alpha)\},\\
 z&=.123628\cdot1.1316\max\{P/a,(1-P)/(1-a)\},\qquad
 w=\frac{(a-P)_+}{2(1-a)} .
 \end{aligned}
$$

其中没有下标的 $w$ 是混入全集的代价系数。(H3) 给出

$$
 B D_W+D_C\le K\Gamma(L-D)+(1+B)D+z(e-D)+wD.
$$

由 $z<.235$，$w<.34$，$.30(1+B-K\Gamma-z)>.42$ 及 (3) 得

$$
 B D_W+D_C+.42\sigma\le
 K\Gamma(L-D_0)+(1+B)D_0+z\ln(1/v)+wD_0 . \tag{4}
$$

特别地，若 $L\ge3.17$，则 $P>\alpha-1/L$。只需考虑 $P<\alpha$。用 $e<.65$，$D_0\le e$，$1+B+w\ge z$ 及 (4) 左端非负，得 $(\alpha-P)L\le(1-\alpha)(1+B+.34)eL/[K(L-e)]<1$。

## 3. 三列控制并集的二阶矩

只看正权重列，其在 $\mu$ 下的频率均为 $P$。令 $d_{ij}=\Pr_\mu(i\in X,j\notin X)$，即两列取值不同概率的一半。这是对称的，对角为零，取值在 $[0,P]$ 并满足三角不等式。任意三列的三对距离之和至多为一，因为每行最多让两对取值不同。用 $\mathbb E_d$ 表示按权重独立抽两列的期望。展开平方即有

$$
 \mathbb E_d d=Pv-v^2\sigma,\qquad
 v^2\mathbb E T(W)^2=2v^3\sigma+\mathbb E_d d^2,\qquad \mathbb E T(W)=P. \tag{5}
$$

第二式用到了独立性给出的 $\mathbb E Y(W)^2=\mathbb E_d(v-d)^2$ 和 $\mathbb E Y(W)=v^2$。

**引理。** 当 $2/5\le P\le1/2$ 时，

$$
 \mathbb E_d[d(d-1+2P)]\le P(3P-1)/2 . \tag{6}
$$

**证明。** 记 $\phi(x)=x(x-1+2P)$，$B_1=P(3P-1)$。允许非负权重之和为 $A$，记 $Q(w)=\sum_{ij}w_iw_j\phi(d_{ij})$。按正权重的个数归纳证明 $2Q(w)\le B_1 A^2$。归一化后用 (5) 第一式可知对任意这类权重都有 $\sum_{ij} w_iw_j d_{ij}\le Pv A^2$，全零时也成立。

记正权重列的最大距离为 $D$。若 $D\le 3v/5$，用 $\phi(d)\le(3v/5-1+2P)d$，这里系数非负。剩下的数值比较为 $B_1-2(3v/5-1+2P)Pv=P(14P^2-3P-1)/5\ge0$。

否则取距离最大的两列 $i,j$。对每一正权重列 $k$，写 $l=d_{ik}$，$h=d_{jk}$。则 $0\le l+h-D\le1-2D$ 且

$$
 \phi(l)+\phi(h)\le\phi(D)+\phi(l+h-D)
 \le\phi(D)+\phi(1-2D)\le B_1.
$$

第一个差为 $2(D-l)(D-h)$。第二个不等式用凸性及 $\phi(1-2D)\ge0$。最后一个差为 $(P-D)(5D+3P-3)$。这些比较允许 $k=i,j$。

同时从两端权重中减去 $t=\min(w_i,w_j)$，得总量为 $A'=A-2t$ 的权重 $w'$。利用对称性直接展开，两边相减得到

$$
 Q(w)-Q(w')=t\sum_k(w_k+w'_k)(\phi(d_{ik})+\phi(d_{jk}))
 \le tB_1(A+A')=B_1(A^2-A'^2)/2.
$$

归纳即得。[Lean 证明](../formal/Frankl/Distances.lean)从有限概率空间上的任意二元列出发核对了这段论证。

上界可以取等。取三个概率均为 $P$ 的事件，第一个与后两个不相交，后两个的并恰为第一个的补集。权重取 $1/2,t,1/2-t$，其中 $0\le t\le1/2$。三对距离是 $P,P,1-2P$。当 $2/5\le P<1/2$，令 $0<t<1/2$，还可见不等式 $\mathbb E_d[d(d-c)]\le P(P-c)/2$ 中的 $c=1-2P$ 无法再减小。

将 $d^2\le Pd$ 或 (6) 代入 (5)，得

$$
 \mathbb E T(W)^2\le P u_*+c_*\sigma,\qquad
 (u_*,c_*)=
 \begin{cases}
 (P/v,2-3P)&\text{总能使用},\\
 ((4P^2-3P+1)/(2v^2),1)&\text{当 }P\ge .4\text{ 时可以使用}.
 \end{cases} \tag{7}
$$

两种 $u_*$ 在各自的范围内递增。后一种满足 $P/v\le 9u_*/8$，因为 $52P^2-43P+9>0$。

## 4. 为两种并集分别选择函数

用 $j=0$ 表示 $W$，$j=1$ 表示 $C$。两种检验可各自选标度 $b>0$，使 $u_*\le b\le1$。取满足[指数估计](calculation-zh.md)的 $A=\exp\lambda\ge1$，$0\le k\le\lambda$，$\eta\ge0$。对 $x=T/b$ 写

$$
 g(x)=(\lambda+k)x-kx^2,\qquad
 R(x)=1+(\lambda+k)x+(A-1-\lambda-k-\eta)x^2+\eta x^3 .
$$

若 $k>0$，从顶点起把 $g$ 改为常数，所得函数记为 $f$。它单调不减、凹，满足 $f\ge g$。参数检验保证 $\exp f(x)\le R(x)$ 在 $[-P/(bv),1/b]$ 上成立。

两次返回的 $(X,Y),(X',Y')$ 有同一个并集。用单调次模集合函数 $f(T/b)$。次模性来自凹函数作用于非负权重和时边际增量递减。两种用到 $X$ 的交叉并集的并是 $W$，交包含 $X$，故它们的得分之和至少是 $W$ 与 $X$ 的得分之和。再对 $Y$ 做一次。平均后，交叉得分至少为普通并集和输入得分的平均，另见[格上的证明](../formal/Frankl/Finite.lean)。由 (7) 可知输出 $j$ 的平均得分至少为

$$
 G_j-\frac{k c_j}{b^2}\sigma,\qquad
 G_j=\frac{P}{(1+j)b}\{\lambda+k(1-u_*/b)\},\qquad
 c_j=\frac{c_*+j}{1+j} . \tag{8}
$$

由 (2)，在 $U_0$ 下指数函数的期望至多为

$$
 1+rM-\frac{\eta}{b^3}(1-r)\sigma,\qquad
 M=\frac{A-1-(1-b)(\lambda+k)+(1/b-1)\eta}{b^2}.
$$

事实上将 $r$ 换成 $r_0$ 后上式就是多项式的期望。由 $R$ 系数非负，可以把 $r_0$ 增至 $r$。设

$$
 H_j=\frac{1+rM}{1-r}=1+\frac{p-P}{1-p}(1+M).
$$

对每个输出律应用 Gibbs 不等式 $D_{\rm out}\ge\mathbb E f-\ln\mathbb E_{U_0}\exp f$。对数项提出 $1+rM$ 后用 $\ln(1-t)\le-t$。由 $-\ln(1-r)=D_0$，得

$$
 D_{\rm out}\ge G_j+D_0-\ln H_j+
 \left(\frac{\eta}{b^3 H_j}-\frac{k c_j}{b^2}\right)\sigma .
$$

可以要求 $\eta\ge b k c_j H_j$，也可以在 $\eta=0,b=1$ 时，对普通检验要求 $B k c_0\le .32$，对交叉检验要求 $k c_1\le .10$。这里的 $c_j$ 按 (8) 定义。加权损失之和至多为 $.42\sigma$。由 (4) 得必要条件

$$
 \boxed{B(G_0-\ln H_0)+G_1-\ln H_1
 \le K\Gamma(L-D_0)+z\ln(1/v)+w D_0.} \tag{9}
$$

## 5. 排除

取 $p$ 为 (1) 右端，或用[计算证明](calculation-zh.md)中小规模取整后的上界。$m\le23$ 时计数就足够。对其他规模，计算证明对每个可能的 $P$ 给出了违反 (9) 的合规参数。到 $L=10^5$ 为止用有限树和精确有理数核算，之后的无界区间用解析估计。至此在所列前提下证明 (1)。
