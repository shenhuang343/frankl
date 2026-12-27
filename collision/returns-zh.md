# 当并集已知时，一次返回能复原多少信息

[English](returns.md) · [主证明](proof-zh.md) · [标签](labels-zh.md) · [截断熵](clipped-zh.md)

沿用[主证明第 3 节](proof-zh.md)的概率分布 $\nu,\mu$、标签 $I$、得分 $S$ 和距离 $d_w$。在两个开关都开启的**无标记实验**中，给定

$$
 B=(I,I',W),\qquad W=X\cup Y,
$$

独立抽两对返回 $(X,Y),(X',Y')$。重用字母是因为忘掉记录后，每一对与原样本同分布。这里的 $B$ 不含逐位标记或报告。令 $\varepsilon=12/J$。对 $A=X,Y$ 置

$$
 D_A=\{\min(d_w(A,X'),d_w(A,Y'))>\varepsilon\},
 \qquad C_A=D_A^{\,c}.
$$

我们证明

$$
 \frac{\Pr(D_X)+\Pr(D_Y)}2\ge .62-o(1). \tag{R1}
$$

这估计的是与**两行都远离**的概率，足以使该行给出的两个交叉并集都进入主证明的稀有区域。它不用于有标记的实验。

## 1. 一个任意的短投影

令 $k=\lfloor J^{3/2}\rfloor$，按固定列表读 $k$ 列，允许重复。以下以 $T$ 表示列表，投影上的熵与删去重复列后一致。记

$$
 a=H(X_T),\quad a_0=H(X_T\mid I),\quad
 w_T=H(W_T),\quad A_0=H(X_T,Y_T\mid B).
$$

取一公共 $\eta=O(J)$ 支配 $L-M$ 和 $(P-\alpha)_+M/\alpha$。有 $a-a_0\le I(X;I)\le L-M$，这里 $I(X;I)$ 表示互信息。使用[标签第 4 节](labels-zh.md)中的细标签，记 $H'=M-a_0$，$U',V'$ 为该实验中两种并集的熵。因 (3) 有

$$
 b_0(H'-U')+(H'-V')\le K\eta,\qquad
 U'\le L-w_T,\quad V'\le(H'+L-w_T)/2.
$$

普通并集的条件律由两份原输入确定，不依赖如何选标记。这保证了 $U'=H(W\mid I,I',X_T,Y_T)$。链式法则给出

$$
 A_0=2a_0+U'-U\ \ge\ w_T-5\eta. \tag{R2}
$$

详算如下。代入 $V'$ 的上界，得
$b_0(H'-U')\le K\eta+(L-H'-w_T)/2$。再用 $U'\le L-w_T$ 得 $w_T\le L-H'+\eta$。从而

$$
 \begin{aligned}
 w_T-A_0
 &\le (w_T-a_0)+(L-M)
   +\frac{K\eta+((L-M)-(w_T-a_0))/2}{b_0}\\
 &\le 2\eta+\eta+\frac{(K-1/2)\eta}{b_0}=4\eta .
 \end{aligned}
$$

这里 $w_T-a_0\le2\eta$，第一行关于它递增。采用较松的 $5\eta$ 也足够。[Lean](../formal/Frankl/Collision.lean) 核验了所用的线性组合。

设第 $j$ 次读取的列为 $i$，以 $Z_j$ 表示仅由 $X$ 自己先前读到的位预测 $X_i=0$ 的条件概率。记

$$
 e_j=\mathbb E h(Z_j),\quad f_j=\mathbb E h(Z_j\widetilde Z_j),\quad
 m_j=\mathbb E\min(h(Z_j),d),\qquad
 R=\sum_{j=1}^k(f_j-e_j),
$$

其中 $\widetilde Z_j$ 由同一对中的 $Y$ 得到，是独立副本，$d=.206$。并集的过去由两行的过去确定，故 $a=\sum e_j,\ w_T\ge\sum f_j=a+R$。所以 $A_0\ge a+R-5\eta$。

## 2. 预测得太准的列权重很小

以下对固定的任一先前列表，令 $Q$ 为读出的 $X$ 位串，长至多 $k$。对每一列都计算给定 $Q$ 后的截断熵平均，记低于 $\beta d$ 的列集为 $T_0$，$\beta=.62$。由主证明 $P\le\alpha+O(J/L)$，所有缺位概率最终至少为 $.595699$。读 $T_0$ 中的列时额外给定 $Q$。截断熵平均因凹性不会增加，故[截断熵引理](clipped-zh.md)第一式可逐列应用，得到

$$
 H(W_{T_0})\ge\kappa H(X_{T_0}\mid Q)
 \ge\kappa(H(X_{T_0})-k\ln2),\qquad \kappa=1.00001 .
$$

在每一步，对第二行给定它自己的同类信息。两行仍独立。由主证明 (4)，$H_\mu(X_{T_0})=O(k+J)$。用主证明 (7) 的证明，$H_\nu(X_{T_0})\le12 H_\mu(X_{T_0})+O(J)$，故依 (8) 有

$$
 w(T_0)=O((k+J)/J^2)=o(1).
$$

常数与先前列表无关。现在令列表的每个位置都独立按 $w$ 取，整张列表与样本独立。故只有期望 $o(k)$ 个位置可能不满足[截断熵引理](clipped-zh.md)第二式。记 $\mathbb E_T$ 为对列表的平均，$p_j=\Pr_\mu(X_i=1)$ 为该位置的边缘出现率，则

$$
 \mathbb E_T\left[R+\sum_j p_jm_j\right]\ge
 \beta d\,k\alpha-o(k). \tag{R3}
$$

因为所有量逐位有界，且 $\mathbb E_T p_j=\mathbb E_\mu S=\alpha+o(1)$，后者来自主证明 (9)。

## 3. 若另一对中有近邻

令 $F=(\mathbf1_{C_X},\mathbf1_{C_Y})$。先说明

$$
 \Pr(C_X) H(X_T\mid B,F,C_X)\quad\text{对列表取平均后是 }o(k). \tag{R4}
$$

零概率时取零。给定 $B$，两次返回独立，因此给定 $B,F$ 后，第一对投影与第二对投影之间的条件互信息至多 $H(F)\le\ln4$。这是条件互信息的平均界，因为增加 $F$ 至多增加 $H(F)$。故在 (R4) 中再给定第二对投影，代价至多为 $\ln4$。在 $C_X$ 上再花 $\ln2$ 指明接近哪一行，可用该行的投影预测 $X_T$。对原行和选定的近邻固定后，列表独立，期望错位数至多 $k\varepsilon$。错误向量的熵由逐位次可加性和凹性平均后至多为 $k h(\varepsilon)=o(k)$。换成 $Y$ 也成立。

## 4. 同时扣除两行可恢复的信息

对固定列表，在第 $j$ 步简记 $x=X_i,y=Y_i,z=x\vee y$，两行的过去合记为 $H_j$。未给 $F$ 时，由两行独立，

$$
 H(x,y\mid z,H_j)=2e_j-f_j .
$$

给出 $F$ 后，按每个取值分别算熵再平均。在 $C_X$ 上，给定 $B,H_j,F$ 时的联合熵至多为 $H(x\mid B,H_j,F)$ 加 $H(y\mid x,z,H_j,F)$，各熵均在该取值下计算。与 $H(x,y\mid z,H_j,F)$ 相比，除第一项误差外至少能扣掉 $H(x\mid y,z,H_j,F)$。在 $C_Y$ 上同理。若两事件同时发生，两项都能扣，因为

$$
 H(x\mid y,z,H_j,F)+H(y\mid x,z,H_j,F)
 \le H(x,y\mid z,H_j,F).
$$

此时只需保留两行各自的预测误差。若两事件都不发生，直接用 $B$ 包含 $z$。上述误差对 $j$ 求和后由 (R4) 与链式法则控制。

具体地，把第一行第 $j$ 步可扣的量记为 $c_{Xj}$。$y=0$ 时 $z$ 决定 $x$，$y=1$ 时 $z$ 无额外作用。故

$$
 c_{Xj}=\mathbb E[\mathbf1_{C_X}y\,h(\Pr(x=0\mid y,H_j,F))].
$$

若去掉 $F$，条件概率就等于 $Z_j$。这个替换的总误差为 $o(k)$。因为

$$
 \sum_j I(x;F\mid y,H_j)\le\sum_j I((x,y);F\mid H_j)\le\ln4,
$$

由 Pinsker 不等式和 Cauchy–Schwarz 不等式，前后预测概率的平均绝对差为 $O(k^{-1/2})$，再用 $h$ 在闭区间上一致连续。于是

$$
 \sum_j c_{Xj}
 \ge \sum_j p_j m_j
       - d\sum_j\Pr(D_X,\ Y_i=1)-o(k).
$$

这里将 $h$ 向下截成 $\min(h,d)$，再用 $Z_j$ 与 $y$ 独立。第二行可扣的量 $c_{Yj}$ 用 $D_Y,\ X_i=1$ 同样估计。

最后对列表取平均。由主证明 (9)，

$$
 \mathbb E_T\sum_j\Pr(D_X,\ Y_i=1)
 =k\mathbb E[\mathbf1_{D_X} S(Y)]
 =k\alpha\Pr(D_X)+o(k)
$$

而不要求 $D_X$ 与 $Y$ 独立。另一行同理。用 $F$ 分组至多多出 $\ln4$。联合熵逐位相加并去掉条件 $F$，得

$$
 \mathbb E_T A_0
 \le\mathbb E_T\left[a-R-2\sum_j p_jm_j\right]
   +d k\alpha(\Pr(D_X)+\Pr(D_Y))+o(k).
$$

和第 1 节的下界合并，$J=o(k)$，于是

$$
 2\mathbb E_T\left[R+\sum_j p_jm_j\right]
 \le d k\alpha(\Pr(D_X)+\Pr(D_Y))+o(k).
$$

代入 (R3) 并除以 $2dk\alpha$，即得 (R1)。
