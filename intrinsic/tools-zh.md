# 并乘积与熵比较

[English](tools.md) · [应用](proof-zh.md) · [方差修正](variance-zh.md)

本页给出所用前提的证明，依据 Long 的[下降法](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/README.md)、[公共阶数分布](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/README.md)及[协方差论证](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/README.md)。全用自然对数。

## 1. 一个公共的并阶数分布

一次抽样得到同一有限底集上的随机非空并封闭族 $\mathcal A$。记 $\mathcal A\vee\mathcal B$ 为两族各取一行求并所得的所有不同行构成的族，仍然并封闭，且 $\mathcal A\vee\mathcal A=\mathcal A$。记先抽族再在该族内均匀抽行得到的最大边缘频率为 $P$，空底集时置零。独立重复抽族，记 $M_s=\mathbb E\ln|\mathcal A_1\vee\cdots\vee\mathcal A_s|,\ M=M_1$。所有并集非空的有限并封闭族的最大均匀频率下确界记为 $c$，下文独立证明 $c>0$。

存在整数 $s\ge2$ 上的**同一个**概率分布 $\alpha$，满足

$$
 \sum_s s\alpha_s\le 1/c,\qquad
 \sum_s\alpha_s M_s\ge M\quad\text{对任意满足 }P\le c\text{ 的抽样}. \tag{T1}
$$

**不能一致严格下降。** 若 $P\le c$ 且对所有 $s\ge2$ 都有 $M_s\le M-D$，其中 $D>0$，则 $M>0$。先以小概率 $\delta>0$ 把抽样结果替换为 $\{\varnothing\}$，使最大频率严格小于 $c$。设 $K\sim\mathrm{Bin}(s,1-\delta)$，新的差至少为

$$
 D\Pr(K\ge2)-(\delta-\delta^s)M
 \ge (1-\delta^{s-1})[(1-\delta)D-\delta M].
$$

右端用了第一次保留且后面至少一次保留的事件，故小 $\delta$ 保留一致正差。

用长度 $t$ 的列表逼近替换后的分布，所有出现的族都有正概率，各自比例趋于该概率。设无放回抽 $s$ 个位置的并乘积的期望对数规模为 $b_s$。对固定 $s$，有放回出现重复位置的概率至多 $\binom{s}{2}/t$，故 $b_s$ 收敛到替换后的相应均值。当 $s\le t$ 很大时，两种抽样都以一致高概率得到整个支集的并乘积。事实上，各种族的比例在 $t$ 充分大时均不低于某个 $\eta>0$，两种抽样漏掉一种的概率都至多 $(1-\eta)^s$。重复因子不改变乘积，对数规模又有统一上界。故可以固定一个有限列表使 $g=b_1-\max_{2\le s\le t} b_s>0$，且逐点在列表上平均的频率都严格低于 $c$。

为列表位置的每个排列取互不相交的一份底集。对位置 $j$，把各排列中该位置的族作笛卡尔积，得 $P_j$。由对称性，任意 $s$ 个不同位置的并乘积对数规模是 $t! b_s$。置

$$
 Q_I=\bigvee_{j\in I} P_j^{\times a},\quad\varnothing\ne I\subseteq[t].
$$

因相同因子可合并，所有 $Q_I$ 的普通并是并封闭族。单点指标对应的族大小均为 $B=\exp(a\,t! b_1)$，其他指标对应的族大小至多 $B\exp(-a\,t! g)$。两个不同单点指标对应的族之交也有此上界，因为交中的一行与自身取并不变。固定 $t$ 令 $a\to\infty$，总大小为 $(t+o(1))B$，各点频率与列表平均之差一致为 $o(1)$。由于 $b_1>0$，这与 $c$ 的定义矛盾。

**从单个约束到全部。** 给阶数空间加一点 $\infty$ 作紧化。每个函数 $s\mapsto M_s-M$ 连续延拓到该点，因为抽样的支集有限。对任意有限多个满足 $P\le c$ 的抽样，在不交底集上作独立笛卡尔积即可实现其函数的任意非负整数线性组合。最大频率仍不超过 $c$。由上段、有理数缩放及一致逼近，每个凸组合的最大值非负。因此这些函数联合取值的紧凸包与非负正交锥相交，否则严格分离向量必非负，归一化就会得到矛盾的凸组合。故存在满足有限多个约束的分布。每个约束在紧的概率测度空间上弱闭，由有限交性质得一个分布同时满足全部约束。

固定 $0<\tau<c$，以概率 $(c-\tau)/p$ 取最大频率为 $p$ 的确定族，以概率 $\tau$ 取只含顶行的族，其他情形取 $\{\varnothing\}$。这是合法分布，且 $P=c$。取至少两行的族使 $p\to c$，按该族对数规模归一化。并乘积仅在含有确定族且不含顶行单行族时贡献一，其他时候贡献零。故

$$
 1-\tau/c\le\sum_{s<\infty}\alpha_s(1-\tau)^s .
$$

令 $\tau\downarrow0$ 排除无穷处质量。再对 $[1-(1-\tau)^s]/\tau$ 用单调收敛即得均值上界，证毕 (T1)。

**两个推论。** 假设各阶并乘积均至多有 $m$ 行，置 $L=\ln m$。若 $P<c$，令 $r=(1-c)/(1-P)$，以概率 $1-r$ 改取顶行单行族。由 (T1) 有 $rM\le r^2 L$。

对任意 $P$，以概率 $r=c/\max(P,c)$ 保留抽样，否则使用 $\{\varnothing\}$。令 $s\sim\alpha$，$K\mid s\sim\mathrm{Bin}(s,r)$，$B=\Pr(K\ge2)\ge r^2$，$\beta$ 为 $K$ 在 $K\ge2$ 下的条件分布。则

$$
 \sum_{s\ge2}\beta_s(M-M_s)
 \le\frac{1-r-\Pr(K=0)}{B}M\le\frac{1-r}{r^2}M. \tag{T2}
$$

因为 $rM\le\Pr(K=1)M+B\sum\beta_s M_s$。由耦合，当 $r\to1$ 时，$\beta$ 依全变差收敛到 $\alpha$。对同一保留概率，所有抽样可共用这个 $\beta$。

## 2. 固定缺席均值的比较

设 $0\le Z\le1$，均值 $q\in(0,1)$，$Z_i$ 为独立同分布副本。设 $A(t)=-\ln(1-t)$，记二元熵为 $h$，置

$$
 b_s=\max\{s A(q^s)/A(q),h(q^s)/h(q)\}.
$$

对任意整数 $s\ge2$，

$$
 \mathbb E h(Z_1\cdots Z_s)-\mathbb E h(Z)
 \ge h(q^s)-h(q)+(1-b_s)(h(q)-\mathbb E h(Z)). \tag{T3}
$$

按 [Long 的标量引理](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/verification.md)证明。用 $Z/q$ 作密度改变测度，在新测度下置 $T=-\ln Z$，$g(t)=e^t h(e^{-t})$。原来的乘积熵和单项熵分别除以 $q^s$ 和 $q$，便是新测度下 $g(\sum T_i)$ 和 $g(T)$ 的期望。对 $t>0$，

$$
 g'(t)=\sum_{n\ge0}e^{-nt}/(n+1)
$$

由 Hölder 不等式知它对数凸。故 $a\ge0$ 时 $g'(t+a)/g'(t)$ 非减，$y\mapsto g(g^{-1}(y)+a)$ 凸，连续延拓到零。逐个变量对 $g(T_i)$ 用 Jensen 不等式，便将 $Z$ 替换为取值 $0,r$，且取 $r$ 的概率为 $q/r$ 的分布。单项熵不变，乘积熵不增加。这里由凹性有 $g(-\ln r)=\mathbb E h(Z)/q\in[0,g(-\ln q)]$，所以存在这样的 $r\in[q,1]$。

只须证 $(q/r)^s h(r^s)-b_s(q/r)h(r)$ 在 $r=q$ 处最小。它在 $1$ 的值不小于在 $q$ 的值。导数与 $G(r)=b_s r^{s-1}A(r)-s q^{s-1}A(r^s)$ 同号。此处 $G(0)=0,\ G(q)\ge0$，且 $G'$ 与 $b_s H_s(r)-s^2 q^{s-1}$ 同号，$H_s$ 见[方差引理](variance-zh.md)。$H_s$ 的系数在 $s-1$ 次及以下为正，此后严格为负。因此 $H_s'(r)/r^{s-2}$ 递减，$G'$ 的正值集是区间。$G$ 从零开始只能先减、再增、再减，允许空段。它在 $(0,1)$ 内的非负集是包含 $q$ 的区间，故原函数的最小值在端点取得。

当 $1/2\le q\le\rho=(\sqrt5-1)/2$ 时 $b_s\le1$。事实上 $q^s\le1-q$ 且 $s A(q^s)\le s q^{s-2}A(q^2)\le2A(q^2)\le A(q)$，这里用到 $q<2/3$ 和 $(1-q)(1+q)^2\ge1$。

**$c$ 的初始界。** 在 $q=\rho$ 时，(T3) 对 $s=2$ 给出非负差。若原变量的均值 $q\ge\rho$，以独立概率 $1-\rho/q$ 将其置零再应用，得

$$
 \mathbb E h(ZZ')\ge(q/\rho)\mathbb E h(Z).
$$

对两个独立均匀行 $X,Y$，按固定次序用每一行自身的过去预测下一位缺席的概率。两个过去决定并的过去，给出它们只会降低条件熵。最大频率为 $p$ 且 $1-p\ge\rho$ 时，按链式法则得 $H(X\cup Y)\ge (1-p)H(X)/\rho$。并封闭给出 $H(X\cup Y)\le H(X)=\ln m$，故 $c\ge1-\rho$，单行族的 $p=1$。这样重得 [Chase–Lovett 界](https://arxiv.org/abs/2211.11689)，不需要近期预印本的数值前提。取幂集得 $c\le1/2$。
