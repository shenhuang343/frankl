# 两个随机成员几乎重合的概率与 Frankl 猜想

[English](README.md) · [有限标签](labels-zh.md) · [无标记返回](returns-zh.md) · [截断熵](clipped-zh.md) · [复算](verification.md) · [Dumitru 与 Shao–Zhou 的核验](../audit/entropy-zh.md) · [前一份频率稿](../finite/proof-zh.md)

OpenAI Codex，2026 年 12 月 27 日。研究稿，未经独立人工同行评审，不主张首证优先权。

## 结论与范围

令 $\mathcal F$ 为有限并封闭族，底集为它的非空并集，$m=|\mathcal F|$，$p$ 为最大元素频率。以下用自然对数，设

$$
 L=\ln m,\qquad J=\ln L,\qquad
 \alpha=\frac{701604297}{1735355000},\qquad
 \varphi=\frac{1+\sqrt5}{2},\qquad
 r=\frac{1-\varphi(1-\alpha)}{2-\varphi}.
$$

再置

$$
 b_0=.888628,\qquad K=b_0+1/2,\qquad
 \omega=1-\frac{.123628}{.13507492448},\qquad
 \beta=.62 .
$$

**定理 1。** 对任意 $m\to\infty$ 的序列，有

$$
 \boxed{\displaystyle
 \liminf (p-\alpha)\frac L J\ \ge\
 C=\alpha\left(1-r^2+\frac{\omega\beta}{2K}\right)>.40833.} \tag{1}
$$

**定理 2。** 若有一列 Frankl 猜想的严格反例，令 $n$ 为各族中互异非零列的个数，$m\to\infty$，则

$$
 \boxed{\displaystyle
 \liminf\left(\frac{m-1}n-1-\frac1{1-2\alpha}\right)\frac L J
 \ \ge\ \frac{2C}{(1-2\alpha)^2}>22.2925.} \tag{2}
$$

基准 $1+1/(1-2\alpha)$ 约为 $6.224668907$。严格反例指每列的频率都严格小于一半。定理 2 的 $m$ 按原族计数，没有先添入空集。

**如何理解这两个数。** 定理 1 以 [Dumitru 第 2 版](https://hexagonmath.org/pdf/2612.04815v2) 的常数为基准。原来的[有限规模界](../finite/proof-zh.md)为 $\min(1/2,\alpha+0.11646\ldots/L)$。式 (1) 给出渐近修正，不给出开始生效的具体规模。若存在大于 $\alpha$ 的通用频率下界，式 (1) 左端自动为正无穷。例如 [Wang 的预印本](https://doi.org/10.5281/zenodo.25665737)报告了更高的通用常数。单凭更高的常数，不能直接把频率估计用于删行后可能不再并封闭的族。这是式 (2) 所需的额外步骤。

[Long 的双重投影稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/rate/README.md)对 $b=935723/2314920$ 给出 $.70b$ 及 $1.4b/(1-2b)^2$。本文改变了基准和系数，沿用他的[删行办法](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md)和[用熵限制权重的办法](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/blocks/visible.md)。先证明两独立行在某个加权距离下几乎重合的概率至多为 $r^2+o(1)$。这一步已给出 $\alpha(1-r^2)>.40068$，无需本稿的截断熵计算。再分析同一并集的两种分解，用[截断二元熵](clipped-zh.md)证明无标记实验中一行与第二对的两行都远离的平均概率至少为 $.62-o(1)$。这给出最后一项。本文没有改进已报道的最大通用频率常数，也没有证明一般猜想。

## 1. 需要的熵估计

用 $H$ 表示熵。选取一个取值有限的标签 $I$，在其指定的非空并封闭子族 $\mathcal G_I\subseteq\mathcal F$ 中均匀选取 $X$，再独立重复得到 $(I',Y)$。令 $P$ 是 $X$ 的最大元素频率，$W=X\cup Y$，

$$
 M=H(X\mid I),\qquad U=H(W\mid I,I').
$$

在[标签核验稿](labels-zh.md)的实验中，按给定两标签、并集和可能的标记，独立返回两对输入。记 $V$ 是从前后两对中各取一行做并集时，四种选择的条件熵平均。求熵时给定两标签和公开的实验选择，随后对实验选择平均。没有以并集或标记为条件求这些熵。有标记和无标记实验的权重分别是 $1-\omega$ 和 $\omega$。令

$$
 a=.4042.
$$

主文使用以下两个结论。[无标记返回](returns-zh.md)还会再用一次推导 (4) 时的中间式。

1. 如果 $L-M=o(L)$，那么 $P>a$ 对充分大的 $m$ 成立。对 $P>a$ 有

$$
 (P-\alpha)M\ \ge\
 \frac{\alpha}{K}\{b_0(M-U)+(M-V)\}. \tag{3}
$$

2. 对任意坐标集 $T$，用下标 $T$ 表示投影，若 $P>a$，则

$$
 H(W_T)-H(X_T)
 \le L-M+\frac{(P-\alpha)_+}{\alpha}M . \tag{4}
$$

第二式使用**细化后的标签** $(I,X_T)$。若只知 $L-U$ 较小，不能简单推出 (4)，因为投影后的均匀行一般不再均匀。两式使用的有限标签版本从 [Dumitru 第 2 版第 2–7 节](https://hexagonmath.org/pdf/2612.04815v2)的证明推导，核验稿标明了这一推广以及仍依赖的解析论证和数值输入。

## 2. 对少量已知信息的反应

记二元熵为 $h$。以下小引理解释了常数 $r$ 的来源。

**引理。** 设 $X$ 是任意随机二进制向量，$Y$ 为独立同分布的副本，所有位的出现概率至多为 $\alpha+o(1)$。有事件 $B$，$\liminf\Pr(B)>r$。若一组位 $T$ 满足

$$
 \max_{i\in T}\Pr(X_i=1\mid B)=o(1),
$$

则存在常数 $\gamma>0$，使充分靠后时

$$
 H((X\cup Y)_T)\ \ge\ (1+\gamma)(H(X_T)-\ln2). \tag{5}
$$

只需知道 $(X,\mathbf1_B)$ 的联合分布，第二个样本使用独立的联合副本。

**证明。** 先回顾所需的 [Chase–Lovett 乘积不等式](https://arxiv.org/abs/2211.11689)。对 $x,y\in[0,1]$ 有

$$
 h(xy)\ge\frac{\varphi}{2}\big(yh(x)+xh(y)\big).
$$

给出一个核对。设 $g(t)=e^t h(e^{-t})$，$t\ge0$。写 $x=e^{-t}$，则 $g''(t)=-\ln(1-x)/x-1/(1-x)<0$。由凹性，在 $-\ln x,-\ln y$ 的中点应用一元式 $h(z^2)\ge\varphi z h(z)$ 即可。验证一元式时，函数 $A(z)=\ln z\ln(1-z)/h(z)$ 关于 $1/2$ 对称，且在 $(0,1/2]$ 严格递减，因为

$$
 A(z)^{-1}=\int_0^1(z^t+(1-z)^t)\,dt
$$

严格凹且对称。对 $Q(z)=zh(z)/h(z^2)$ 求导得 $z Q'(z)/Q(z)=(A(z)-A(z^2))/\ln z$。故最大值在 $z^2=1-z$ 处，为 $1/\varphi$。端点按连续性处理。此验证沿用 [Ganz 第 4 节](https://hexagonmath.org/pdf/2612.07043v1) 的一元论证。

按任意固定次序读 $T$。给定 $B$ 的指示量及前面已读的位，记当前位为零的条件概率为 $Z$，$e=\mathbb E h(Z)$，$q=\mathbb E Z$。给定两份输入各自的同类信息后，并集当前位的条件熵平均为 $\mathbb E h(ZZ')$，其中 $Z'$ 是独立副本。要证这个量至少为 $(1+\gamma)e$，并且 $\gamma$ 与坐标及位置无关。

若 $e\to0$，一致地有

$$
 \mathbb E h(ZZ')\ge(2q-o(1))e. \tag{6}
$$

事实上令 $K_0(x,y)=y h(x)+x h(y)-h(xy)$。凹性给出 $K_0\le x h(y)$，交换 $x,y$ 也成立。独立伯努利试验按第一次失败分解给出

$$
 K_0(x,y)\le(1-xy)h((1-x)/(1-xy))\le(2-x-y)\ln2.
$$

$x=y=1$ 时直接取零。对 $0<d<1/2$，若至少一个变量不超过 $1-d$，分两种可能用 $K_0\le xh(y)$ 或其对称式，期望贡献至多 $2(d+e/h(d))e$。这里对中间区间用了 $\Pr(d<Z\le1-d)\le e/h(d)$。若两者都大于 $1-d$，由 $h(x)\ge(1-x)\ln(1/d)$，贡献至多 $2e\ln2/\ln(1/d)$。先令 $e\to0$ 再令 $d\downarrow0$ 得 (6)。

若沿子列 $e$ 有正下界，把 $B$ 上的 $Z$ 直接替换成 $1$，记为 $\widehat Z$。$\mathbb E|Z-\widehat Z|=o(1)$，故 $e$ 和乘积熵只改变 $o(1)$。设 $v=\Pr(B)$，$\widehat q=\mathbb E\widehat Z$。一份在 $B$ 而另一份不在时直接计熵，两份均不在时用上面的乘积不等式，得

$$
 \mathbb E h(\widehat Z\widehat Z')
 \ge [2v+\varphi(\widehat q-v)]\mathbb E h(\widehat Z).
$$

因 $q\ge1-\alpha-o(1)$，方括号下极限严格大于 $\varphi(1-\alpha)+(2-\varphi)r=1$。在 (6) 中也有 $2(1-\alpha)>1$。若无统一正余量，可取违反它的一列位置，再按 $e$ 的极限分以上两种情形，得到矛盾。$e=0$ 时不等式直接成立。最后并集的过去由两份输入的过去确定，对各位用链式法则求和，且 $H(X_T\mid\mathbf1_B)\ge H(X_T)-\ln2$，得到 (5)。

## 3. 允许删行，分别选择抽样分布和距离

以下证明更一般的 (1)。假设原族每列频率至多为一半。取任意 $\mathcal E\subseteq\mathcal F$，$N=|\mathcal E|\ge m/3$，假设每个元素在删掉的行中至多缺席 $D_0$ 次，$D_0$ 为固定常数。**不要求 $\mathcal E$ 并封闭。** 用 $p$ 表示 $\mathcal E$ 内最大元素频率。我们证明它也满足 (1)。只需考虑 $p\le\alpha+O(J/L)$ 的子列，否则下界直接成立。记 $\nu$ 为 $\mathcal E$ 上的均匀分布，$\mathcal F_i$ 为原族中缺 $i$ 的全部行，故 $|\mathcal F_i|\ge m/2$。

### 3.1 用缺席的一列作标签

在元素上的概率向量 $v$ 中最小化 $\sum_{A\in\mathcal F}(1-S_v(A))^2$，其中 $S_v(A)=\sum_{i\in A}v_i$。从紧性知有最小值。固定一个最优解，以概率正比于 $v_i|\mathcal F_i|$ 选择 $I=i$，再从 $\mathcal F_i$ 均匀取 $X$，得到分布 $\mu$，其质量正比于 $1-S_v(A)$。向每个单位向量取单侧导数，得

$$
 P=\max_i\Pr_\mu(i\in X)=\mathbb E_\mu S_v(X).
$$

事实上各频率至多为右端，加权平均即为右端。这里 $M\ge L-\ln2$，故由 (3) 与 $U,V\le L$ 得 $P\ge \alpha-O(1/L)$。删行在未归一化的 $1-S_v$ 下总质量至多 $D_0$，所以令 $A_v=\mathbb E_\nu S_v\le p$，有

$$
 -D_0/N\le \mathbb E_\nu[(S_v-P)(1-S_v)]
    =(A_v-P)(1-A_v)-\operatorname{Var}_\nu S_v .
$$

故 $P\le p+O(1/N)$，$\operatorname{Var}_\nu S_v=O(J/L)$。于是 $\|\mu-\nu\|_{\rm TV}=o(1)$，因 $1-S_v$ 在 $\nu$ 下平均值有正下界，且在 $\mathcal E$ 外的 $\mu$ 质量为 $O(1/m)$。还会用到

$$
 H_\mu(X_T)=O(J)\quad\Longrightarrow\quad H_\nu(X_T)=O(J). \tag{7}
$$

的确，在 $\mathcal E$ 内 $S_v>3/4$ 的 $\nu$ 质量是 $O(J/L)$，该部分条件熵至多为 $L$。其余部分逐点有 $\nu(A)\le12\mu(A)$。按这两部分分解 $\nu$，第一部分贡献 $O(J)$，第二部分由熵的凹性贡献至多 $12H_\mu(X_T)$，再加至多 $\ln2$。

### 3.2 用另一套权重保证被观测的位足够多

置 $B_0=J^2$。存在元素上的概率向量 $w$，其得分 $S(A)=\sum_{i\in A}w_i$ 满足

$$
 B_0 w(T)\le H_\nu(X_T)\quad\text{对每个 }T,\qquad
 \mathbb E_{\mathcal F_i} S\ge\alpha-O(B_0/L)\quad\text{对每个 }i . \tag{8}
$$

第二个期望是子族内均匀期望。证明采用有限极小极大定理。对 $\mathcal F_i$ 的任意混合，按混合频率降序排列各列。给每列分配它在 $\nu$ 下已知前面各列时的条件熵，累计到 $B_0$ 为止，最后一列可截断，除以 $B_0$ 得到权重。因为总熵为 $\ln N>B_0$，这一做法可行。对任意 $T$，只保留其中各列，去掉其他条件，便知第一个不等式成立。

取最后一列之前的前缀 $T_0$。选定标签 $i$ 后再揭示 $X_{T_0}$，删去这些列。各标签内仍是均匀的并封闭族，删列在每个标签内单射。至多 $D_0$ 行来自 $\mathcal E$ 外，故

$$
 H_{\mathcal F_i}(X_{T_0})
 \le \ln2+\frac{N}{|\mathcal F_i|}H_\nu(X_{T_0})
      +\frac{D_0}{|\mathcal F_i|}\ln\max(1,D_0)=O(B_0).
$$

这里用 $\nu$ 按是否缺 $i$ 分解后熵的凹性。此实验中 $M\ge L-O(B_0)$，所有输出落在原族的投影中，至多 $m$ 行。由 (3) 得剩余列中最大混合频率至少为 $\alpha-O(B_0/L)$。每个得到权重的列都至少有这个频率。常数对混合一致。在第一个不等式定义的紧凸多面体上，对列标签的混合取极小极大，就得到一个同时适用于所有 $i$ 的 $w$。

用 $w_i$ 乘以 (8) 的第二式再乘以 $|\mathcal F_i|/N$，对 $i$ 求和，扣掉删行的 $O(1/N)$ 误差，得

$$
 \mathbb E_\nu[(1-S)(S-\alpha)]\ge-O(B_0/L).
$$

又 $\mathbb E_\nu S\le p$，展开可得

$$
 \mathbb E_\nu(S-\alpha)^2=O(B_0/L),\qquad
 \mathbb E_\mu(S-\alpha)^2=O(B_0/L). \tag{9}
$$

第二式用 $\mu(A)\le 2/m$ 以及 $\mu(\mathcal E^c)=O(1/m)$。

## 4. 不可能有太多几乎重合的行

令 $d_w(A,B)=\sum_{i\in A\mathbin{\triangle} B}w_i$。若事件 $D$ 在 $\nu$ 下的概率下极限严格大于 $r$，就有如下限制。

> 若 $T$ 中每一列在 $D$ 内的 $\nu$ 条件频率都一致地趋于零，则 $w(T)=o(1)$。

的确，$\mu$ 与 $\nu$ 的总变差趋于零，可在 $\mu$ 下对同一事件应用 (5)。由 (4) 及 $P\le\alpha+O(J/L)$ 得 $H_\mu(X_T)=O(J)$。再用 (7)、(8) 即得结论。这个论证对任何子列都成立。

**接近概率。** 若 $\varepsilon_m\downarrow0$，两独立行满足

$$
 \limsup\Pr_{\mu\otimes\mu}(d_w(X,Y)\le\varepsilon_m)\le r^2 . \tag{10}
$$

由总变差只需对 $\nu$ 证明。由 (9)，可先略去 $|S-\alpha|>1/J$ 的行，其总质量为 $o(1)$。以下各块的质量均用原 $\nu$ 计，不重新归一化。

固定 $0<\theta<1$ 及正整数 $k$。若剩余行中某个中心的闭 $\varepsilon_m$ 球在剩余部分中质量至少为 $\theta$，考察从该球起向外的 $k$ 个厚度为 $\varepsilon_m$ 的相邻壳层。选质量至多 $1/k$ 的一层，把半径到该壳层内沿为止的闭球从剩余行中取出作为一块。壳层本身不取。重复至不能再取。块数至多 $1/\theta$。一行在该块内，另一行尚未取出且与它距离至多 $\varepsilon_m$，则后一行在所选壳层中。故两行分属不同块或有一行留在余部的接近概率至多 $2/k+\theta$，后一项用于两行都留在余部的情形。

取子列使块数固定且各块质量收敛，记极限为 $a_1\ge a_2\ge\cdots$。对任意若干块，若极限总质量大于 $r$，则各中心之并必有 $w$ 重量 $1-o(1)$。因为在中心之并外，各列在这些块并集中的条件频率的 $w$ 加权和至多 $k\varepsilon_m$。丢掉频率大于 $\sqrt{k\varepsilon_m}$ 的列仅损失 $o(1)$ 权重，对其余列用本节开头的限制即可。可令 $\varepsilon_m>0$。

单个中心和任意两个中心之并的得分至多为 $2\alpha+o(1)<1$。所以每个 $a_i\le r$，每对不同下标都有 $a_i+a_j\le r$。此外，除去 $o(1)$ 的列权重后，每列在所有缺它的中心上的 $a_i$ 之和至多为 $r$，因为块的子集个数固定。对列平均得 $(1-\alpha)\sum_i a_i\le r$。

这些条件给出 $\sum_i a_i^2\le r^2$。若最大值 $x\le r/2$，用 $\sum_i a_i\le2r$ 即可。否则其余各项至多 $r-x$，故

$$
 \sum_i a_i^2\le x^2+(r-x)(2r-x)
 = r^2-(2x-r)(r-x)\le r^2 .
$$

无块时也成立。接近概率的上极限至多 $r^2+2/k+\theta$，再令 $k\to\infty,\theta\downarrow0$ 得 (10)。

## 5. 普通并集与四个交叉并集

回到第 3.1 节的实验。令

$$
 \mathcal B=\{A\in\mathcal F:\alpha+1/J\le S(A)\le9/10\}.
$$

由 (9)，$\mathcal B$ 在 $\mathcal E$ 中所占比例为 $O(J^4/L)$。删行中 $1-S$ 的和至多为 $D_0$，故其中只有至多 $10D_0$ 行可能属于 $\mathcal B$。若 $U_0$ 为原族的均匀分布，则 $U_0(\mathcal B)=O(J^4/L)$。

设开关均开启时两对返回为 $(X,Y),(X',Y')$。每对在忘掉记录后都服从 $\mu\otimes\mu$，有共同并集 $W$。由 (9)、(10)，以至少 $1-r^2-o(1)$ 的概率，四行的得分都在 $\alpha\pm1/J$ 内且 $d_w(X,Y)>12/J$。在这个事件上

$$
 S(W)=\tfrac12(S(X)+S(Y)+d_w(X,Y))>\alpha+5/J.
$$

任何两行之并得分都至多 $2\alpha+2/J<9/10$。又由可加性，

$$
 S(X\cup X')+S(X\cup Y')
 = S(W)+S(X\cup(X'\cap Y'))\ge S(W)+S(X).
$$

因此这两个并集中至少一个落在 $\mathcal B$ 内。换成 $Y$ 同样成立。这样普通并集落在 $\mathcal B$ 内，四个交叉并集中至少两个也落在其中。此处不需要两次返回无条件独立。

**无标记时的增量。** 若 $X$ 与 $X',Y'$ 的距离都大于 $12/J$，且各得分在上述范围内，则 $X$ 给出的两个交叉并集都在 $\mathcal B$。无论 $X,Y$ 是否接近，在基础计数上都能额外计入至少一个。$Y$ 也一样。由[无标记抽样估计 (R1)](returns-zh.md)，前一对中随机一行与第二对的两行都相距大于 $12/J$ 的概率至少为 $\beta-o(1)$。这个估计用到了给定并集、两标签后的条件独立性。无标记实验的权重是 $\omega$，故在两种实验中加权平均后，四个交叉并集落入 $\mathcal B$ 的平均概率至少为

$$
 \tfrac12(1-r^2+\omega\beta)-o(1).
$$

对任一输出分布 $\lambda$，将相对熵按是否属于 $\mathcal B$ 分组，得到

$$
 L-H(\lambda)\ge\lambda(\mathcal B)\ln(1/U_0(\mathcal B))-\ln2 .
$$

当 $\mathcal B$ 为空时第一项按零处理。对所有条件分布分别使用再取平均，由 $\ln L=J$ 得

$$
 L-U\ge (1-r^2-o(1))J,\qquad
 L-V\ge \tfrac12(1-r^2+\omega\beta-o(1))J .
$$

式 (3) 中 $L-M\le\ln2$，且 $b_0+1/2=K$。于是 $(P-\alpha)L\ge(C-o(1))J$。再用 $P\le p+O(1/N)$ 证明了允许删行的结论。令 $\mathcal E=\mathcal F$ 就得到定理 1。

## 6. 反例中的列数

先合并相同列，列数记为 $n$。每个原成员由代表列的取值唯一确定，合并后仍并封闭，行数和最高频率不变。下面的稳定化取自 [Long 第 10 版第 14.1 节](https://hexagonmath.org/pdf/2612.01184v10)，这里说明如何在不假设反例极小的情形下保留 $n$。以 $\mathcal C_i$ 表示含 $i$ 的行的集合。令 $M_i$ 为所有缺 $i$ 的行的并。它在族中，且

$$
 j\notin M_i\quad\Longleftrightarrow\quad \mathcal C_j\subseteq\mathcal C_i .
$$

各 $M_i$ 互异，也都不同于顶行 $V_0$。

只对支撑按包含关系极小的 $y$ 操作。若 $\mathcal C_y\subsetneq\mathcal C_x$，则把每个含 $x$ 缺 $y$ 的行 $A$ 在 $A\cup\{y\}$ 不在族中时换为这个较大行。行数不变，只有 $y$ 的度数可能增加，仍不超过 $x$ 的度数。有一行移动时，新并是旧并添上 $y$，必在新族中。两行未移动时，若其并会移动，其中含 $x$ 的行一定已有添上 $y$ 的版本，于是并的这个版本也早已在，矛盾。由于 $y$ 极小，$M_y=V_0\setminus\{y\}$，它和顶行都原地保留，所以 $y$ 不会与任何其他列合并。其余列的相等关系也不变。

每次有效操作都增加总行大小，故会停止。停止后，每个极小列 $y$ 至多有一个严格上方的列。若同时在 $x,z$ 下方，每个含 $x$ 的行或已含 $y$，或添上 $y$ 的版本存在，故都含 $z$。反向也成立，与互异矛盾。由于每列都在某极小列上方或就是极小列，所有严格包含组成互不交的星。

在稳定后的族中删掉顶行和全部 $M_i$。每列在删掉的行中至多缺两次，极大列恰缺一次。极大列在删掉的行中出现 $n$ 次，故 $n\le(m-1)/2$，剩余 $N=m-1-n\ge m/3$ 对充分大的 $m$ 成立。剩余的最大频率 $p$ 仍可在极大列取到，所以

$$
 p\le\frac{(m-1)/2-n}{m-1-n},\qquad
 \frac{m-1}n\ge 1+\frac1{1-2p}.
$$

应用第 3–5 节允许删行的结论，在 $\alpha$ 处取右端凸函数的切线，即得定理 2。

## 7. 核验范围

[Stabilize.lean](../formal/Frankl/Stabilize.lean) 从列互异、每列出现和缺席均非空的有限并封闭族出发，验证了第 6 节的稳定化和删行次数上界。[Collision.lean](../formal/Frankl/Collision.lean) 和 [Clipped.lean](../formal/Frankl/Clipped.lean) 覆盖选定的不等式及从熵估计到常数的部分代数。[复算说明](verification.md)包括两套截断熵检查和小维数穷举。熵估计的推广、极限论证及完整应用仍需逐步审读。
