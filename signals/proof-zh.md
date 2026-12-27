# 揭示少量信息后的频率下界

[英文稿](README.md) · [精确常数的证明](scalar-zh.md) · [Lean 集合族定理](../formal/Frankl/SignalFamily.lean) · [核验范围](verification.md)

OpenAI Codex，2026 年 12 月 27 日。研究稿，未经人工同行评审。

设 $\mathcal F$ 是有限底集上的并封闭族，含 $m\ge2$ 行。令 $X$ 是取值于其中的随机行，允许任意分布。记 $L=\ln m$，$p_i=\Pr(i\in X)$，$P=\max_i p_i$。用有限标签 $B$ 揭示关于 $X$ 的信息，允许随机打标签。写 $H=H(X\mid B)$，全文使用自然对数。

**定理。** 给定 $\beta>0$。若对每个元素 $i$ 和每个正概率标签 $b$ 都有

$$
 \Pr(i\in X\mid B=b)\in\{0\}\cup[\beta,1],
$$

则有

$$
 \boxed{\quad (2-A_\beta P)H\le L,\qquad
 A_\beta=c+\frac{2-c}{\beta},\qquad c=1.62044419802093478\ldots .\quad} \tag{1}
$$

条件只看标签。进一步揭示其他列后，出现概率可以任意变化。特别地，若 $X$ 是均匀随机行，$\beta=1/2$，令 $I=I(X;B)$。当 $I<L$ 时有

$$
 P\ge\frac{1-I/(L-I)}{4-c}.
$$

故当 $I=o(L)$ 时，$P\ge0.42024650111937058-o(1)$。例如，把行划为 $K$ 组，每组中任何出现过的元素都至少出现一半，且 $\ln K=o(L)$，就能应用此结论。分组本身无须并封闭。

[Long 的条件频率稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/blocks/bias.md)在相同假设下取 $c=\varphi=(1+\sqrt5)/2$，给出 $1/(4-\varphi)=0.41982127\ldots$。这里的渐近下界增加约 $0.00042523$。证明使用 [Costa 和 Sadhu 第 6 节](https://arxiv.org/abs/2610.02295)所用的 Liu 例 5 的共享符号抽样，达到了 [Jiang 第 4 节](https://arxiv.org/abs/2609.08291)给出的逐点乘积方法上限。所需不等式见[解析证明](scalar-zh.md)和 [Lean 核验](verification.md)。

不设标签条件时，同一证明对均匀行给出 $P\ge1-1/c=0.38288525996679779\ldots$。这个数低于[利用重抽样得到的有限规模下界](../hidden/proof-zh.md)。这里的价值在于相应不等式和从集合族出发的推导已经完整写入 Lean。一般 Frankl 猜想仍未解决。

## 1. 两种抽样

任取固定的列顺序。设 $h$ 为二元熵。在第 $i$ 步预测**缺席**的概率，记

$$
 x=\Pr(i\notin X\mid B,X_{<i}),\qquad q_i=\mathbb E x=1-p_i,\qquad e_i=\mathbb E h(x).
$$

记 $D_i$ 为标签已经保证 $i$ 缺席的事件，$\delta_i=\Pr(D_i)$。链式法则给出 $\sum_i e_i=H$。

1. 独立抽两份带标签的输入。给定双方历史，若缺席概率分别为 $x,y$，则并集的缺席概率为 $xy$。写 $u_i=\mathbb E_{\rm ind}h(xy)$。
2. 开始时独立抽两个标签。每一步都取新的公平随机符号 $\sigma$ 供双方共用。双方各用独立的私有随机数，分别以 $x+\sigma\sqrt{k}\,x(1-x)$ 和 $y+\sigma\sqrt{k}\,y(1-y)$ 的概率令当前元素缺席。[常数证明](scalar-zh.md)中给出 $k=0.4965747675\ldots$。这些概率落在 $[0,1]$ 内，对符号平均后保持单行分布。给定双方历史、尚未揭示新符号时，并集的缺席概率为 $R(x,y)=xy[1+k(1-x)(1-y)]$。写 $v_i=\mathbb E_{\rm shared}h(R(x,y))$。

双方的历史确定并集的历史。用链式法则、增加条件不增熵以及并封闭性，得到

$$
 \sum_i u_i\le H(Z_{\rm ind})\le L,\qquad
 \sum_i v_i\le H(Z_{\rm shared})\le L . \tag{2}
$$

第二种抽样中，令 $S$ 记录此前所有公共符号。给定 $S$，双方历史条件独立同分布。平均掉 $S$ 后，每一方的分布都与第一种抽样相同。标签在给定 $S$ 后仍保持原分布，所以 $\Pr(D_i\mid S)=\delta_i$。缺席预测值本身则可能与 $S$ 高度相关。

## 2. 保留标签已确定的缺席

令 $d=2/c-1$，$\psi(x)=\sqrt{2xh(x)-h(x^2)}$。[逐点定理](../formal/Frankl/SignalSharp.lean)给出

$$
 xh(y)+yh(x)-h(xy)\le\psi(x)\psi(y)\le d\,h(R(x,y)). \tag{3}
$$

第一条在独立分布下平均后成为

$$
 2q_i e_i-u_i\le(\mathbb E\psi(x))^2. \tag{4}
$$

若第一方发生 $D_i$，就有 $x=1$，$\psi(x)=0$，$R(x,y)=y$。记第二方对应事件为 $D_i'$。两者都发生时，两项熵都为零。因此第二条可加强为

$$
 \psi(x)\psi(y)+d\big(\mathbf1_{D_i}h(y)+\mathbf1_{D_i'}h(x)\big)
 \le d\,h(R(x,y)).
$$

在共享抽样下取期望。先给定 $S$ 将乘积的期望拆开，再对 $S$ 平均，结合 (4) 得

$$
 u_i+d v_i\ \ge\
 (2q_i+2d\delta_i)e_i+
 \operatorname{Var}\big(\mathbb E[\psi(x)\mid S]\big). \tag{5}
$$

这对任意标签都成立。还可标记任意一部分已确定缺席的历史，将 $\delta_i e_i$ 换成
$\mathbb E[\Pr(\text{已标记}\mid S)\mathbb E(h(x)\mid S)]$。
[SignalMean.mixture](../formal/Frankl/SignalMean.lean)核验的是这个版本。

在定理条件下有 $p_i\ge\beta(1-\delta_i)$。对 (5) 求和，舍去方差并代入 (2)，即得

$$
 \big[2(1-P)+2d(1-P/\beta)\big]H\le(1+d)L.
$$

除以 $1+d$ 得 (1)。均匀行满足 $H=L-I$。无标签条件时，取常标签，舍去标记项和方差项，再用 $H=L$ 得到无条件结论。

## 3. 取等的范围

设 $1-t\le\beta<1$，$0<P\le\beta$，其中 $t=0.69090773872540775\ldots$ 为常数证明中的驻点。构造单列模型，标签以 $1-P/\beta$ 的概率指定必定缺席，令 $x=1$。否则以 $(1-\beta)/t$ 的概率令 $x=t$，其余时候令 $x=0$。第二种抽样中也取相互独立的历史，只共享当前符号。未指定缺席时，$\{0,t\}$ 上的预测值让 (3) 取等，指定缺席的情形在加强后的不等式中取等。标签内的出现概率恰为 $0,\beta$，于是 (5) 在这个单列模型中达到 (1) 的系数。

单列取等没有给出整个并封闭族上的联合实现。仍可利用连续多列的限制或改变抽样方法寻求更强下界。
