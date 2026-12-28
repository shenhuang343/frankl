# Frankl 猜想的部分结果（并闭集猜想） · Frankl's union-closed sets conjecture

[English guide](#english-guide) · [英文技术说明 / 24-page PDF](https://shenhuang343.github.io/frankl/Frankl-union-closed-sets.pdf) · [一页摘要 / PDF](docs/Frankl-Shenhao-Huang.pdf) · [复算 / Reproduction](#reproduction) · [Lean 4 / Mathlib](formal/README.md) · [引用 / Citation](#citation)

**Shenhao Huang with Codex** · 研究稿 / Research drafts · 2026 年 12 月 28 日

[Zenodo DOI · 10.5281/zenodo.25703331](https://doi.org/10.5281/zenodo.25703331) · [BibTeX](docs/Frankl-Zenodo.bib) · [双语介绍 / Project page](https://shenhuang343.github.io/frankl/)

给定有限个互不相同的有限集，其中至少一个非空，且任意两个集合的并仍在其中。是否总有一个元素出现在至少一半的集合中？这就是弗兰克尔猜想（Frankl 猜想），也称并闭集猜想或并封闭集族猜想。一般情形仍未解决。本仓库收录中英文研究稿与可复核的数值证书，尚未经人工同行评审。

**Partial results on the union-closed sets conjecture.** Frankl's conjecture is an open problem in extremal set theory. For finite union-closed families of finite sets with nonempty union, must some element belong to at least half the sets? These drafts give a [density threshold below 4%](envelope/README.md) and a lower bound of [653 sets](rows/fifteen.md) for any counterexample. The [701-set bound](rows/lift.md) requires [additional assumptions](rows/upstream.md). The drafts have not undergone human peer review.

**Lean 4 formalization.** The [Mathlib proof](formal/Frankl/GoldenPair.lean) establishes a quantitative remainder for the Chase–Lovett binary entropy inequality. To check which results are formalized, see the [theorem list](formal/Audit.lean) and [replay instructions](formal/README.md). The [toolchain](formal/lean-toolchain) pins `leanprover/lean4:v4.37.1`.

| 主要结果 | 中文 | English | 核验 · Checks |
| --- | --- | --- | --- |
| 补入空集后密度至少 4%，除分划代数外均有严格多数 | [密度界](envelope/proof-zh.md) | [4% density threshold and the partition algebra exception](envelope/README.md) | [证书](envelope/tables/) |
| Chase–Lovett 不等式的定量余项，最优系数区间宽度为 $10^{-18}$ | [二元熵](rows/golden-zh.md) | [Chase–Lovett remainder and bounds on the optimal coefficient](rows/golden.md) | [Lean 4](formal/Frankl/GoldenPair.lean) |
| 在所列熵前提下，1,000 个成员中至少 462 个含有同一元素 | [频率下界](hidden/proof-zh.md) | [Finite-size frequency bounds under entropy assumptions](hidden/README.md) | [复算](hidden/verification.md) |
| 至多 14 个互异非零关联列的另一证明 | [十四点](rows/fourteen-zh.md) | [Alternative proof through 14 points](rows/fourteen.md) | [枚举](rows/fourteen.md#reproduction) |
| 反例至少有 653 个成员，不调用十五点排除定理 | [653 行](rows/fifteen-zh.md) | [653-member lower bound without the 15-point theorem](rows/fifteen.md) | [复算](rows/verification.md#the-fifteen-column-interval) |
| 依赖十五点排除等外部前提，反例至少有 701 个成员 | [701 行](rows/lift-zh.md) | [Conditional 701-member lower bound](rows/lift.md) | [前提](rows/upstream.md) |
| 909 条形式化命题通过六种内核检查 | [命题清单](formal/Audit.lean) | [909 Lean statements checked by six kernels](formal/README.md) | [报告](formal/kernels.json) |

<details>
<summary>更多中文证明与核验入口</summary>

[653 行的另一证明](rows/fifteen-zh.md) · [十四点的另一证明](rows/fourteen-zh.md) · [701 行条件下界](rows/lift-zh.md) · [685 行的全零事件估计](rows/eighth-zh.md) · [653 行的加权估计](rows/weighted-zh.md) · [十三点的另一种证明](rows/small-zh.md) · [二元熵不等式的定量余项](rows/golden-zh.md) · [900 行内的自由集](free/proof-zh.md) · [共用阈值与列数](common/columns-zh.md) · [混合模型](common/proof-zh.md) · [短标签与精确系数](signals/proof-zh.md) · [四列分组与频率](coupling/transfer-zh.md) · [极大列数与行数](blocks/proof-zh.md) · [全规模列数上界](columns/proof-zh.md) · [有限规模列数上界](dozen/proof-zh.md) · [有限规模频率下界](hidden/proof-zh.md) · [隐藏标签的熵估计](hidden/labels-zh.md) · [数值复核](hidden/verification.md)

</details>

**依赖与可信范围。** [密度前提的逐步核验](audit/density-zh.md)从有限集合定义重证了所用的 Long 第 2 版引理 3–5、命题 6 和第 7 节的论证，其中部分步骤有 [Lean 证明](formal/README.md)。第二份证明使用 Dumitru 第 2 版命题 2.2、2.3。[熵前提核验](audit/entropy-zh.md)追到 Shao–Zhou 的原始引理，列出逐步推导和[另写的数值检查器](audit/entropy/README.md)。本项目的 909 条形式化命题通过了[六种内核检查](formal/kernels.json)。这些核验只覆盖列明的范围。Dumitru 的 [Lean 项目](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/lean#what-is-assumed) 仍以 `EntropyInputs` 为假设。[固定版本的内核重放日志](audit/dumitru-lean.txt)列出了这些输入。

设 $\mathcal F$ 是由有限集构成的非空有限并封闭族，即任意两个成员的并仍在族中。设 $I=\bigcup\mathcal F$ 非空，$n=|I|$，$N=|\mathcal F|$。Frankl 猜想断言，总有某个元素至少出现在一半成员中。记元素出现频率的最大值为 $p^*$。

## 1. 密度达到 4% 时，除分划代数外有严格多数

[中文证明](envelope/proof-zh.md) · [English proof](envelope/README.md) · [证书](envelope/tables/)

更精确的充分条件是

$$
\frac{|\mathcal F\cup\{\varnothing\}|}{2^n}\ \ge\
\frac{127947}{3200000}=0.0399834375<\frac1{25}.
$$

在该条件下，若 $p^*\le 1/2$，则 $\mathcal F$ 必由底集某个分划的所有块并集组成，每个元素的频率都等于 $1/2$。还给出了带单调权重的版本。[Long 第 2 版](https://hexagonmath.org/pdf/2612.08301v2) 的密度门槛为 $3/50$。[第一稿](density/proof-zh.md)改变了偏差求和系数，降至 $3293/56000<1/17$。[第二稿](boundary/proof-zh.md)用任意阶下集边界不等式降至 $31079/560000<1/18$。[第三稿](layers/proof-zh.md)按实际跨过的层扣减，降至 $3497/67500<1/19$。[第四稿](joint/proof-zh.md)用第五个下影约束前三个截面，降至 $26917/540000<1/20$。[第五稿](flexible/proof-zh.md)逐层分配边界系数，降至 $257029/5400000<1/21$。[第六稿](paired/proof-zh.md)降至 $54539/1200000<1/22$，将同一方向的生成元配对，证明了[来源之间的限制](formal/Frankl/Grouping.lean)，并用 Harris–Kleitman 不等式控制各层累计遗漏次数。[第七稿](multiple/proof-zh.md)同时标记第二、三列，降至 $417029/9600000<1/23$。[实权重的上水平集求和](formal/Frankl/Slice.lean)和[多列扣减](formal/Frankl/Multiple.lean)也已形式化。

[第八稿](projection/proof-zh.md)研究不同截面之间的[生成元投影](formal/Frankl/Projection.lean)，降至 $33313/800000<1/24$。若后面截面中有许多行只由自身生成，前面截面就必须有许多生成元个数较少的行。反之，可以降低后面截面的得分。

本稿在第六至八截面使用[两个下集的估计](envelope/lines-zh.md)，并在第二截面标记第三列，对生成元进行配对。两个下集给出的线性界及九个有理数特例，均已从有限交封闭族的定义出发在 Lean 中证明。

[小维数补充证明](small/proof-zh.md)给出七至九维完整排序下的更强估计，利用了最小非空行对后续截面的限制。

例如，若 $n=16$ 且每个元素的频率都严格低于一半，添入空集后的大小若为奇数则至多为 **2,583**，若为偶数则至多为 **2,568**。

## 2. 只用成员个数的频率下界

[中文证明](finite/proof-zh.md) · [English proof](finite/README.md) · [证书](finite/witnesses.json)

对 $N\ge2$，使用自然对数，有

$$
p^*\ \ge\ \min\left\{\frac12,\ \frac{701604297}{1735355000}
+\frac{40420}{347071\ln N}\right\}.
$$

证明从 [Dumitru 第 2 版](https://hexagonmath.org/pdf/2612.04815v2) 的两个熵不等式出发，在两个抽样实验中保留熵损失，用至多五个元素的联合分布估计它们。这给出约 $0.11646032/\ln N$ 的有限规模修正。关于其他渐近界及比较范围，见正文。

## 3. 反例中成员数与互异列数的渐近关系

[中文证明](collision/proof-zh.md) · [English proof](collision/README.md) · [带标签的前提核验](collision/labels-zh.md) · [复算与反向测试](collision/verification.md)

记 $m=|\mathcal F|$，$n_0$ 为互异非零列数，$\alpha=701604297/1735355000$。若存在 $m\to\infty$ 且所有元素频率都严格小于一半的反例序列，稿件推出

$$
 \liminf\left(\frac{m-1}{n_0}-1-\frac1{1-2\alpha}\right)
 \frac{\ln m}{\ln\ln m} \ >\ 22.2925 .
$$

基准 $1+1/(1-2\alpha)$ 约为 $6.224668907$。这里没有具体起算点。该估计使用[保持列数的变换](formal/Frankl/Stabilize.lean)，并将频率界推到删行后可能不再并封闭的族。它改善了 [Long 双重投影稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/rate/README.md)中这条不等式的基准和修正系数，仍需独立评审。

同一证明对原族给出 $\liminf(p^*-\alpha)\ln m/\ln\ln m>.40833$。若比 $\alpha$ 更高的通用常数成立，这个下极限自动为正无穷。因此本文不据此主张通用频率纪录。删行后的结论需要单独证明。第 3 节将 Dumitru 的输入推广到了[有限标签](collision/labels-zh.md)，还用到了[无标记抽样的条件熵](collision/returns-zh.md)和[截断熵区间计算](collision/clipped-zh.md)。

## 4. 真实下确界、部分删行与列数

[中文证明](intrinsic/proof-zh.md) · [English proof](intrinsic/README.md) · [最优方差修正](intrinsic/variance-zh.md) · [所用前提的证明](intrinsic/tools-zh.md) · [区间核算](intrinsic/verification.md)

令 $c$ 为所有有限并封闭族在并集非空时的 $p^*$ 下确界。Frankl 猜想等价于 $c=1/2$。如果 $c<1/2$，对任意 $N\to\infty$ 的序列，本稿给出

$$
 \liminf (p^*-c)\frac{\ln N}{\ln\ln N}
 \ \ge\ (1-2c)\big(.518+.27(c-.4)+7(c-.4)^2\big).
$$

在 [Long 协方差稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/README.md) 的适用范围内，括号中的乘数增量大于 $.00796$。这项结论以未知的真实 $c$ 为基准，无需使用 Dumitru 给出的数值常数，也没有给出 $c$ 的新通用下界。

本稿还允许以任意比例保留每一行，只需把被删行中某列的缺席量加回该列在保留行中的出现量。保留总量至少 $N/(\ln N)^{3/2}$ 时，修正后的最大频率仍有正速率。对反例列数的应用可直接在原族上做，另给出了部分行按比例计入的加强版。部分有限步骤见 [Lean](formal/Frankl/Intrinsic.lean)。

## 5. 从隐藏一次缺席信息得到显式有限规模下界

[中文证明](hidden/proof-zh.md) · [English proof](hidden/README.md) · [隐藏标签](hidden/labels-zh.md) · [计算证明](hidden/calculation-zh.md) · [验证记录](hidden/checked.txt)

设 $N\ge2$，$L=\ln N$。本稿在所列熵估计及其推广成立的前提下给出

$$
 p^*>\frac{701604297}{1735355000}+\frac{.26}{L}\ln(.6L+.4).
$$

[更正说明](hidden/calculation-zh.md#4-无界区间)记录了早期稿对 $P<\alpha$ 的乘数估计方向有误。现已分情形证明并[复算](hidden/checked.txt)，定理陈述不变。

例如，1,000 个成员中至少 462 个含有同一个元素，100 万个成员中至少 444,990 个含有同一个元素。对 $N\ge42$，这个显式下界高于第 2 节的公式。它没有提高已报告的通用常数。

证明先抽取一个元素，再从不含它的成员中均匀抽取一行。重新抽样时隐藏首次选择的元素。为此需要在 Dumitru 和 Shao–Zhou 的证明中重新检查配对、移位和报告时的条件分布。另用[三列距离估计](formal/Frankl/Distances.lean)控制并集的二阶矩，用[指数函数的多项式上界](formal/Frankl/Majorant.lean)估计两个输出分布的熵损失。

## 6. 有限规模反例的列数上界

[中文证明](dozen/proof-zh.md) · [English proof](dozen/README.md) · [两列比较引理](dozen/pair-zh.md) · [计算证明](dozen/calculation-zh.md) · [验证记录](dozen/verification.md)

假设 $m$ 个成员中每个元素的频率都严格低于一半。合并相同列后，令 $n_0$ 为非零列数，$M$ 为列支撑极大的元素集合，$B_0$ 是含有 $M$ 中所有元素的行所成的子族。则 $D_0=|B_0|+|M|-1\ge n_0$，并且

$$
 m>1+R D_0,\qquad
 R=\begin{cases}
 12 & m\le4096,\\
 11 & 4096<m\le10000,\\
 10 & 10000<m\le32768 .
 \end{cases}
$$

例如，由这一估计单独可知，假想的 619 行反例至多有 51 个互异非零列。这个结论不依赖已有的反例行数下界，也没有使用 Dumitru 或 Shao–Zhou 的数值估计。证明采用 [Long 第 10 版](https://hexagonmath.org/pdf/2612.01184v10) 中按缺席权重抽样及比较前两列的思路，用四种权重函数和[边际频率的一致比较](formal/Frankl/PairCurve.lean)处理有限范围。

## 7. 对任意规模的反例给出显式列数上界

[中文证明](columns/proof-zh.md) · [English proof](columns/README.md) · [有限区间](columns/calculation-zh.md) · [无界区间](columns/tail-zh.md) · [复算与核验范围](columns/verification.md)

沿用第 6 节记号。对任意严格反例，令 $L=\ln m$，则本稿由[隐藏标签的熵比较](hidden/labels-zh.md)推出

$$
 p=\frac{701604297}{1735355000}
  +\frac{.262}{L}\ln\left(1+\frac{L^2}{2L+40}\right),\qquad
 m>1+\left(1+\frac1{1-2p}\right)D_0 .
$$

例如，假想的百万行反例至多有 **123,225** 个互异非零列。按 [Long 的缺席抽样稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/entropy/deletion/omission/README.md)中的公式计算是 159,751 个。这是两个公式间的比较。第 6 节的结果在其适用范围内更强。

证明把三列的[距离估计](formal/Frankl/Wide.lean)扩展至频率 $.34$，并在[归一化](formal/Frankl/Window.lean)时单独计算未标记行的贡献。对规模非常大的族，利用[并集得分的扣减](formal/Frankl/Discount.lean)获得显式尾界。熵输入及其推广仍需独立审查。

## 8. 极大列数给出的行数上界

[中文证明](blocks/proof-zh.md) · [渐近证明](blocks/forecast-zh.md) · [English proof](blocks/README.md) · [核验范围](blocks/verification.md)

若 $m$ 行的并封闭族中每列的频率都不超过一半，记 $b$ 为按包含关系极大的互异非零列数，令 $\kappa=\tfrac34\log_2 3-1$。则

$$
 \log_2 m\le\kappa b^2+b\log_2 6,\qquad
 \limsup_{b\to\infty}\frac{\log_2 m}{b^2}\le\frac{\kappa}{4}<0.047180469 .
$$

例如 $b=10$ 时，$\log_2 m$ 的上界从 [Long 秩估计](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/support-rank.md) 的 110 降至 44.73 以下。在任何行数趋于无穷的反例序列中，$b/\sqrt{\log_2 m}$ 的下极限大于 4.6038。这里还不能排除十个极大列的反例。

证明也适用于把底集分成任意 $b$ 个块，且每块都只与至多半数的行相交的情形。第一个界用并集支撑的熵修正[投影矩阵的二阶矩估计](formal/Frankl/BlockKernel.lean)。第二个界从同一组列的预测误差估计可用的维数。两者都无需 Dumitru 的数值常数。

## 9. 四列分组与反例的乘积逼近

[局部定理](coupling/proof-zh.md) · [频率推导](coupling/transfer-zh.md) · [English proof](coupling/README.md) · [核验范围](coupling/verification.md)

设反例有 $m$ 行，最高频率为 $1/2-\eta$，$\eta>0$，$X$ 为均匀随机行。将列分组，每组至多四列。取 $K$ 个乘积分布的混合 $Q$，每个乘积分布都在每组的某个非空模式集合上均匀取值，各组独立。则以比特为单位，

$$
 \log_2 K+D_{\rm KL}(\mathcal L(X)\Vert Q)>\eta^2\log_2 m/32 .
$$

若是精确混合，就有 $K>m^{\eta/2}$。若每个因子还并封闭，则 $K\ge m^{2\eta/(1+2\eta)}$。每组允许任意依赖，前提是该组在其模式集合上均匀。各项分组可以不同，只要任意两套分组叠加后，每个连通分量至多有四列。

[Long 的局部条件](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/couplings/blocks.md)在这里已对至多四列的并封闭均匀分布证明，同时给出了不并封闭支撑的扣减量。Long 的两列证明还处理非均匀的单调概率。本文尚不能去掉四列情形的均匀限制，也未证明任意假想反例可作低代价逼近。

## 10. 标签内频率与共享抽样的精确常数

[中文证明](signals/proof-zh.md) · [精确系数](signals/scalar-zh.md) · [English proof](signals/README.md) · [完整有限定理的 Lean 核验](signals/verification.md)

令 $B$ 是关于均匀随机行 $X$ 的有限标签。若给定标签后，每个元素要么必定缺席，要么至少以 $\beta>0$ 的概率出现，则

$$
 \big(2-[c+(2-c)/\beta]p^*\big)H(X\mid B)\le\ln N,\qquad
 c=1.62044419802093478\ldots .
$$

当 $\beta=1/2$ 且标签与行的互信息为 $o(\ln N)$ 时，渐近下界由 [Long 的条件频率稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/blocks/bias.md) 中的 $0.41982127\ldots$ 提至 $0.42024650111937058\ldots$。只要求标签内的边缘概率，不限制继续读列后的条件概率。

[逐点不等式](formal/Frankl/SignalSharp.lean)达到了 [Jiang 第 4 节](https://arxiv.org/abs/2609.08291)给出的该方法上限。[集合族定理](formal/Frankl/SignalFamily.lean)从有限并封闭族的定义直接推出条件下界，也证明了无标签时较弱的 $p^*>0.38288525996679779$。这里的 Lean 证明不依赖 Dumitru 和 Shao–Zhou 的数值输入。一般的 $1/2$ 结论仍未解决。

## 11. 共用阈值、分量数与代表列以外的列数

[模型条件和证明](common/proof-zh.md) · [列数证明](common/columns-zh.md) · [English](common/README.md) · [核验范围](common/verification.md)

记 $L=\log_2 N$，设 $p^*\le1/2-\eta$，其中 $\eta>0$。取 $k$ 个分布的混合 $Q$，所有分量用同一个读列顺序。每个分量中，每列要么始终缺失，要么在每个正概率前缀下都至少以一半概率出现。列间依赖和列数不限。对均匀行分布 $p$，以比特计有

$$
 \log_2 k+D_{\mathrm{KL}}(p\Vert Q)\ge (1/h(1/2-\eta)-1)L .
$$

精确表示时 $k\ge N^{2\eta/(1+2\eta)}$。这里 $h$ 为二元熵。

**不需要模型的列数结论。** 设共有 $n$ 个互异非零列，其中按包含关系极大的有 $b$ 个。只要 $p^*\le1/2$ 且 $L>b$，就有

$$
 n-b\ge\frac{(L-b)^2}{(1-h(1/4))\,b}.
$$

[有限定理](formal/Frankl/CommonCount.lean)还保留了最大频率与一半之差。若 $L/b^2$ 趋于正数，至少需要三次方量级的列数。[更强的渐近系数](common/columns-zh.md#3-渐近推论)另外用了第 8 节的书面论证。

## 12. 900 行内任意一组选列中至少一半可以自由保留

[中文证明](free/proof-zh.md) · [English proof](free/README.md) · [整数检查](free/checked.txt) · [按实际对数复算](free/recounted.txt)

若严格反例有 $m\le900$ 行，任取有限列集 $V$，其中都存在至少 $\lceil |V|/2\rceil$ 列，使得没有非空行完全包含在这些列中。每 18 列中可取 10 列，若 $m\le770$，每 16 列中可取 9 列。

证明按逐步删点后的集合包含关系统计成对的行，又对列集以外部分相同的各组行分别计分。这是反例必须满足的结构限制，仍留下这些行数的可能性。

## 13. 反例至少有 641 行的条件证明

[从十四点定理起算](rows/range-zh.md) · [English proof](rows/range.md) · [早期增量证明](rows/advance-zh.md) · [上游前提核查](rows/upstream.md) · [运行记录](rows/ranged.txt)

新证明从十四点定理出发，在 15 列使用六个自由末位，在至少 16 列使用七个自由末位，先推出严格反例至少有 601 行。然后使用 [Long 的十五点推导](https://github.com/long-mathematics/frankl-union-closed-sets/tree/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/fifteen)排除 15 列，再排除 601 至 639 行的所有奇数行数。由此，严格反例至少有 **641 行**，并有至少三个互异非零列各出现至少 **320 次**。

四段共 7,204 次参数盒检查和 35,568 个末位情形。用到的 [104 条基础比较](rows/triples-zh.md)已从三列联合分布另算，并给出[方向引理的删行证明](rows/directions-zh.md)。从逐对、逐三元组检验推出距离矩上界的步骤有 [Lean 证明](formal/Frankl/TriangleBits.lean)。数值检查和完整行数证明未形式化。第 19 节给出十四点的另一证明。十五点条件推导和其中的局部定理仍有外部依赖。

## 14. 二元熵乘积不等式的定量余项

[中文证明](rows/golden-zh.md) · [English proof](rows/golden.md) · [Lean 定理](formal/Frankl/GoldenPair.lean)

用自然对数记二元熵为 $h$，令 $r=(\sqrt5-1)/2$，$C(x)=x(1-x)(x-r)^2$。对所有 $x,y\in[0,1]$，有

$$
 h(xy)\ge\frac{1+r}2\big[xh(y)+yh(x)\big]
       +\frac c2\big[yC(x)+xC(y)\big]+\frac{xy}4(x-y)^2 .
$$

固定最后一项，系数 $c$ 的上确界在 $[0.891549285189268902,0.891549285189268903)$。删去两项余量即为 [Chase–Lovett 推论 3.2](https://arxiv.org/abs/2211.11689)。这里的不等式、上确界区间和独立抽样下的平均式均已在 Lean 中证明。

## 15. 从密度与行数两端验证十三点结论

[中文证明](rows/small-zh.md) · [English proof](rows/small.md) · [四表检查](rows/four.txt) · [行数记录](rows/small.txt)

至多 13 个互异非零列时，已有 Frankl 猜想的计算证明。本稿给出另一条路线，只用四张密度表就把候选范围缩到 12 或 13 列、147 至 465 个奇数行。再用五个自由末位逐盒排除。也可以从两个下集的密度界出发，单独检查 147 至 327 行。两种推导共用列数和行数估计，都不调用原有的十二点及十三点定理。第 19 节继续处理十四点。

## 16. 加权条件熵给出的 653 行条件下界

[中文证明](rows/weighted-zh.md) · [English proof](rows/weighted.md) · [整数程序](rows/weighted.cjs) · [核验范围](rows/verification.md) · [运行记录](rows/weighted-exact.txt)

沿用第 13 节的外部前提，排除 641 至 651 的六个奇数行数。于是严格反例至少有 **653 行**，至少三个互异非零列各出现至少 **326 次**。证明用三列前缀与后续各列之间的熵分配、低熵位的加权乘积估计和恰有五条平行边时的加权折扣。新的有限计算覆盖 1,801 个参数盒，包括 9,896 项末位检查。部分步骤已有 [Lean 证明](formal/Frankl/WeightedBit.lean)，完整行数证明仍有手写步骤和数值证书。

另有[基行投影的计数公式](formal/Frankl/BasePattern.lean)和[选不出自由列时的内部行数下界](free/trace.md)。例如在任意 13 列中，若取不到八列自由，就有至少 126 行完全包含在这 13 列内，这里假定族含空行。

## 17. 用全零事件和第八个自由末位推出 685 行

[中文证明](rows/eighth-zh.md) · [English proof](rows/eighth.md) · [三列程序](rows/eighth.cjs) · [末位程序](rows/suffix.cpp) · [复算方法](rows/verification.md#extension-to-685)

沿用第 13 节的外部前提和第 16 节的结果，排除 653 至 683 的 16 个奇数行数。于是严格反例至少有 **685 行**，至少三个互异非零列的度数各不低于 **342**。

设前缀全为零的输入概率是 $x$。两份独立输入的并在这个前缀上全为零的概率就是 $x^2$。当 $x$ 较小时，若选不出八个自由末位，内部行数的下界迫使输出分布与参考值有足够大的差距。当 $x$ 较大时，三列比较为七个末位预留了额外余量。[59 项三列比较](rows/eighth-exact.txt)和[末位计算](rows/eighth-suffix.txt)覆盖 1,804 个盒，包括 530 项全零事件检查和 14,774 项末位检查。全零事件估计有[选定的形式化证明](formal/Frankl/ZeroTrace.lean)。完整定理仍依赖手写论证和有限计算。

## 18. 空行重加权给出的 701 行条件下界

[中文证明](rows/lift-zh.md) · [English proof](rows/lift.md) · [计算记录](rows/lift-suffix.txt) · [有理数复算](rows/lift-audit.txt) · [运行方法](rows/verification.md#extension-to-701)

沿用第 13 节的外部前提和第 17 节的结果，排除 685 至 699 的八个奇数行数。由此，严格反例至少有 **701 个成员**，至少三个互异非零关联列的度数各不低于 **350**。

将空行的抽样分子从 1 提高到 1.46，非空行不变。总熵先给出列数限制，再从其余列已保证的贡献反推一列可以有多大的条件熵。计算覆盖 1,815 个盒、639 项全零事件和 15,876 项末位检查。另验了 [9 条补充比较](rows/lift-exact.txt)。[抽样公式](formal/Frankl/EmptyTilt.lean)和[逐列反推](formal/Frankl/SuffixFeedback.lean)有选定的形式证明。联合估计、上游输入和完整定理仍需独立核验。

## 19. 从六列证书和熵估计推出十四点结论

[中文证明](rows/fourteen-zh.md) · [English proof](rows/fourteen.md) · [六列证书](rows/six.json) · [两种枚举](rows/six-audit.txt) · [密度合计](rows/dense.txt) · [复算命令](rows/fourteen.md#reproduction)

在第 15 节的基础上，给出已有十四点结论的另一证明。对 14 列的极小严格反例，用最后六列上的 120 个禁形把奇数行数上界降至 601，再用六个自由末位排除 171 至 601 的全部 216 个奇数。这样可在第 13 节引入十五点条件推论之前，取得十四点定理和 601 行下界。

六列限制还适用于更多列的严格反例。计入空行，在 16 列时，奇数行至多 **2,545**，偶数行至多 **2,532**。本节的局部权重原理和部分算术有 [Lean 证明](formal/Frankl/LocalWeights.lean)。枚举、熵估计及完整推导仍需人工核验。

## 20. 不调用十五点定理推出 653 行

[中文证明](rows/fifteen-zh.md) · [English proof](rows/fifteen.md) · [计算记录](rows/fifteen-suffix.txt) · [有理数复算](rows/fifteen-audit.txt) · [核验范围](rows/verification.md#the-fifteen-column-interval)

继续使用第 19 节的十四点结论。在十五列上单独排除 601 至 651 的 26 个奇数行数。由此可在调用 Long 的十五点条件证明之前得到 **653 行** 和第三大度数至少 **326**。这条路线未排除十五列中更大的行数，第 18 节的 701 行结论仍用到外部输入。

关键步骤是把逐位收紧后的熵上界再次代入总熵不等式。共检验 1,815 个盒、674 项全零事件和 14,003 项末位情形。76 项末位情形至少一次用到更新后的总熵比较。[Lean 推导](formal/Frankl/FeedbackEntropy.lean)在联合估计等假设下核对更新和迭代逻辑，完整论证仍待独立核验。

<a name="reproduction"></a>

## 核验方法 · Reproduction

第 20 节的[复算命令](rows/verification.md#the-fifteen-column-interval)覆盖八条新增或调整的三列比较、两种算法产生的行数据、独立的有理数复算和末位检验。

第 19 节用[六列程序](rows/six.py)和[保留全部标号的程序](rows/six_audit.py)验证同一份整数证书，再核对[前两段](rows/fourteen-early.txt)、[最后一段](rows/fourteen-suffix.txt)以及[空行修正](rows/fourteen-audit.txt)。

第 18 节用[九条三列比较和两种末位算法](rows/verification.md#extension-to-701)重算新范围。另有一个只用 Python 标准库的[有理数检查器](rows/lift.py)，核对空行修正、输入熵下界和每个额外列的收益。

第 17 节在前面行数检查和内部行数检查的基础上，用 [Node.js 和 C++20 复算](rows/verification.md#extension-to-685)。比较程序可按编号分别运行。末位程序可用逐项扫描复核直线下包络的结果。

第 16 节在第 13 节的复核基础上运行 `node rows/weighted.cjs --exact`。另可用 `node rows/weighted.cjs --split` 复算。四个内部行数下界用 `python3 -IBS free/trace.py`。

第 15 节的[独立复算命令](rows/small.md#reproduction)包括四表、局部组合、列数、三列比较和行数检查。

克隆仓库后在根目录运行。第 13 节用 `node rows/range.cjs --exact --split` 和[基础比较复核命令](rows/verification.md#testing-the-underlying-comparisons)，需要 Node.js 18 或更新版本，可离线执行。四列定理用 `bash coupling/verify.sh`，需要 C++20、GMP 与 Python。以下五十条 Python 命令只需 Python 3.10 或更新版本的标准库，均可离线执行。

```sh
python3 -IBS free/check.py
python3 -IBS free/recount.py
python3 -IBS free/tests.py
python3 -IBS common/check.py
python3 -IBS signals/check.py
python3 -IBS blocks/count.py
python3 -IBS blocks/kernel.py
python3 -IBS columns/edges.py
python3 -IBS columns/replay.py
python3 -IBS columns/negative.py
python3 -IBS dozen/edges.py
python3 -IBS dozen/replay.py
python3 -IBS dozen/negative.py
python3 -IBS hidden/replay.py
python3 -IBS hidden/edges.py
python3 -IBS hidden/negative.py
python3 -IBS intrinsic/points.py
python3 -IBS intrinsic/replay.py intrinsic/tree.txt
python3 -ESB intrinsic/negative.py
python3 -ESB collision/clipped.py
python3 -ESB collision/examples.py
python3 -IBS envelope/verify.py
python3 -IBS envelope/exact.py
python3 -IBS envelope/challenge.py
python3 -IBS projection/verify.py
python3 -IBS projection/exact.py
python3 -IBS projection/challenge.py
python3 -IBS multiple/verify.py
python3 -IBS multiple/exact.py
python3 -IBS multiple/challenge.py
python3 -IBS multiple/cubes.py
python3 -IBS small/verify.py
python3 -IBS small/tails.py
python3 -IBS paired/verify.py
python3 -IBS paired/exact.py
python3 -IBS paired/challenge.py
python3 -IBS paired/cubes.py
python3 -IBS flexible/verify.py
python3 -IBS flexible/exact.py
python3 -IBS flexible/challenge.py
python3 -IBS flexible/cubes.py
python3 -IBS joint/verify.py
python3 -IBS joint/exact.py
python3 -IBS layers/verify.py
python3 -IBS layers/exact.py
python3 -IBS boundary/verify.py
python3 -IBS boundary/check_fraction.py
python3 -IBS density/verify.py
python3 -IBS finite/verify.py
python3 -IBS finite/check_integer.py
```

下列 C++ 复算中的全规模列数检验需要 GMP 开发库。另可用 C++20 检验[八位第一截面的全部候选列表](small/direct.txt)及[五维以内全部非空交封闭族](paired/exhaustive.txt)。

```sh
g++ -std=c++17 -O3 -ftrapv columns/direct.cpp -lgmpxx -lgmp -o /tmp/frankl-columns
/tmp/frankl-columns columns/bands.txt columns/cert.txt
python3 -IBS columns/negative.py /tmp/frankl-columns
g++ -std=c++17 -O3 -ftrapv dozen/direct.cpp -o /tmp/frankl-dozen
/tmp/frankl-dozen dozen/witnesses.txt
python3 -IBS dozen/negative.py /tmp/frankl-dozen
g++ -std=c++17 -O3 -ftrapv hidden/cover.cpp -o /tmp/frankl-hidden
/tmp/frankl-hidden /tmp/frankl-hidden-tree.txt
cmp /tmp/frankl-hidden-tree.txt hidden/tree.txt
g++ -std=c++17 -O3 intrinsic/cover.cpp -o /tmp/frankl-cover
/tmp/frankl-cover /tmp/frankl-tree.txt
cmp /tmp/frankl-tree.txt intrinsic/tree.txt
g++ -std=c++20 -O3 collision/direct.cpp -o /tmp/verify-clipping
/tmp/verify-clipping
g++ -std=c++20 -O3 collision/exhaustive.cpp -o /tmp/verify-stability
/tmp/verify-stability
g++ -std=c++20 -O3 projection/exhaustive.cpp -o /tmp/verify-projection
/tmp/verify-projection
g++ -std=c++20 -O3 small/direct.cpp -o /tmp/frankl-lists
/tmp/frankl-lists
g++ -std=c++20 -O3 paired/exhaustive.cpp -o /tmp/paired-check
/tmp/paired-check
```

| 核验对象 | 已检查的范围 |
|---|---|
| 共用阈值 | [有限定理的 Lean 证明](common/verification.md)与[四点复核](common/check.txt)，含 17,544 次实验和临时标记的反例 |
| 短标签 | [集合族定理](formal/Frankl/SignalFamily.lean)含随机标签、均匀行与显式小数结论。[另一种求导和展开](signals/check.txt)核对 374 个正系数与四个常数区间 |
| 四列分组 | [闭合支撑](coupling/replayed.txt)核对 911,296 对，涵盖 11,533,512 对读列顺序。[其余支撑](coupling/read.txt)核对 128,828,816 对，含 2,400,892 张调整表。见[两条验证路径和证明修正](coupling/verification.md) |
| 极大列数与行数 | [整数检查](blocks/count.txt)遍历 1,302,613 个有序支撑对，[分数检查](blocks/kernel.txt)核对 225 组带阈值的合成矩阵，另有 [Lean 投影构造](formal/Frankl/BlockKernel.lean)及[验证边界](blocks/verification.md) |
| 全规模列数 | [两种程序](columns/verification.md)核验 179 个规模区间、两个共用低频区间和 186 组检验参数，分别覆盖 10,127 和 19,241 个闭区间。另有[无界区间常数和 16 项反向测试](columns/checked.txt) |
| 有限规模列数 | [两种程序](dozen/verification.md)核对 83 个频率区间、65 条切线和 18 个直接界，分别覆盖 12,233 和 25,645 个闭区间，另有[十项反向测试](dozen/checked.txt) |
| 隐藏一次缺席信息 | [两种程序](hidden/verification.md)核算 2,239 个叶节点，另有[无界区间的常数核验和九项反向测试](hidden/checked.txt) |
| 真实下确界与部分删行 | [两种程序](intrinsic/verification.md)核算 16,018 个闭矩形以及覆盖高阶并的尾界，另有[端点与故障测试](intrinsic/checked.txt) |
| 截断熵与近重合 | [有理数](collision/clipped.txt)和[整数](collision/direct.txt)程序分别检查 24,500 和 4,652,360 个闭矩形。另见[带标签的例子](collision/examples.txt)和[列变换穷举](collision/exhaustive.txt) |
| 密度定理 | [正向](envelope/verify.txt)与[反向](envelope/exact.txt)核验 19,401 个叶节点和 262,605 个小维数列表。分区分别有 25,920 和 23,328 个组合，逐项[交叉核对](envelope/challenge.txt) |
| 1/24 稿 | [正向](projection/verify.txt)与[反向](projection/exact.txt)核验 9,934 个叶节点、262,605 个小维数列表及 480 种区间组合。另有[故障测试](projection/challenge.txt)和[生成元投影穷举](projection/exhaustive.txt) |
| 1/23 稿 | [正向](multiple/verify.txt)和[反向](multiple/exact.txt)核验 8,490 个叶节点、262,605 个小维数列表。另有[故障测试](multiple/challenge.txt)和[逐族计数](multiple/cubes.txt) |
| 1/22 稿 | [正向](paired/verify.txt)和[反向](paired/exact.txt)核验 4,283 个叶节点、262,605 个小维数列表。[故障测试](paired/challenge.txt)和[直接计数](paired/cubes.txt)检查了实现与公式 |
| 九个点 | 两种程序核对 [161,994,113 个列表](small/verify.txt)，另有[最后四个截面的枚举](small/tails.txt) |
| 1/21 稿 | 3,746 个叶节点及 262,605 个小维数列表经[正向](flexible/verify.txt)和[反向](flexible/exact.txt)核验，另有[故障测试](flexible/challenge.txt)和[逐族计数](flexible/cubes.txt) |
| 1/20 稿 | 17 张表、5,151 个叶节点、262,605 个小维数列表，见[正向](joint/verify.txt)与[反向](joint/exact.txt)记录。另有[指定坐标与逐行扣减测试](layers/edges.txt) |
| 1/19 稿 | 5 张表、1,136 个叶节点、六维和七维共 262,605 个列表，经两套有理数程序核验。另见[跨层逐边枚举](layers/edges.txt) |
| 1/18 稿 | 4 张表、875 个叶节点、2,714 个列表，经两套有理数程序核验。另见[逐边枚举结果](boundary/explore.txt) |
| 1/17 稿 | 10 张表、930 个叶节点、2,714 个六维生成元类列表、各分支的有理数运算 |
| 有限规模下界 | 11 个分支中的 4,924 对向量，另用整数程序复核 9,536 个有序对和 911,000 对并集分解 |
| 熵不等式 | [独立核心复算](audit/entropy/core.txt)、[报告](audit/entropy/report.txt)、[矩区间](audit/entropy/moments.txt)、[反向测试](audit/entropy/challenge.txt) |
| 引用的计算 | [Long 检查器交叉核验](density/check_upstream.py)与 [Dumitru 完整复算日志](finite/dumitru-replay.txt)、[独立 C 复算日志](finite/dumitru-independent.txt) |

程序核验的是有限计算部分。组合论和熵不等式的推导见证明，各篇研究稿引用了近期预印本的引理和命题。请按链接中的版本复核。

## English guide

These research drafts give partial results on Frankl’s union-closed sets conjecture. They have not undergone human peer review. The [geometric audit](audit/density-zh.md) gives written proofs of the steps taken from Long v2, with [selected lemmas verified in Lean](formal/README.md). The finite-size argument uses Dumitru v2, Propositions 2.2 and 2.3. The [entropy audit](audit/entropy-zh.md) traces the proof through Shao–Zhou v1 and includes [new numerical checkers](audit/entropy/README.md). Dumitru’s Lean project retains an explicit `EntropyInputs` hypothesis. The [909 separately checked statements](formal/README.md) cover the quantitative binary entropy bound, the two reductions from pointwise tests to bounds for column distances, selected lemmas and the full finite signal, shared-threshold and representative count theorems. The other proofs still include written arguments.

- A [653-member lower bound without a fifteen-point exclusion](rows/fifteen.md) revisits the total entropy bound after individual ceilings decrease. This argument excludes sizes through 651 on fifteen columns and does not address larger sizes on that ground.
- An [alternative proof through fourteen points](rows/fourteen.md) uses 120 patterns on the last six columns and excludes all 216 remaining odd sizes by entropy. It also gives size ceilings of 2,545 for odd and 2,532 for even strict counterexamples on sixteen points, counting the empty row.
- The [conditional 701-member bound](rows/lift.md) raises the third-largest degree to 350. It increases the sampling weight of the empty row and uses contributions from other positions to bound one conditional entropy at a time. See the [rational audit](rows/lift-audit.txt) and [verification guide](rows/verification.md#extension-to-701).
- The [conditional 685-member bound](rows/eighth.md) rules out 16 more odd sizes and gives third-largest degree at least 342. It uses the probability of an all-zero prefix to choose between seven and eight free positions. See the [triple](rows/eighth-exact.txt) and [suffix](rows/eighth-suffix.txt) transcripts.
- The [conditional 653-member bound](rows/weighted.md) excludes the next six odd sizes and gives third-largest degree at least 326. See the [arithmetic and scope](rows/verification.md) and the [separate counts for internal restrictions](free/trace.md).
- An [alternative proof through thirteen points](rows/small.md) uses four density tables, the column estimate and five free positions. It removes the earlier small-ground input through thirteen, including the historical case trees. The conditional fifteen-point exclusion still has outside inputs.
- The [conditional 641-member lower bound](rows/range.md) now starts with the fourteen-point theorem. It proves the 601-member bound before using the conditional fifteen-point exclusion. See the [checker](rows/range.cjs) and [upstream audit](rows/upstream.md).
- The [binary entropy remainder](rows/golden.md) gives a two-variable correction and encloses its best coefficient for the stated form within $10^{-18}$. The [Lean proof](formal/Frankl/GoldenPair.lean) includes the equality cases of the Chase–Lovett inequality and the averaged estimate.
- [Free sets through 900 rows](free/README.md) shows that in any strict counterexample of this size every choice of columns contains a subset of at least half its size containing no nonempty member. Every 18 columns contain a free ten. Through 770 rows every 16 contain a free nine. The proof includes its own local exclusions and [two rank computations](free/verification.md).
- The [two-downset estimate](envelope/lines.md) proves the large-parameter bound and nine rational section bounds directly from finite intersection-closed families in Lean.
- [Density and rigidity](envelope/README.md) proves a strict majority at augmented cube density at least $127947/3200000<1/25$, with partition algebras as the only exception. It includes increasing positive weights. The [1/17 note](density/README.md), [1/18 note](boundary/README.md), [1/19 note](layers/README.md), [1/20 note](joint/README.md), [1/21 note](flexible/README.md), [1/22 note](paired/README.md), [1/23 note](multiple/README.md) and [1/24 note](projection/README.md) give earlier stages of the argument. A [separate small-dimension proof](small/README.md) couples the later sections via a minimal nonempty row.
- [A finite-size frequency bound](finite/README.md) adds $40420/(347071\ln N)$ to Dumitru’s constant, capped at $1/2$. It uses up to five coordinates and a submodular score for the cross-unions.
- [Near collisions and the size-to-column ratio](collision/README.md) gives a baseline near $6.224668907$ with a limiting correction coefficient above $22.2925$ in any growing sequence of strict counterexamples. The argument uses a [label extension](collision/labels.md), [unmarked returns](collision/returns.md) and a [clipped entropy inequality](collision/clipped.md). There is no explicit size cutoff.
- [Intrinsic rates and partial deletion](intrinsic/README.md) gives a conditional asymptotic rate at the unknown infimum $c<1/2$, a fractional Hamming bound and a stronger count for some strict counterexamples. It includes a [sharp variance correction](intrinsic/variance.md) for two or three independent factors in the specified ranges. The proof does not invoke Dumitru's numerical inequalities.
- [An explicit bound from one hidden omission](hidden/README.md) gives $p^*>\alpha+.26\ln(.6L+.4)/L$ for $L=\ln N$ and $\alpha=701604297/1735355000$. It uses a [hidden-label entropy comparison](hidden/labels.md), a sharp three-column estimate and [seven checked trees](hidden/verification.md). The [tail proof](hidden/calculation.md#4-unbounded-interval) corrects an earlier sign error below the baseline without changing the bound.
- [Finite bounds on the number of columns](dozen/README.md) proves $m>1+R D_0$ for a strict counterexample with $m$ rows, where $D_0$ dominates the distinct nonzero column count. The coefficients are 12 through 4,096 rows, 11 through 10,000 and 10 through 32,768. The [pair comparison](dozen/pair.md) is verified in Lean. The proof uses no previous size bound or numerical input from Dumitru or Shao–Zhou.
- [A column bound at every size](columns/README.md) gives $m>1+(1+1/(1-2p))D_0$ at $p=\alpha+.262\ln(1+L^2/(2L+40))/L$. It uses the hidden-label comparison, the [three moment bounds](formal/Frankl/Moments.lean) and a [discount for almost full rows](columns/tail.md). For a million rows it gives at most 123,225 distinct nonzero columns.
- [A size bound from maximal columns](blocks/README.md) gives $\log_2 m\le\kappa b^2+b\log_2 6$ for $b$ distinct maximal columns under a half cap, with $\kappa=1-h_2(1/4)$. The [asymptotic coefficient](blocks/forecast.md) is at most $\kappa/4<.047180469$. The proof also covers arbitrary partitions of the ground under the analogous block cap.

- [Four-point uniform couplings](coupling/README.md) gives an entropy comparison simultaneously for all retained orders, with an explicit allowance for nonclosed supports. The [finite transfer](coupling/transfer.md) gives $\log_2 K+D_{\rm KL}>\eta^2\log_2 m/32$ for approximating the uniform row of a counterexample of maximum frequency $1/2-\eta$ by $K$ products of uniform factors on at most four points under the stated partition condition. Run `bash coupling/verify.sh` to replay both enumerations.

- [A frequency bound from short signals](signals/README.md) obtains $0.42024650111937058-o(1)$ when $I(X;B)=o(\ln N)$ and the signal makes each point either absent or at least half frequent. The [pointwise comparison](signals/scalar.md) attains Jiang's endpoint. [SignalFamily](formal/Frankl/SignalFamily.lean) proves the finite results from union closure in Lean, including an unconditional bound of $0.38288525996679779$ that is weaker than the resampling bounds.

- [Common thresholds](common/README.md) give $\log_2 k+D_{\mathrm{KL}}(p\Vert Q)\ge(1/h(1/2-\eta)-1)\log_2 N$ for the stated model when $p^*\le1/2-\eta$. Without a model assumption, a [count below the maximal columns](common/columns.md) gives $n-b\ge(\log_2 N-b)^2/[(1-h(1/4))b]$ for $\log_2 N>b$ and $p^*\le1/2$. [Lean and test coverage](common/verification.md).

Run the [50 Python commands above](#reproduction) with Python 3.10 or newer. They use only the standard library and require no network access. They verify the finite certificates. The second verifier for the all-size bound needs GMP. Additional C++20 checks cover the eight-bit first-section lists and all nonempty intersection-closed families through dimension five. The analytic arguments and dependence on earlier work are explained in each note.

## Citation

Huang, S. (2026). *Partial results on Frankl's union-closed sets conjecture* (Version snapshot-2026-12-28) [Technical note]. Zenodo. [https://doi.org/10.5281/zenodo.25703331](https://doi.org/10.5281/zenodo.25703331)

[下载 BibTeX / Download BibTeX](https://shenhuang343.github.io/frankl/Frankl-Zenodo.bib) · [CITATION.cff](CITATION.cff) · [GitHub 快照 / Release](https://github.com/shenhuang343/frankl/releases/tag/snapshot-2026-12-28)

引用这份快照时请使用上面的版本 DOI。引用整个项目时可使用[全部版本的 DOI](https://doi.org/10.5281/zenodo.25703330)。

Use the version DOI above to cite this snapshot. For the project as a whole, use the [DOI for all versions](https://doi.org/10.5281/zenodo.25703330).

引用具体结论时，请注明稿件标题、所用定理或章节及版本。打开证明文件，按 `y` 将当前链接固定到该次提交，再复制地址。引用条件下界时，请同时列明所用前提。

To cite a result, give the note title, theorem or section, and a link to the exact revision. Open the note on GitHub and press `y` to get a permanent link. For conditional bounds, include the assumptions.
