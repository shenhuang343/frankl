# Frankl 并封闭集猜想的部分结果

[English overview](README.md) · [论文目录与全文](https://shenhuang343.github.io/frankl/publications.html) · [中文导读](https://shenhuang343.github.io/frankl/zh.html) · [英文技术说明（24 页）](https://shenhuang343.github.io/frankl/Frankl-union-closed-sets.pdf) · [一页摘要](docs/Frankl-Shenhao-Huang.pdf) · [复算](#reproduction) · [Lean 4 / Mathlib](formal/README.md) · [引用](#citation)

**[全部 15 篇 Hexagon 预印本](#hexagon-preprints)** · [四分之一界](https://hexagonmath.org/2612.12139v1) · [两个重叠三元集与 137 集下界](https://hexagonmath.org/2612.12136v1) · [七个标记的极值](https://hexagonmath.org/2612.12142v1) · [固定元素对](https://hexagonmath.org/2612.12137v1) · [指定元素频率](https://hexagonmath.org/2612.12138v1)

**此前成果** · [731 集下界](https://hexagonmath.org/2612.10847v1) · [低于 4% 的密度阈值](https://hexagonmath.org/2612.10095v1) · [15/8 平均大小判据](https://hexagonmath.org/2612.11168v1) · [Ellis 猜想 11](https://hexagonmath.org/2612.10844v1) · [Chase–Lovett 余项](https://hexagonmath.org/2612.10038v1)

**Shenhao Huang with Codex** · [ORCID 0009-0009-0442-9959](https://orcid.org/0009-0009-0442-9959) · 研究稿 · 2026 年 12 月 · [Zenodo DOI](https://doi.org/10.5281/zenodo.25703331)

给定有限个互不相同的有限集，其中至少一个非空，且任意两个集合的并仍在其中。是否总有一个元素出现在至少一半的集合中？这就是 Frankl 猜想（弗兰克尔猜想），也称并封闭集猜想、并闭集猜想或并封闭集族猜想。**一般情形仍未解决。** 这些由 AI 辅助撰写的研究稿尚未经独立人工同行评审。

## 按研究问题查找

| 研究方向 | 主要结论与证明 |
| --- | --- |
| 反例至少有多少个集合？ | 从 [653 集](https://shenhuang343.github.io/frankl/counterexample.html) 经 [701 集](https://shenhuang343.github.io/frankl/frankl-projections.html) 到 [731 集](https://shenhuang343.github.io/frankl/frankl-731.html)。这里数的是集合，底集大小另见[十四点证明](rows/fourteen-zh.md)。 |
| 哪些条件保证出现高频元素？ | [略低于 4% 的立方体密度阈值](https://shenhuang343.github.io/frankl/density.html)和 [Reimer 下界加 15/8 的平均大小判据](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html)分别限制集合数和平均集大小。 |
| 如何判定 Frankl 完备族（FC 族）？ | 从 [Poonen 判据与网络流](https://shenhuang343.github.io/frankl/frankl-flow.html)入手，再看线性超图的[精确平均度](https://shenhuang343.github.io/frankl/fc-exact-average.html)、[阈值算法](https://shenhuang343.github.io/frankl/fc-computable.html)和[极小完备族](https://shenhuang343.github.io/frankl/fc-minimal.html)。 |
| 布尔立方体的边等周不等式有多稳定？ | [Ellis 猜想 11](https://shenhuang343.github.io/frankl/ellis-stability.html)研究边界接近下界时，集合离最近的子立方体有多远。 |
| 如何改进并封闭集族的熵估计？ | 查看 [Chase–Lovett 二元熵余项](https://shenhuang343.github.io/frankl/entropy-remainder.html)、[Lean 证明范围](https://shenhuang343.github.io/frankl/entropy.html)和[元素频率下界](signals/README.md)。 |

## 研究进展

**[Frankl 完备性的流判据与有限见证](https://shenhuang343.github.io/frankl/frankl-flow.html)** · [12 页英文研究稿](docs/frankl-flow-v1.pdf) · [TeX 源码](docs/frankl-flow-v1.tex) · [稿件对应的证明与代码](https://github.com/shenhuang343/frankl/tree/015caef9fbef80fe93170ea751bf0346d97194d76c3f5e2019fd632631970c64) · [复算说明](fc/verification.md#flow-preprint)

**任意指定集合族的 Frankl 完备性判据** · [中文证明](fc/proof-zh.md) · [英文证明](fc/README.md) · [Lean 等价定理](formal/Frankl/FaceNetwork.lean) · [算法和整数证书](fc/algorithm.md) · [核验范围](fc/verification.md)

**[内部密度 31/128 的完备性判据](fc/thirty-one-zh.md)**。五列起，内部并达到标记立方体的 $31/128$ 即可保证完备性。若计算并封闭族本身的内部行，密度在 $[31/128,1/4)$ 内就能保证**严格多数**。[Lean](formal/Frankl/ThirtyOneDensity.lean) · [密度空档](formal/Frankl/ThirtyOneGap.lean) · [精确核验](fc/verification.md#density-at-31128)

**[固定两列时的逐维精确阈值](fc/pair-optimum-zh.md)**。对每个 $n\ge2$，在 $n$ 个标记元素上，Frankl 完备性失败时含固定两列的内部并最多为 $\lfloor L2^{n-2}\rfloor$ 个，$L=0.8447440417156256\ldots$。给出[全部极值投影](fc/pair-models-zh.md)及[十一列以内](fc/pair-finite-zh.md)和[十二至十七列](fc/pair-second-zh.md)的计数。[Lean](formal/Frankl/PairAll.lean) · [核验](fc/verification.md#the-exact-fixed-pair-threshold)

**[固定两列时的最大失败比例](fc/pair-limit-zh.md)**。给出常数 $L=0.8447440417156256\ldots$，对每个 $n\ge5$ 都构造出含固定两列的内部并恰有 $\lfloor L2^{n-2}\rfloor$ 个的失败例子。[433/512 判据](fc/pair-433-zh.md)给出十二列以内的匹配上界。最大失败比例有极限，位于 $[L,433/512]$。[Lean](formal/Frankl/PairLargest.lean) · [核验](fc/verification.md#the-fixed-pair-limits) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-fixed-pair.html)

**[固定两列的充分比例降至 217/256](fc/pair-density-zh.md)**。九个标记时，含这两列的内部并集最少需要 **109** 个才能保证完备性。十个标记时恰需 **217** 个。[Lean](formal/Frankl/PairDensity.lean) · [流证书核验](fc/check_pair_density.py)

**[含固定两列的面只需覆盖 55/64](fc/pair-face-zh.md)**。这个条件足以保证每个并封闭扩张里都有某个标记至少出现一半。八列时恰需 55 个这样的内部并集。[Lean 总定理](formal/Frankl/PairFiftyFive.lean) · [整数核验](fc/check_pair_face.py)

**[七列的精确极值](fc/seven-density-zh.md)**。七列不完备族至多 **28 行**，取等族只有一个同构类。允许标记列恰好出现一半时，内部恰好 28 行有七个同构类，29 至 31 行必有一列严格过半。上界穷举和允许取半时的分类均未在 Lean 中形式化。[C++ 穷举](fc/check_seven_density.cpp) · [整数证书](fc/seven_density.weights) · [七份扩张](fc/check_seven_traces.py) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-seven-marks.html)

**[Blok 的两三元集问题与最小规模](fc/overlap-size-zh.md)**。若只有两个三元集 $abc,abd$，且四个标记均低于一半，至多九个元素时无解。允许 10、11、12 个元素时最少分别需要 **201、153、137 行**。[有限修正及全部取等族](fc/overlap-zh.md) · [外部频率与 Frankl 等价式](fc/overlap-exterior-zh.md) · [Lean 总定理](formal/Frankl/NearFrontier.lean) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-two-triples.html)

**[五列起的四分之一端点和内部结构分类](fc/endpoint-zh.md)**。至少五列时，只要内部并占幂集的比例达到四分之一，就能保证每个并封闭扩张里都有标记列至少出现一半。五、六列的解析证明都已形式化。标记列均不严格过半时，删去自由列后至多余四列，内部族只有四类形状。[Lean 主定理](formal/Frankl/SharpQuarter.lean) · [分类](formal/Frankl/QuarterProduct.lean) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-quarter.html)

**[Frankl 完备性的四分之一界](fc/quarter-zh.md)**。只要至少两列上的内部并占幂集的比例超过四分之一，就保证每个并封闭扩张中都有标记列至少出现一半。二至四列时，恰好四分之一可能不够。若扩张自身的内部密度严格介于四分之一和二分之一之间，必有标记列严格过半。[Lean](formal/Frankl/FourthDensity.lean) · [精确核验](fc/check_quarter.py)

**[内部密度 39/148 保证 Frankl 完备性](fc/census-zh.md)**。取至少两个标记列，统计由给定集合取并且完全落在标记列内的集合，包括空并。只要占标记列幂集的比例达到 39/148，每个并封闭扩张中都有某个标记列至少出现一半。扩张自身的内部密度落在 $[39/148,1/2)$ 时，有标记列严格过半。[Lean](formal/Frankl/TripleDensity.lean) · [有理恒等式表](fc/triple-identities.md)

**[九倍下界和全部取等结构](fc/ninefold-zh.md)**。固定内部行为单点块和至少两对列的所有整块并。让某一对的一端取最小正差值，其余标记列恰好取半。最少行数为内部行数的九倍，最少新增两列，两者能同时达到。[Lean 最优界](formal/Frankl/FreshMinimum.lean) · [取等分类](formal/Frankl/RayRigidity.lean) · [实例](fc/check_ninefold.txt)

**[所有标记列同时取半](fc/neutral-zh.md)与[统一倍数的完整分类](fc/multipliers-zh.md)**。固定内部行时，若有扩张使所有标记列至多出现一半，就有扩张使它们同时恰好出现一半。对 $n\ge1$ 个标记列，在所有满足前提的内部族上统一实现短行条件允许的整数差值，最小倍数为 $2^{n-1}$。[Lean 分类](formal/Frankl/UniversalCriterion.lean) · [算例](fc/multiplier_examples.txt)

**[逐列精确指定差值](fc/bias-zh.md)**。并封闭族不完备当且仅当任意同奇偶性的整数向量都能实现为各标记列的出现行数减去缺失行数，同时保持内部族不变。若 $n\ge13$，总共 $n^2+1$ 列足以同时实现全 $-1$。[Lean 定理](formal/Frankl/ExactBias.lean) · [构造器](fc/bias.py) · [两个 17 列例子](fc/signed_seven.txt) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-frequencies.html)

**[固定内部族时严格多数的充要判据](fc/atoms-zh.md)**。一次短行删除检查和一次完备性测试，即可判定能否保持指定的全部内部行不变，让所有标记列至多出现一半。若能，至多用 $n^2+3$ 个新列即可。[Lean 等价定理](formal/Frankl/PatternCriterion.lean) · [5,100 个小例核验](fc/check_atoms.txt)

**[内部密度达到 11/40 即完备](fc/sections-zh.md)**。结论适用于至少两列的任意标记立方体。若扩张实际的内部密度落在 $[11/40,1/2)$，必有标记列严格过半。[44 个恒等式](fc/section-identities.md) · [Lean 分类](formal/Frankl/SectionEquality.lean)

**[内部密度 5/18 与取等分类](fc/prices-zh.md)**。若给定行的所有并填满某个至少两列的标记立方体的 $5/18$ 以上，每个并封闭扩张都至少有一个标记列出现一半以上。若这些列没有严格过半的，扩张的内部密度只能为 $1$ 或 $1/2$，内部族只能是完整立方体、缺一列或恰有一对总是同时出现的列。[分类证明](fc/equality-zh.md) · [18 个恒等式](fc/identities.md) · [Lean](formal/Frankl/MarkedGap.lean)

**[内部密度达到 17/60 即完备](fc/density-zh.md)**。给定行的所有并若填满某个至少两列的子立方体的 $17/60$ 以上，则在每个并封闭扩张中，这组列里都有一列出现至少一半。在 $7+k$ 列上有 $27\cdot2^k+1$ 行的不完备族。[Lean 定理](formal/Frankl/UnionDensity.lean) · [构造](formal/Frankl/SevenObstruction.lean) · [小维数核验](fc/verification.md#internal-density)

**[两个有限计分规划夹住平均度阈值](fc/bracket-zh.md)**。两个最优值收敛到同一阈值。三元族的两边首次在分母 61 时相等，从 87 起始终相等。[Lean 上界](formal/Frankl/FloorMinimum.lean) · [整数证书](fc/verification.md#two-finite-programs)

**[减小指定误差所需的规划规模](fc/relative-zh.md)**。固定元数 $k$，把线性族平均度阈值算到误差 $\varepsilon$，至多需要 $\exp(O_k(1/\varepsilon))$ 个变量和约束。[Lean 定理](formal/Frankl/UniformGrid.lean) · [核验范围](fc/verification.md#relative-margins)

**[一个单变量计分函数刻画线性族平均度阈值](fc/shares-zh.md)**。只需一个非负超可加函数，逐行计分即可。含 $M$ 个变量的有限规划随 $M$ 增大收敛到同一最小值。[Lean 最小值](formal/Frankl/ScalarPrice.lean) · [有限规划](formal/Frankl/FinitePrices.lean) · [核验范围](fc/verification.md#independent-weights)

**[任意 $k\ge3$ 的线性族平均度阈值都可计算](fc/computable-zh.md)**。给定绝对误差，可构造满足要求的有限有理线性规划。固定 $k$ 时，最坏规模为 $\exp(O_k(a\log a))$，其中 $a$ 与误差的倒数成正比。[Lean 双边估计](formal/Frankl/MeanInterval.lean) · [生成规划](fc/weight_program.py) · [核验范围](fc/verification.md#computing-the-threshold) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-computable.html)

**[线性四元族只要 $419n\le740m$ 就完备](fc/quad-zh.md)**。219 点的不完备实例把阈值限制在宽度小于 $0.00002431$ 的区间。另有五、六、八元的改进。[Lean 区间定理](formal/Frankl/NewSmall.lean) · [精确复算](fc/check_quads.txt) · [核验范围](fc/verification.md#small-uniformities)

**[精确上确界的 Lean 证明](formal/Frankl/ExactAverage.lean)** 覆盖 $k\ge7$ 且 $\binom{k}{2}\mid 2^{k-1}-1$ 的所有情形，含 $\tau_7=95025/9068$ 和 $\tau_{19}=1053461539790709/72335739415$。[直接构造](fc/lift-zh.md) · [核验范围](fc/verification.md#sharpness-in-lean)

**[一类线性集合族的精确平均度阈值](fc/central-zh.md)** 给出 $\tau_7=95025/9068$，以及 $k\ge7$、$\binom{k}{2}\mid 2^{k-1}-1$ 时的一般公式。每个允许的规模都有连通的极小完备实例。[Lean 充分性](formal/Frankl/CentralArithmetic.lean) · [全部 13,575 个七元集](fc/seven_uniform.txt) · [独立检查程序](fc/check_seven.py) · [核验范围](fc/verification.md#exact-averages) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-exact-average.html)

**[边上的第二次取整修正](fc/second-zh.md)** 使平均度充分界与真实阈值相差 $O(k^2/32^k)$，每个 $k\ge5$ 都比第一次修正严格更强。[Lean 充分性](formal/Frankl/SecondBound.lean) · [逐项误差估计](formal/Frankl/RateControl.lean) · [下界的条件判据](formal/Frankl/BalancedEnergy.lean) · [核验范围](fc/verification.md#second-correction)

**[线性族平均度阈值的渐近公式](fc/integer-zh.md)** 给出上一版误差的主项。扣除取整修正后，充分界与不完备族平均度上确界的差为 $O(1/(k8^k))$。八元族的区间宽度小于 $10^{-8}$。[Lean 充分界](formal/Frankl/OptimalPlan.lean) · [有限例子](fc/integer_lifts.txt) · [核验范围](fc/verification.md#integer-correction)

**线性四元族的平均度达到 $34/15$ 就完备，每个 $k\ge5$ 的平均度条件也有改进** · [中文证明](fc/threshold-zh.md) · [Lean 二次型判据](formal/Frankl/RayleighPrice.lean) · [一般上界](formal/Frankl/OptimalShift.lean) · [核验范围](fc/verification.md#average-degree)

**三元族不完备时，十二个新点足以见证** · [中文证明](fc/triples-zh.md) · [任意多个分量的 Lean 构造](formal/Frankl/TwelvePoints.lean) · [分类复算与核验范围](fc/verification.md#triple-extensions)

**不完备时，原点和新点合计至多 $n^2+1$ 个就能见证失败** · [中文证明与更紧上界](fc/witness-zh.md) · [Lean 主定理](formal/Frankl/SmallWitness.lean) · [17 点例子](fc/seventeen.py) · [核验范围](fc/verification.md#finite-extensions)

**最大度数达到必要下界时，两个简化测试仍可同时严格通过却不完备** · [证明](fc/degree-zh.md) · [Lean 定理](formal/Frankl/MixedCounts.lean) · [具体例子和核验范围](fc/verification.md#degree-counterexamples)

**任意大的极小完备族** · [每个 $k\ge4$ 的确定性构造](fc/critical-zh.md) · [等号情形的刻画](formal/Frankl/TightCriterion.lean) · [核验范围](fc/verification.md#minimal-systems) · [预印本与引用](https://shenhuang343.github.io/frankl/fc-minimal.html)

**每个固定的 $k\ge4$ 都存在没有小完备子族的完备生成族** · [中文证明](fc/sparse-zh.md) · [局部网络](fc/components-zh.md) · [Lean 证明范围](fc/verification.md#sparse-systems)

**每个 $k\ge4$ 都有通过 Morris 和 Vaughan 简化测试却不完备的等大小生成族** · [中文证明](fc/uniform-zh.md) · [全体 $k$ 的 Morris 反例](formal/Frankl/UniformFailure.lean) · [七点同时反例](formal/Frankl/Vaughan.lean) · [核验范围](fc/verification.md#uniform-generators)

**密度阈值** · [17 页英文预印本](https://shenhuang343.github.io/frankl/frankl-density-v1.pdf) · [摘要和源码](https://shenhuang343.github.io/frankl/density.html) · [BibTeX](docs/frankl-density-v1.bib) · [RIS](docs/frankl-density-v1.ris)

**反例至少含 653 个集合** · [12 页英文预印本](https://shenhuang343.github.io/frankl/frankl-653-v1.pdf) · [摘要和源码](https://shenhuang343.github.io/frankl/counterexample.html) · [BibTeX](docs/frankl-653-v1.bib) · [RIS](docs/frankl-653-v1.ris)

**[反例至少含 701 个集合，十六列极小反例删两列至少损失 17 行](https://shenhuang343.github.io/frankl/frankl-projections.html)** · [19 页英文研究稿](docs/frankl-projections-v1.pdf) · [TeX 源码](docs/frankl-projections-v1.tex) · [论文引用版本的代码和证书](https://github.com/shenhuang343/frankl/tree/7eae5bef290ca57fe8a057e341245ee8175aaf35fe9df0231cfe422629d2de79)

**[平均大小判据达到 15/8](average/weighted-zh.md)**。含非空行的并封闭族若有 $w/m\le\tfrac12\log_2m+15/8$，则有一列至少出现一半。731 行的假想反例总大小至少为 4,848，缺空集时至少为 4,856。[Lean 证明](formal/Frankl/FifteenEighths.lean) · [90 条局部估计的核验范围](average/verification.md#fifteen-eighths) · [预印本与引用](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html)

**[内部条件下的精确平均大小](average/refinement-zh.md)**。对满足内部条件、至少十行的并封闭族，去掉密度限制后，$w/m-\tfrac12\log_2m$ 的下确界为 $14/15+\tfrac12\log_2(16/5)$。[定量稳定性定理](average/concentration-zh.md)给出接近最优值时绝大多数行所在的子立方体。[Lean](formal/Frankl/MeanConcentration.lean) · [90 条局部估计和核验说明](average/verification.md#refinement) · [预印本与引用](https://shenhuang343.github.io/frankl/frankl-internal-mean.html)

**[常数为 11/6 的平均大小判据](average/adjacent-zh.md)**。有非空行的并封闭族如果满足 $w/m\le\tfrac12\log_2m+11/6$，则有元素出现在至少一半的行中。731 行假想反例的总大小下界升至 4,818，缺空集时升至 4,825。[Lean 证明](formal/Frankl/ElevenSixths.lean)沿用[原有 50 条局部估计](average/verification.md#eleven-sixths)。

**[常数为 9/5 的平均大小判据](average/signed-zh.md)**。若有非空行的并封闭族满足 $w/m\le\tfrac12\log_2m+9/5$，则有元素出现在至少一半的行中。731 行的假想反例需要总大小至少 4,794，缺空集时至少 4,801。[Lean 归约](formal/Frankl/NineFifths.lean)使用 [50 条另由证书核验的局部估计](average/verification.md#nine-fifths)。

**[极限密度分类和一系列区间的最优界](average/spectrum-zh.md)**。在内部条件下，若行数趋于无穷且 $((s+4)m-2w)/2^s$ 趋于 $2/3$，密度的可能极限恰为 $5/16,21/64,85/256,\ldots$ 与 $1/3$。[分类定理](formal/Frankl/FourLimits.lean)和[最优区间界](formal/Frankl/PlateauValues.lean)均已在 Lean 中证明，无外部证书假设。

**[一列密度下的最优平均大小界](average/profile-zh.md)**。在内部条件下，密度 $5/16$ 的族在 Reimer 下界上方的差值下确界为 $14/15+\tfrac12\log_2(16/5)$。[无穷序列定理](formal/Frankl/DyadicDensity.lean)的 Lean 证明不依赖外部证书。[将首项扩展到密度至少五分之一](average/endpoint-zh.md)使用[八条局部估计](average/verification.md#sharp-densities)。

**[平均大小判据提高到 7/4](average/quarter-zh.md)**。在 731 行处，反例总大小须至少为 4,757，缺空集时至少为 4,764。[Lean 归约](formal/Frankl/QuarterTest.lean)使用 [24 条由证书核验的局部估计](average/verification.md#seven-quarters)。[三元行计数与取等条件](average/triples-zh.md)有独立的 Lean 证明。

**[平均大小判据提高到 1.71](average/sharp-zh.md)**。满足内部条件且至少有五行的并封闭族，平均大小减去 Reimer 下界的最小值是 $3-\tfrac12\log_2 6$。等号族只有一种。Lean 归纳显式假设了五条局部估计，由 556 个有理数证书叶节点核验。[等号分类](formal/Frankl/SixUnique.lean) · [核验范围](average/verification.md#the-six-row-minimum)

**[Frankl 猜想在 Reimer 平均大小下界附近成立，附加常数为 8/5](https://shenhuang343.github.io/frankl/frankl-average.html)** · [15 页英文研究稿](docs/frankl-average-v1.pdf) · [TeX 源码](docs/frankl-average-v1.tex) · [中文证明](average/levels-zh.md) · [引用版本的代码和形式化证明](https://github.com/shenhuang343/frankl/tree/b9f114a64c9e790c19724d04522aef0ea55107f3b2d584a020aedac24547c4bf)

从极小反例入手，可先读[十四点的另一证明](rows/fourteen-zh.md)、[653 行推导](rows/fifteen-zh.md)、[685 行推导](rows/seventh-zh.md)、[701 行推导](rows/ten-zh.md)和[不调用十五点排除定理的 731 行推导](rows/band-zh.md)。若关注香农熵方法，[二元熵余项](rows/golden-zh.md)有完整的 Lean 证明。[短标签估计](signals/proof-zh.md)给出了另一种带条件的频率下界。

| 主要结果 | 中文 | English | 核验 · Checks |
| --- | --- | --- | --- |
| 补入空集后密度至少 4%，除分划代数外均有严格多数 | [密度界](envelope/proof-zh.md) | [4% density threshold and the partition algebra exception](envelope/README.md) | [证书](envelope/tables/) |
| Chase–Lovett 不等式的定量余项，最优系数区间宽度为 $10^{-18}$ | [二元熵](rows/golden-zh.md) | [Chase–Lovett remainder and bounds on the optimal coefficient](rows/golden.md) | [Lean 4](formal/Frankl/GoldenPair.lean) |
| 后续预印本，唯一非退化对角接触点与宽度为 $10^{-22}$ 的系数区间，尚未形式化或独立审阅 | [中文导读](https://shenhuang343.github.io/frankl/zh.html#entropy) | [Sharp remainder](https://shenhuang343.github.io/frankl/entropy-remainder.html) | [有理数复算](docs/check_contact.py) |
| 在所列熵前提下，1,000 个成员中至少 462 个含有同一元素 | [频率下界](hidden/proof-zh.md) | [Finite-size frequency bounds under entropy assumptions](hidden/README.md) | [复算](hidden/verification.md) |
| 至多 14 个互异非零关联列的另一证明 | [十四点](rows/fourteen-zh.md) | [Alternative proof through 14 points](rows/fourteen.md) | [枚举](rows/fourteen.md#reproduction) |
| 全局极小反例的每个方向都有两个真基行，覆盖其余所有满度或只差一次满度的列，且同时严格包含至少两个不同基行 | [两个基行的覆盖](rows/cover-zh.md) | [Two covering bases](rows/cover.md) | [Lean](formal/Frankl/TwoBases.lean) · [检查](rows/verification.md#two-covering-bases) |
| 若三点度数至多为一半，其余至少低四次，则可在至多增加七行内得到严格反例，要求含空集且至少十行 | [三点补全](rows/three-marks-zh.md) | [Three-mark completion](rows/three-marks.md) | [Lean](formal/Frankl/ThreeMarks.lean) · [检查](rows/verification.md#three-mark-completion) |
| 若全局极小反例恰有三个满度点，则它们的每个方向至少有七条完整边，其中至少四条经过指定的另一个满度点 | [投影与生成行](rows/signatures-zh.md) | [Projected maxima and generators](rows/signatures.md) | [Lean](formal/Frankl/MinimumProjection.lean) · [检查](rows/verification.md#edge-signatures) |
| 全局极小反例若有恰含五条完整边的方向，则五个基行至少共有八点，两列在遗漏该方向的行上一致 | [五条边的结构](rows/bottom-zh.md) | [Five complete edges](rows/bottom.md) | [八点证明](formal/Frankl/FiveBottom.lean) · [两列证明](formal/Frankl/SidePair.lean) |
| 每个坐标可单独选择上影测试的面，配对可保留所有一步扩张，未覆盖缺位至多各损失一个单位 | [局部配对](rows/matching-zh.md) | [Labelled matchings](rows/matching.md) | [Lean](formal/Frankl/LabelExtension.lean) · [枚举](rows/verification.md#labelled-matchings) |
| 十六列全局极小反例中，删去任意两列至少损失 17 行 | [两次投影](rows/double-zh.md) | [Two deleted columns](rows/double.md) | [复算](rows/verification.md#two-deleted-columns) |
| 并封闭族有非空成员且 $m$ 行的平均大小至多为 $\tfrac12\log_2 m+\tfrac85$ 时，有元素至少出现一半。可先补入空集 | [等高集与奇偶性](average/levels-zh.md) | [Level sets](average/levels.md) | [完整 Lean 证明](formal/Frankl/MeanCriterion.lean) · [复核](average/verification.md#level-sets-and-parity) |
| Ellis 猜想 11 的全部正整数指标，及子立方体距离的最优线性系数 | [二进距离](stability/proof-zh.md) | [Dyadic stability](stability/README.md) | [完整 Lean 证明](formal/Frankl/DyadicWitness.lean) · [核验](stability/verification.md) |
| 对另一族取并保持稳定的平均大小下界 | [相对平均大小](average/relative-zh.md) | [Relative size](average/README.md) | [Lean](formal/Frankl/RelativeSize.lean) · [复算](average/verification.md) |
| 反例至少有 **731** 个成员，第三大度数至少为 **365** | [投影还原与保留散度](rows/band-zh.md) | [731-member proof](rows/band.md) | [复算](rows/verification.md#extension-to-731) · [行函数复核](rows/band-audit.txt) |
| 反例至少有 701 个成员，第三大度数至少为 350，不调用十五点排除定理 | [简化证明](rows/bridge-zh.md) · [701 行](rows/ten-zh.md) · [十五条边](rows/orders-zh.md) · [各层比较](rows/boolean-zh.md) | [Shorter proof](rows/bridge.md) · [701-member proof](rows/ten.md) · [Fifteen edges](rows/orders.md) · [Rank tails](rows/boolean.md) | [复算](rows/verification.md#rank-tails-and-fifteen-edges) |
| 反例至少有 685 个成员，不调用十五点排除定理 | [685 行](rows/seventh-zh.md) · [七条边](rows/stopped-zh.md) | [685-member bound](rows/seventh.md) · [Seven edges](rows/stopped.md) | [复算](rows/verification.md#signed-projections-and-seven-edges) |
| 653 个成员的预印本及其证明 | [653 行](rows/fifteen-zh.md) | [653-member lower bound without the 15-point theorem](rows/fifteen.md) | [复算](rows/verification.md#the-fifteen-column-interval) |
| 早先的 701 行证明依赖十五点排除等外部前提 | [701 行](rows/lift-zh.md) | [Conditional 701-member lower bound](rows/lift.md) | [前提](rows/upstream.md) |
| 不限行数，任意七列中有五列自由，任意十一列中有六列自由 | [自由集](free/seven-zh.md) | [Seven and eleven columns](free/seven.md) | [整数证书](free/seven.txt) · [Lean](formal/Frankl/Eleven.lean) |
| 至多 2,084 行时任意列集中至少一半可以保留为自由列 | [横截集与见证行](free/balance-zh.md) | [A free half through 2,084 members](free/balance.md) | [两套核算](free/balance.txt) · [大列数的 Lean 证明](formal/Frankl/Transversal.lean) |
| 横截数为 $t$，空行处非零的 $d$ 次多项式，其非零行在任一横截集上至少留下 $2^{t-d}$ 个互异投影 | [多项式定理](free/polynomial-zh.md) · [内部计数](free/residues-zh.md) | [Trace polynomials](free/polynomial.md) · [Internal row counts](free/residues.md) | [Lean](formal/Frankl/TracePolynomial.lean) · [四份证书](free/residues.txt) |
| 十列取六列自由至 1,094 行 | [十列取六](free/six_in_ten-zh.md) | [Six free among ten](free/six_in_ten.md) | [整数和有理数核算](free/six_in_ten.txt) |
| 十二列取七列自由至 750 行，十四列取八列至 800 行，另有十三及十六列结论 | [外部行对](free/pairs-zh.md) | [Nested pairs](free/pairs.md) | [两次核算](free/pairs.txt) |
| 7885 条形式化命题通过六种内核检查 | [命题清单](formal/Audit.lean) | [7885 Lean statements checked by six kernels](formal/README.md) | [报告](formal/kernels.json) |

<details>
<summary>更多中文证明与核验入口</summary>

[653 行的另一证明](rows/fifteen-zh.md) · [十四点的另一证明](rows/fourteen-zh.md) · [701 行条件下界](rows/lift-zh.md) · [685 行的全零事件估计](rows/eighth-zh.md) · [653 行的加权估计](rows/weighted-zh.md) · [十三点的另一种证明](rows/small-zh.md) · [二元熵不等式的定量余项](rows/golden-zh.md) · [900 行内的自由集](free/proof-zh.md) · [共用阈值与列数](common/columns-zh.md) · [混合模型](common/proof-zh.md) · [短标签与精确系数](signals/proof-zh.md) · [四列分组与频率](coupling/transfer-zh.md) · [极大列数与行数](blocks/proof-zh.md) · [全规模列数上界](columns/proof-zh.md) · [有限规模列数上界](dozen/proof-zh.md) · [有限规模频率下界](hidden/proof-zh.md) · [隐藏标签的熵估计](hidden/labels-zh.md) · [数值复核](hidden/verification.md)

</details>

**依赖与可信范围。** [密度前提的逐步核验](audit/density-zh.md)从有限集合定义重证了所用的 Long 第 2 版引理 3–5、命题 6 和第 7 节的论证，其中部分步骤有 [Lean 证明](formal/README.md)。第二份证明使用 Dumitru 第 2 版命题 2.2、2.3。[熵前提核验](audit/entropy-zh.md)追到 Shao–Zhou 的原始引理，列出逐步推导和[另写的数值检查器](audit/entropy/README.md)。本项目的 7885 条形式化命题通过了[六种内核检查](formal/kernels.json)。这些核验只覆盖列明的范围。Dumitru 的 [Lean 项目](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/lean#what-is-assumed) 仍以 `EntropyInputs` 为假设。[固定版本的内核重放日志](audit/dumitru-lean.txt)列出了这些输入。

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

## 21. 不限制行数的七列与十一列定理

[中文证明](free/seven-zh.md) · [English proof](free/seven.md) · [证书复算](free/seven.txt) · [Lean 蕴含证明](formal/Frankl/Eleven.lean)

在严格反例中，**任意七列中有五列自由，任意十一列中有六列自由**。自由列集不包含任何完整的非空行。第 12 节的十一列结论假设全族至多 900 行，这里取消了行数条件。

七列结论把每个缺失大集合的正分分摊给必然缺失的小集合，两个程序分别枚举 18,922 个局部模式并核对 3,152,401 个整数分摊项。十一列结论通过八元集上的计数推出。给定七列结论后，Lean 从有限并封闭族定义证明了十一列结论。七列证书的枚举和数值仍在 Lean 外核验。

## 22. 任意列集中至少一半自由的范围扩大到 2,084 行

[中文证明](free/balance-zh.md) · [English proof](free/balance.md) · [整数证书与复算](free/balance.txt)

若严格反例至多有 2,084 行，则任意列集中都有至少一半的列组成自由集。此外，1,128 行内任意十六列有九列自由，1,754 行内任意十八列有十列自由。这些是反例的必要条件。反例行数下界仍需另证。

若选择的列数至少为 21，只要族并封闭、每个非空行至少有三个元素且全族至多 2,814 行，就可取出一半自由列。[Lean 证明](formal/Frankl/Transversal.lean)用最小横截集的见证行取并，再删去一个被多条见证行共用的点补计。小列数的证明还使用[扩充族的见证行](formal/Frankl/WitnessChains.lean)及十份整数乘数表。表格和线性组合在 Lean 之外核验。

## 23. 并封闭族上的多项式与横截集

[中文证明](free/polynomial-zh.md) · [English proof](free/polynomial.md) · [行数应用](free/residues-zh.md) · [形式化命题](formal/README.md) · [五点穷举](free/polynomial.txt)

设含空集的有限并封闭族的最小横截集大小为 $t$。在空行处非零的 $d$ 次多项式，其非零行投影到任意横截集上，至少留下 $2^{\max(t-d,0)}$ 个互异模式。特别地，至少有 $2^{\max(t-1,0)}$ 行大小为偶数。这里无需假设列频率。

对含空行的严格反例，把完全落在选定列中的行称作内部行。十二列若选不出七列自由，至少有 209 个内部行。十三、十四列若选不出八列自由，分别至少有 146、399 个内部行。这些数计入空行，不限制全族大小。

## 24. 外部分组里的嵌套行对

[中文证明](free/pairs-zh.md) · [English proof](free/pairs.md) · [整数证书](free/pairs.txt) · [Lean 证明](formal/Frankl/ExternalPairs.lean)

严格反例至多有 750 行时，任意十二列都有七列自由。另有三个范围，十三列取七列到 2,478 行，十四列取八列到 800 行，十六列取九列到 1,168 行。这里自由表示不包含任何完整的非空行。

在外部部分相同的每组行中追踪嵌套行对。较大的行避开删点时，整对都会留下。若外部部分非空，组内各行含有同一个外部点，十二列情形下每组就至多有 374 行。结合内部扩充族的余数计数得到十四份整数证书。结构定理本身不排除指定规模的反例。

## 25. 十五列的七条边定理和 685 行下界

[结构证明](rows/stopped-zh.md) · [行数证明](rows/seventh-zh.md) · [计算记录](rows/seventh-suffix.txt) · [English proof](rows/seventh.md)

若先最小化严格反例的行数，再最小化列数，并保留空行，在恰有十五列时每个方向都至少有七对只差这一列的行。证明追踪了投影后各列的度数，即使有列超过一半，也可用排序停止时的分组不等式估计剩余行。结合十二列中的七个自由末位，排除 653 至 683 的十六个候选奇数。故严格反例至少有 **685 行**，第三大互异非零列度数至少为 **342**。这条推导无需先假设已排除十五点的全部反例。

## 26. 十五列的十五条边定理和 701 行下界

[各层比较](rows/boolean-zh.md) · [交偏序证明](rows/orders-zh.md) · [701 行证明](rows/ten-zh.md) · [English proof](rows/ten.md)

当最小下影排序停止后，对每一个固定外部迹组成的非空组，限制到至少含给定点数的行，其平均大小不低于整个立方体上相同限制下的平均大小。这给出了内部行数与偏差之间的不等式。再按完整边基行取补后的偏序计数，十五列的全局极小反例在每个方向至少有十五条完整边。只用十条便足以排除 685 至 699 的八个候选奇数。由此得到 **701 行**、第三大度数至少 **350**，沿用第 25 节不调用十五点排除定理的路线。

## 27. 十六列上两次投影的行数损失

[中文证明](rows/double-zh.md) · [English proof](rows/double.md) · [整数记录](rows/double.txt)

先最小化严格反例的行数，再最小化列数。若所得族有十六列，删去任意两列并合并重复行，至少损失 **17 行**。若第一次只损失 5、6 或 7 行，第二次至少分别损失 **12、11 或 11 行**。证明从第 26 节的 701 行下界出发，不设行数上限。第一次投影后只用并封闭性与推导出的度数限制，无须假设所得族仍是反例。

## 28. 从 653 行直接推出十五列上有十条边

[简化证明](rows/bridge-zh.md) · [English proof](rows/bridge.md) · [两种枚举](rows/verification.md#one-interval-on-fifteen-columns)

第 27 节对不含空迹的组分两类计数。把这个方法用于一次投影，能从 653 行下界直接推出十五列全局极小反例的每个方向至少有十条完整边。因此十五列只需一次处理 653 至 699 的全部奇数。十六列及以上仍使用分别验证的两段计算。这一简化不需要六条边的特殊分类，也不需要十五点排除定理。

## 29. 从局部上影到带坐标限制的配对

设 $H$ 是并封闭族。对每个坐标 $j$ 可分别选一组必须包含的元素。在包含它们和 $j$ 的面上，如果至少三分之一的集合含有某个含 $j$ 的族中成员，就可选入所有已包含这些前提元素、尚缺 $j$ 的行。已有的一步扩张始终可以选入并固定。

每个选入的缺位 $(Y,j)$ 能配到不同的实位 $(X,i)$，其中 $Y$ 是 $X$ 的真子集，$i,j$ 都是新增坐标，且 $X$ 内每个含 $j$ 的子行都含 $i$。在任意层及更高层上，每个没有覆盖的缺位至多使总偏差下界减少 1。五列中有 6,180 个含顶行的标号族通过局部全覆盖判据，却没有通过全局停止测试。

[中文证明](rows/matching-zh.md) · [English](rows/matching.md) · [局部配对的 Lean 证明](formal/Frankl/LabelExtension.lean) · [各层误差界](formal/Frankl/RankDefect.lean) · [两种枚举](rows/verification.md#labelled-matchings)

## 30. 五条完整边的公共交集与同侧两列

若极小反例在方向 $i$ 恰有五条完整边，那么五个基行至少共有八点，并且有两列在遗漏 $i$ 的全部行上一致，度数分别达到最大值和至少最大值减一。证明将一个最小横截集的计数与 Daykin 不等式结合，排除七点交集。再在投影中先各删一条单侧行，应用两点补全。对列数没有限制。

[中文证明](rows/bottom-zh.md) · [English](rows/bottom.md) · [横截集与乘积界](formal/Frankl/RareBlock.lean) · [两点补全](formal/Frankl/TwoMarks.lean) · [核验](rows/verification.md#five-complete-edges)

## 31. 通过投影研究满度点与生成行

若满度点 $y$ 在去掉 $i$ 后仍达到最高度数，且没有生成行同时含 $i,y$，则方向 $i$ 的 $r$ 个基行中有 $j\ge4$ 个含 $y$，并且 $2j+1\le r\le j+2^{j-2}+2$。当 $j=4$ 时只能 $r=9$。配合三个满度点不能有两个同属一条生成行的性质，得到至少七条完整边和至少四条经过另一满度点的结论。该证明不依赖有限行数排除定理。

[中文证明](rows/signatures-zh.md) · [English](rows/signatures.md) · [主定理的 Lean 证明](formal/Frankl/MinimumProjection.lean) · [打散点对计数](formal/Frankl/ShatteredPairs.lean) · [枚举](rows/verification.md#edge-signatures)

## 32. 三点补全与第四列度数

设含空集的并封闭族至少有十行，指定三列的度数都不超过一半，其余列的度数都比一半至少少四次。则可得到一个至多增加七行的严格反例。Long 的三点论证要求其余各列至少少六次。两种原本代价较高的情形可以把第二次补行移到更大的位置。

例如，若全局极小反例投影后损失至少七行，剩下 $2h\ge10$ 行，指定三列度数至多为 $h$，则必有第四列度数至少为 $h-3$。这个推论不依赖 701 行证书。

[中文证明](rows/three-marks-zh.md) · [English](rows/three-marks.md) · [主定理和投影推论的 Lean 证明](formal/Frankl/ThreeMarks.lean) · [换位置的证明](formal/Frankl/LaterTrace.lean) · [枚举和反向测试](rows/verification.md#three-mark-completion)

## 33. 两个基行能覆盖哪些列

[中文证明](rows/cover-zh.md) · [English](rows/cover.md) · [覆盖与加权不等式的 Lean 证明](formal/Frankl/TwoBases.lean) · [核验](rows/verification.md#two-covering-bases)

在全局极小反例中固定任一方向 $i$，在删去 $i$ 后达到最高度数的列中，选基行出现次数最少的 $y$。存在两个严格小于基行顶行的不同基行 $B,C$，它们同时严格包含另外两个不同的基行。除 $i$ 外，$B\cup C$ 漏掉的每一列在原族中的度数都比 $y$ 至少小二。得分估计因而适用于任意完整边数。

## 34. 从 701 行到 731 行

[中文证明](rows/band-zh.md) · [English](rows/band.md) · [完整复算命令](rows/verification.md#extension-to-731) · [还原投影边](formal/Frankl/LiftEdges.lean) · [保留散度](formal/Frankl/RetainedLoss.lean) · [预印本与引用](https://shenhuang343.github.io/frankl/frankl-731.html)

对十五列，把完整边用于末位之前的条件熵。十六列用第 27 节的删两列结论，把投影中新增的边还原为原族中端点不相交的行对。至少十七列时选九个自由末位，若不能选出九个，就用内部行数和保留下来的散度再估计八个末位。三种列数范围均排除了 701 至 729 的十五个奇数。由此严格反例至少有 **731 行**，互异非零列中第三大度数至少为 **365**。

另有[任意十列取六列自由](free/six_in_ten-zh.md)的结果，范围至 **1,094 行**。这一结论不依赖 731 行证明，731 行证明也不使用它。

## 35. 对另一集合族取并保持稳定时的平均大小下界

[中文证明](average/relative-zh.md) · [English](average/README.md) · [复算](average/verification.md) · [Lean](formal/Frankl/RelativeSize.lean)

非空并封闭族 $P$ 的每一行与非空族 $Q$ 的每一行取并后都留在 $P$ 中，则 $P$ 的平均行大小至少为 $\log_2|Q|-\tfrac12\log_2|P|$。取 $Q=P$ 可得 Reimer 定理。用在全局极小反例时，若某个方向有十五条完整边，基行大小之和至少为 102。若有十五列且某方向至多有 26 条完整边，则删去该列后的最小上影排序一定提前停止。

## 36. 平均行大小接近 Reimer 下界时的 Frankl 猜想

[中文证明](average/gap-zh.md) · [English](average/gap.md) · [完整 Lean 证明](formal/Frankl/NearAverage.lean) · [核验范围](average/verification.md#one-fifth-gap)

若并封闭族有非空成员，且平均行大小严格小于 $\tfrac12\log_2 m+\tfrac15$，则有点出现在至少一半的成员中。证明先限制每组列内能容纳的原始行数，再用上移映射所得下集与子立方体之间的距离控制短区间的数量。这个结论没有行数或列数限制，也不依赖先前的反例行数证书。

## 37. 从平均行大小问题到 Ellis 的子立方体稳定性猜想

[中文证明](stability/proof-zh.md) · [English](stability/README.md) · [原题与形式化的对应](stability/verification.md) · [Lean](formal/Frankl/DyadicWitness.lean) · [预印本与引用](https://shenhuang343.github.io/frankl/ellis-stability.html)

针对 [Ellis 猜想 11](https://arxiv.org/pdf/1310.8179#page=17)，证明每个正整数 $j$ 都满足 $f(2^{-j})=j/2^j$，且下确界能达到。中间结果对任意非空顶点集成立，给出到最近子立方体的距离与边界超额之间的最优线性系数 $3\log_2 3-4$。这里子立方体允许任意固定位取值。这个问题源自第 36 节的下集估计。

## 38. 平均大小间隔从五分之一提高到一个单位以上

[中文证明](average/cone-zh.md) · [English](average/cone.md) · [完整 Lean 证明](formal/Frankl/LargeGap.lean) · [独立复算](average/verification.md#cone-gap)

令 $c=\tfrac32\log_2 3-\tfrac43$，$d=11-6\log_2 3$。只要平均行大小至多为 $\tfrac12\log_2 m+c+d/m$，就有一列至少出现一半。这里 $c=1.0441104\ldots$，$d=1.4902249\ldots$。也可在补入空集后使用这个判据。每次按一个内部上影小的列拆分，在含该列的一面用相对平均大小估计，其余行继续递推。对 731 行，公式排除总大小至多 4,242 的严格反例。单独保留每步取整的[整数递推](average/rounded.txt)把这一数值推到 4,325，后者采用书面推导和两套程序。

## 39. 两条直线把平均大小间隔推到 53/48

[中文证明](average/lines-zh.md) · [English](average/lines.md) · [Lean 结论](formal/Frankl/BinaryAverage.lean) · [核验记录](average/verification.md#two-lines)

设并封闭族含非空成员。若平均行大小至多为 $\tfrac12\log_2 m+\tfrac{53}{48}+\tfrac{5}{4m}$，则有点至少出现一半。在每个二进制区间用两条直线同时归纳，得到更强的整数判据。例如 731 行时，对数式、两条直线和逐步取整的递推分别要求反例总大小至少为 4,286、4,299 和 4,326。稿中还考察了只用拆分行数时递推能达到的常数。

## 40. 生成元类与上影密度条件下的最优常数

[中文证明](average/classes-zh.md) · [English](average/classes.md) · [Lean 主定理](formal/Frankl/ClassCriterion.lean) · [核验记录](average/verification.md#generator-classes)

在不限制行数、列数的情形下，把平均行大小判据中加在 $\tfrac12\log_2 m$ 上的量提高到 $1.1699250014\ldots+1.1127812445\ldots/m$，含等号。731 行时，公式和整数递推分别要求严格反例的总大小至少为 4,334 和 4,360。证明还确定了另一类族的[精确下确界](formal/Frankl/ThirdSharp.lean)。若非空并封闭族的上影密度至多三分之一，平均大小减去 $\tfrac12\log_2 m$ 的下确界为 $1+\tfrac12\log_2 3$，任何有限族都不能取等。

## 41. 最小上影与非空行的 7/5 界

[中文证明](average/minimum-zh.md) · [English](average/minimum.md) · [Lean 主定理](formal/Frankl/ShadowCriterion.lean) · [核验记录](average/verification.md#minimum-shadow)

这里 $m$ 只数非空成员，$w$ 为成员大小之和。若 $m>0$ 且 $w/m\le\tfrac12\log_2 m+7/5$，则有点在原族中至少出现一半。等价的整数判据为 $2^{10w}\le m^{5m}2^{14m}$。证明选上影最小的列，从其余列投影后的大小估计生成元的遗漏量，再对五条线性不等式同步归纳。731 行的严格反例若含空集，则总大小至少为 4,494，否则至少为 4,501。另有一族例子，说明只用文中内部条件和并封闭无法把常数提高到 $1+\tfrac12\log_2 3$ 以上。

## 42. 截断估计与全体成员的 71/47 界

[中文证明](average/truncation-zh.md) · [English](average/truncation.md) · [Lean 主定理](formal/Frankl/FullCriterion.lean) · [核验记录](average/verification.md#truncation-and-integer-scores)

设并封闭族有非空成员，记 $m$ 为原族行数，也可以先补入空集再计数。若总大小 $w$ 满足 $w/m\le\tfrac12\log_2m+71/47$，则有元素至少出现在原族一半的行中。等价整数条件是 $2^{94w}\le m^{47m}2^{142m}$。证明将生成元权重的多种截断合并使用，再保留每步的整数取整。731 行的严格反例若含空集，总大小至少为 4,582，否则至少为 4,589。这个平均大小判据本身无需调用 731 行下界。

## 43. 等高集与奇偶性把判据改进到 8/5

[中文证明](average/levels-zh.md) · [English](average/levels.md) · [Lean 主定理](formal/Frankl/MeanCriterion.lean) · [核验记录](average/verification.md#level-sets-and-parity)

沿用第 42 节的两种计数方式，平均大小判据改进为 $w/m\le\tfrac12\log_2 m+8/5$，等价于 $2^{10w}\le m^{5m}2^{16m}$。证明按等高集大小是否超过立方体的六分之一分别估计边界，并在每次归纳时利用奇偶性。假定有 731 行的严格反例，若含空集则总大小至少为 4,647，若缺空集则至少为 4,654。独立程序复算了 414 个有理数余量，Lean 证明覆盖所有有限维数。

## 44. 最大递增子族的大小

[中文证明](average/inside-zh.md) · [English](average/inside.md) · [Lean 最优性](formal/Frankl/InsideSharp.lean) · [核验范围](average/verification.md#largest-increasing-subfamily)

满足内部条件的并封闭族在 $s\ge3$ 个元素上有 $a$ 行，其中 $x$ 行的所有超集都在族中。则 $2a-x\le(7/15)2^s$，$a-x\le2^s/5$。任意预先指定行数下限，第一个常数仍然最优。另有六行例子表明，若只用内部条件和并封闭性，要求平均大小判据对至少五行的族给出统一的下界，附加常数至多为 $3-\tfrac12\log_2 6$。这个例子有高频元素。

## 45. 用网络流判定任意指定集合族的 Frankl 完备性

在 $n$ 个标记点上指定若干集合。允许添入任意多个新点并扩张为有限并封闭族。若每个这样的扩张中总有一个原标记点至少出现一半，就称指定族在这些标记点上 Frankl 完备。新判据把所有扩张化为 $n$ 个共用权重的网络，线性规划只有 $O(n^2 2^n)$ 个变量和约束，允许指定集合任意相交。固定权重时，判据也给出双向等价。不完备时，每个标记点只需一个负分测试。扩张仍可能有出现至少一半的新点。

[完整推导](fc/proof-zh.md) · [核验范围](fc/verification.md) · [Lean 主定理](formal/Frankl/FaceNetwork.lean) · [精确求解器](fc/solve.py) · [独立整数检查器](fc/verify.py) · [七点例子](fc/algorithm.md#pulajs-example)

## 46. 只用六个四元集就能同时通过两个简化测试而不完备

在七点上取 $1245,1356,2356,3456,1237,1247$。Morris 的七个不等式能全部严格成立，Vaughan 的七个等式也有满足总和严格小于 1 的正有理解。补入 $356$ 后的测试却排除了所有共同权重。原七点在一个 18 点扩张里全都低于一半。

对每个 $k\ge4$，有同样性质的 $k$ 元生成族，使用至多 $3k+20$ 个点。全体 $k$ 的 Morris 反例及七点上的两个反例已经形式化。一般等式推广依靠书面推导。最少需要六个等大小生成集的结论还使用有限枚举和 Long 的三元集定理。

[中文证明](fc/uniform-zh.md) · [英文证明](fc/uniform.md) · [全体 $k$](formal/Frankl/UniformFailure.lean) · [七点同时反例](formal/Frankl/Vaughan.lean) · [核验范围](fc/verification.md#uniform-generators)

## 47. 没有小完备子族的完备生成族

固定 $k\ge4$，取 $d=\lceil(2^{k-1}-1)/(k-1)\rceil$。存在常数 $\gamma_k>0$，使对充分大的 $N$，有一个 $kN$ 点、$dN$ 条边的线性 $k$ 部 $d$ 正则 $k$ 元生成族，它本身完备，但任取其中至多 $\gamma_k dN$ 条边组成的子族均不完备。即使不要求线性，任何完备的 $k$ 元生成族的最大度数也至少为 $d$。度数条件和覆盖点数排除小子族的推导已用 Lean 证明。随机构造的存在性另有书面证明。

逐面判据还可按每个点的链接中的连通分支拆分。若分支最大点数为 $b$，线性规划的规模降为 $O(n+n^2 2^b)$。程序用至多 5 点的局部网络独立检查了两个 600 点连通例子。

[中文证明](fc/sparse-zh.md) · [English](fc/sparse.md) · [分组算法](fc/components-zh.md) · [Lean 定理](formal/Frankl/RegularThreshold.lean) · [核验范围](fc/verification.md#sparse-systems)

## 48. 最大度数最小时的极小完备族

对每个固定的 $k\ge4$，可以直接构造任意大的完备 $k$ 元生成族，使删除任意一条边就失去完备性，且在剩余点集上连 Morris 的简化测试也通不过。这些族可以同时是连通、线性、$k$ 部的，关联图的最短圈长可以任意大，最大度数仍取到必要下界。四元集另有直接例子，$16t$ 个点上有 $9t$ 条边，各点度数为二或三。

对连通 $k$ 元系统，令 $A$ 的非对角项是每对点共同出现的边数，对角线取零。若有正向量 $w$ 满足 $Aw=(2^{k-1}-1)w$，就得到精确的完备性判据。等号情形的刻画、按局部计数判断极小性和构造的参数界已形式化。实现位置数及排除短圈的步骤另有书面证明。

[中文证明](fc/critical-zh.md) · [English](fc/critical.md) · [构造程序](fc/critical.py) · [Lean 极小性](formal/Frankl/TwoDegrees.lean) · [核验范围](fc/verification.md#minimal-systems)

## 49. 每点至多出现多少次时两个简化测试会同时失效

对每个 $k\ge4$，最大度数至少要达到 $d=\lceil(2^{k-1}-1)/(k-1)\rceil$，才能通过 Morris 测试。已有最大度数恰为 $d$ 的任意大连通线性 $k$ 部族，严格通过 Morris 和 Vaughan 两个测试却不完备。所有点的度数为一或 $d$。关联图的最短圈长也可以任意大。除了三类点的构造，$k-1$ 为二的幂时另用五类点，使等式权重的总和也严格小于一。

[中文证明](fc/degree-zh.md) · [English](fc/degree.md) · [100 点四元集](fc/examples/hundred.json) · [605 点五元集](fc/examples/strict.json) · [给定局部计数的形式化定理](formal/Frankl/MixedCounts.lean) · [核验范围](fc/verification.md#degree-counterexamples)

## 50. 见证不完备性需要的点数

对任意 $n\ge1$ 个标记点上的指定族，若不完备，就有至多 $(n-1)^2+a(n)$ 个新点的并封闭扩张，使所有原点严格低于一半。这里 $a(n)$ 是满足 $\binom{s}{\lceil s/2\rceil}\ge n$ 的最小正整数 $s$。七点六个四元集的例子现在可用十个新点，扩张共 42,201 行，原七点各出现 21,100 次。给定测试和初始族时，逐次处理达到一半的原点能得到逐项最小重复次数。

[中文证明](fc/witness-zh.md) · [English](fc/witness.md) · [Lean 主定理](formal/Frankl/SmallWitness.lean) · [顺序无关性](formal/Frankl/LeastCopies.lean) · [构造程序](fc/extension.py) · [独立复算](fc/check_extension.py) · [核验范围](fc/verification.md#finite-extensions)

## 51. 三元族的统一新点上界

对任意不完备三元族，十二个新点足以构造一个并封闭扩张，使每个原标记点都严格低于一半。证明对同类分量轮换测试族，用十二个点的第六层容纳至多 924 次测试。分类依据 Long 第 2 版，另用流判据对 471 种添加方式逐一重算。对任意固定的有限种不完备分量，也有只依赖这些类型的新点上界。

[中文证明](fc/triples-zh.md) · [English proof](fc/triples.md) · [Lean 定理](formal/Frankl/TwelvePoints.lean) · [分类与测试列表](fc/verification.md#triple-extensions)

## 52. 线性族的平均度阈值

线性四元族平均度达到 $34/15$ 就完备。更一般地，对每个 $k\ge4$，给出一个严格低于 $(2^{k-1}-1)/(k-1)$ 的充分界。另有任意大的极小完备族，删去一条边就给出下界。上下界之差为 $O(k^2 4^{-k})$。证明中的二次型判据也适用于大小不同的边。

[中文证明](fc/threshold-zh.md) · [English proof](fc/threshold.md) · [四元族](formal/Frankl/DegreeShift.lean) · [一般上界](formal/Frankl/OptimalShift.lean) · [区间估计与核验范围](fc/verification.md#average-degree)

<a name="reproduction"></a>

## 53. 六行极小族与常数为 1.71 的判据

[中文证明](average/sharp-zh.md) · [English](average/sharp.md) · [Lean 归约](formal/Frankl/MeanTest.lean) · [复算程序](average/check_mean.py) · [独立枚举](average/all_faces.cpp)

对含有非空行的并封闭族，若 $w/m\le \tfrac12\log_2 m+171/100$，就有元素至少出现一半。可用原行数或补空集后的行数。在 731 行处，反例总大小须至少为 4,728，缺空集时至少为 4,735。证明先求内部条件下五行起的精确最小值，分类六行等号族，再单独处理严格反例。局部估计和形式化归纳的核验方式见[验证范围](average/verification.md#the-six-row-minimum)。

## 54. 取等分类与常数为 7/4 的平均大小判据

[中文证明](average/quarter-zh.md) · [English](average/quarter.md) · [小行数取等族](average/triples-zh.md) · [Lean](formal/Frankl/QuarterTest.lean) · [核验范围](average/verification.md#seven-quarters)

设 $m$ 是原族行数或补空集后的行数，$w$ 是总大小。有非空行的并封闭族如满足 $2^{4w}\le m^{2m}2^{7m}$，则有元素至少出现在原族一半行中。证明跟踪分割后两侧递增子族的交集，利用四个截断高度估计稀疏情形。只用内部条件和并封闭性时，十行是这条严格下界的最小适用起点。五点上 $w=4m-6$ 的全部取等族经重标号合并后有 13 类。局部证书的 1,706 个叶节点由两套程序分别检查。

## 55. 一列精确密度和相应最优常数

[中文证明](average/profile-zh.md) · [English](average/profile.md) · [密度范围扩展](average/endpoint-zh.md) · [Lean](formal/Frankl/DyadicDensity.lean) · [核验范围](average/verification.md#sharp-densities)

令 $p_k=(1-4^{-k-2})/3$。在至少两行且满足内部条件的并封闭族中，无论要求密度等于还是至少为 $p_k$，平均大小减去 $\tfrac12\log_2 m$ 的下确界都是 $2-1/(3p_k)+\tfrac12\log_2(1/p_k)$。提高固定的最低行数不改变它。构造中有元素出现超过一半，因而给出了只用内部条件时的限制。对十行起、密度至少为 $1/5$ 的情形，另用八条经两套证书程序核验的估计证明了同样的首项下确界。

## 56. 接近取等时的密度和平均大小的最优区间界

[中文证明](average/spectrum-zh.md) · [English](average/spectrum.md) · [Lean 分类](formal/Frankl/FourLimits.lean) · [Lean 下确界](formal/Frankl/PlateauValues.lean) · [核验范围](average/verification.md#limiting-densities)

沿用第 55 节的记号，令 $s$ 为底集大小，$m$ 为行数，$w$ 为总大小。在内部条件下，若 $m\to\infty$ 且 $((s+4)m-2w)/2^s\to2/3$，则 $m/2^s$ 的可能极限恰为全部 $p_k$ 和 $1/3$。从十行起，若最低密度位于 $[10/37,5/16]$，则平均大小超过 Reimer 下界的差值下确界恒为 $g(5/16)$。每个区间 $[p_k,p_{k+1}]$ 的后四分之三也有同样现象，相应下确界为 $g(p_{k+1})$，其中 $g(p)=2-1/(3p)+\tfrac12\log_2(1/p)$。两项证明均无外部证书假设。

## 57. 用每列出现次数的限制证明 9/5 判据

[中文证明](average/signed-zh.md) · [English](average/signed.md) · [Lean](formal/Frankl/NineFifths.lean) · [证书复算](average/check_signs.txt) · [核验范围](average/verification.md#nine-fifths)

沿用第 54 节的两种计数方式，若 $2^{10w}\le m^{5m}2^{18m}$，则有元素至少出现在原族的一半行中。证明假设每列出现都少于一半。固定一组列后，按这些列之外的部分分组，每组分别应用相对平均大小界，从而限制完全落在所选列内的行数。这一步用到了第 55 节的内部条件没有保留的信息。50 条局部估计共用 2,737 个证书叶节点，均由两套程序核验。

## 58. 在两组嵌套列上同时计数

[中文证明](average/adjacent-zh.md) · [English](average/adjacent.md) · [Lean](formal/Frankl/ElevenSixths.lean) · [复算记录](average/check_pairs.txt) · [核验范围](average/verification.md#eleven-sixths)

沿用第 57 节的两种计数方式和 50 条局部估计。将一列加入所选列后，新增的每一行在新列上恰有一个 1。扣除这一项，就能同时限制前后两个行数。将此限制与两次删列时的总大小变化结合，得到整数判据 $2^{6w}\le m^{3m}2^{11m}$。证明中 22 个区间的线性组合均已由 Lean 检查。

## 59. 内部条件下的最优常数与稳定性

[最优常数](average/refinement-zh.md) · [稳定性和极限分类](average/concentration-zh.md) · [Lean 下确界](formal/Frankl/SharpGlobal.lean) · [Lean 分类](formal/Frankl/MeanModels.lean) · [核验范围](average/verification.md#refinement)

把包含相同行的立方体点放在同一组，按组大小比较上下两层，得到所有密度下的精确下确界。对行数趋于无穷、逼近该下确界的族，原密度能收敛到的值恰为零和 $5/(16\cdot2^k)$，其中 $k$ 为非负整数。即使要求顶行覆盖整个底集，各极限值仍可实现。Lean 必要性证明使用 90 条外部局部估计。反向构造不需要这些估计。

## 60. 加入固定列集上的出现次数

[中文证明](average/weighted-zh.md) · [英文证明](average/weighted.md) · [Lean 判据](formal/Frankl/FifteenEighths.lean) · [核验范围](average/verification.md#fifteen-eighths)

沿同一次序删列，分别选两个参照列集。把出现次数与行数的对数项合并，每次删列时会多出一个熵项。用权重 $1/5$ 可以同时改进四档下界。最终的 88 个分支均由 Lean 验证，并给出独立的有理数复算程序。证明只需 39 行的小规模归约，不使用 731 行下界。

## 61. 从单列和两列计数推出完备性

[中文证明](fc/density-zh.md) · [English](fc/density.md) · [Lean 定理](formal/Frankl/SeventeenSixtieths.lean) · [核验范围](fc/verification.md#internal-density)

令 $M=2^{n-1}$。若每列至少出现 $17M/60$ 次，任意两列中至少有一列出现的行数都达到 $17M/40$，那么在含有这些给定行的每个并封闭族中，必有原列出现至少一半。对出现 $r_i$ 次的列，可用整数权重 $7M+40r_i$。在内部密度至少为 $17/60$ 的极小列集上，这两个条件自动成立或已有一行大小为一或二。证明保留边界最大方向上两个截面的平方和信息，全部推导由 Lean 验证。三至六列的极值枚举另用整数证书核验。

## 62. 分段权重与严格多数

[中文证明](fc/prices-zh.md) · [取等分类](fc/equality-zh.md) · [English](fc/prices.md) · [Lean 密度定理](formal/Frankl/FiveEighteenths.lean) · [Lean 分类](formal/Frankl/DenseEquality.lean) · [核验范围](fc/verification.md#piecewise-prices)

令 $M=2^{n-1}$。若至少有两列、每列至少出现 $5M/18$ 次，任意两列中至少一列出现的行数都达到 $5M/12$，则可给出现 $r_i$ 次的列赋整数权重 $\min(30M,\max(9M+48r_i,72r_i))$。对截集的布尔导数应用边等周估计，得到额外的平方和下界。18 个区域的精确比较中，只有一个区域的常数余量为零。这给出了取等时的结构限制。在整个扩张中，凡有对应单元素行的标记列都可自由增删，余下的至多两列只在内部行中受到上述分类的约束。

## 63. 截面中的最大方向与内部密度

[中文证明](fc/sections-zh.md) · [English](fc/sections.md) · [Lean 密度定理](formal/Frankl/ElevenFortieths.lean) · [Lean 严格多数](formal/Frankl/SectionEquality.lean) · [核验范围](fc/verification.md#section-bounds)

沿归一化边界最大的方向切开递增截集后，每个截面内部的最大方向边界都至多为原来的两倍。结合三条截面下界与新的分段权重，把完备性充分条件降到 $11/40$。例如九列时，给定行的并达到 141 条就足够。若扩张中没有标记列严格过半，达到阈值后实际内部密度只能为 $1/2$ 或 $1$。

## 64. 固定内部族与严格多数

[中文证明](fc/atoms-zh.md) · [English](fc/atoms.md) · [Lean 判据](formal/Frankl/PatternCriterion.lean) · [程序](fc/check_atoms.py) · [核验范围](fc/verification.md#prescribed-internal-rows)

要求扩张的全部内部行恰为指定并封闭族。若存在扩张使所有标记列出现次数都至多一半，则每条单点行和二元行都能从族中的每一行中删去，且去掉这些短行覆盖的列后，余下的内部族不完备。反向也成立，且未覆盖列可同时严格低于一半。证明给出大小至少为三的每个非空极小行在加权不等式中的正系数，以及保持全部内部行的显式扩张。

## 65. 指定每个标记列的精确差值

[中文证明](fc/bias-zh.md) · [English](fc/bias.md) · [Lean 等价定理](formal/Frankl/ExactBias.lean) · [有限界](formal/Frankl/NearColumns.lean) · [核验范围](fc/verification.md#exact-marked-biases)

当固定的内部并封闭族不完备时，稳定测试族的差值向量的全部有限和构成一个群。删去空行或单点行的立方体给出所有同奇偶性向量的生成元。另一种证明给出了需要的新列数。用 17 列分别构造出 44,403 行和 43,371 行的两个并封闭族，其七个标记列都各自出现总行数减一再除以二的次数。每个新列都严格过半。

## 66. 同时取半和所有可用的统一倍数

[整数判据](fc/neutral-zh.md) · [完整分类](fc/multipliers-zh.md) · [Lean 最优性](formal/Frankl/UniversalSharp.lean) · [核验范围](fc/verification.md#ties-and-multipliers)

若固定内部族允许所有标记列同时取半，记单点块数为 $s$，真正的二元块数为 $p$。在短行条件都取等时，单点列以外的差值能被 $2^s$ 整除且除后同奇偶，恰好刻画了可实现的向量。当 $p\ge1$ 时，令 $r=\max(p-2,0)$，所有统一倍数正好是 $2^{s+1+r-j}3^j$（$0\le j\le r$）的非负整数线性组合中的正数。例如四对的情形最小值为 8，22 仍不行，24 起的每个偶数都可以。

## 67. 最小正差值要多少行

[证明与取等结构](fc/ninefold-zh.md) · [Lean](formal/Frankl/RayRigidity.lean) · [核验范围](fc/verification.md#ninefold-bound)

若 $s$ 个单点块和 $p\ge2$ 对列的整块并恰为全部内部行，目标对的一端取差值 $2^{s+p-1}$，其余标记列同时取半，则最少有 $9\cdot2^{s+p}$ 行。所有行数取等的情形恰好拆开一个辅助块，移去其余辅助块的直积因子后，剩下四层，分别为 4、6、10、16 行。文末还给出了只增加一列时可实现的正差值清单，后者尚未形式化。

## 68. 用三列计数把内部密度界降到 39/148

[中文证明](fc/census-zh.md) · [55 个恒等式](fc/triple-identities.md) · [Lean 主定理](formal/Frankl/TripleDensity.lean) · [Lean 取等结构](formal/Frankl/TripleEquality.lean) · [核验范围](fc/verification.md#three-column-counts)

在满足密度条件的极小标记集上，同时使用删去一列、两列和三列的行数。对缺前两列且含第三列的行，补入第二列得到第三列向上闭包中的另一条行。这给出了不同方向的成对约束。单列计数与向上闭包计数按二比一加权后可通过全部逐面测试。九列时需要的内部行数从 141 降到 135。

## 69. 四分之一界与自由列

[中文证明](fc/quarter-zh.md) · [Lean 主定理](formal/Frankl/FourthDensity.lean) · [端点结构](formal/Frankl/FourthFree.lean) · [142 个恒等式](fc/quarter.json) · [核验范围](fc/verification.md#quarter-threshold)

删去至多五列，利用剩余行的分层计数和补集反射不等式控制加权边界。九列时所需的内部并数从 135 降到 128。二至四列都有恰在四分之一处失败的例子。若扩张本身内部密度至少为四分之一且各标记列都至多出现一半，则除至多六个标记列外，其余标记列都能在每一行里自由增删。

## 70. 五、六列端点的解析证明

[中文证明](fc/endpoint-zh.md) · [Lean 主定理](formal/Frankl/SharpQuarter.lean) · [四种结构](formal/Frankl/QuarterProduct.lean) · [程序](fc/check_endpoint.py) · [核验范围](fc/verification.md#inclusive-endpoint)

五列上 8 行、六列上 16 行时，可直接用切面的边界和上闭包权重证明完备性。六列的 15 行界另有有限枚举。本轮还把上一节的六列余项降为四列，并列出全部形状。特别地，空行、两个相交于两点的三元集和它们的并可以作为一个 82 行并封闭族的内部行，四列各出现 41 次。

## 71. 两个三元集共用一对元素

[中文证明](fc/overlap-zh.md) · [最小规模](fc/overlap-size-zh.md) · [外部频率](fc/overlap-exterior-zh.md) · [核验范围](fc/verification.md#two-overlapping-triples)

只要求包含 $abc,abd$，且四个标记各自的出现次数 $d_i$ 满足 $N-2d_i\ge k\ge1$，就有 $N\ge82+55k$。若缺空行，下界升为 $136+55k$。两个界都可以达到。[Blok 的原题](https://mathoverflow.net/q/490226)还排除了其他三元集。[他的 153 行例子](https://mathoverflow.net/a/490227)在十一元素限制下最优。放宽到十二元素后，最少为 137 行。

对行数恰好取等的族，设 $q(n)$ 为任意 $n$ 行并封闭族中最大元素出现次数的最小值。外部列最高次数的最小值恰为 $58+45k+10q(k+2)$。因此证明它至少达到 $68+50k$ 与解决 $k+2$ 行的 Frankl 猜想等价。

## 72. 七个标记的完备性极值

[中文证明](fc/seven-density-zh.md) · [完整输出](fc/check_seven_density.txt) · [七种取等情形](fc/check_seven_traces.txt) · [核验范围](fc/verification.md#seven-column-maximum)

选取负分测试向量中权重最低的列。其上截面必包含在一个至多 21 行的上闭族中。穷举保留 4,567,418 个候选同构类，用整数权重和向下的流验证每一类，只剩下空行与编号 101 至 127 的行。该族有一份 168,385 行的实际扩张，七个标记全部不足一半。

## 73. 固定两列的密度判据

[中文证明](fc/pair-face-zh.md) · [网格不等式](formal/Frankl/PairGridBound.lean) · [短证明](formal/Frankl/PairThreshold.lean) · [核验范围](fc/verification.md#density-over-a-pair)

在任意多个标记里固定两个，只数同时含它们的内部并集。只要达到该面的 $55/64$ 就能保证完备性。所需的行可以只占全立方体的 $55/256$。两至八列的精确充分行数依次为 1、2、4、7、14、28、55。达到一半的元素有时必须到另外几列中找。

## 74. 固定两列的 217/256 判据

[中文证明](fc/pair-density-zh.md) · [末段估计](formal/Frankl/PairLastArc.lean) · [总定理](formal/Frankl/PairDensity.lean) · [核验范围](fc/verification.md#the-217256-bound)

对同时含指定两列的面，按各上半面缺失比例的最大值分三种情况选权重。将网格插值、反射不等式和二进制边界函数合用，可将充分比例从 $55/64$ 降至 $217/256$。由七列的不完备例子作扩张，得到九列的 108 行和十列的 216 行都可能失败。

## 75. 固定两列的 433/512 判据

[中文证明](fc/pair-433-zh.md) · [合并计数](formal/Frankl/PairCrossCount.lean) · [总定理](formal/Frankl/Pair433.lean) · [算术核验](fc/verification.md#the-433512-bound)

把下半面的向上闭包与另一个检验族放到一起计数，得到其余各列权重的下界。再沿最大方向切开，对其中一个半面再次应用二阶矩估计。这样十一列只需 433 行，十二列只需 866 行。

## 76. 极值比例的收敛与逐维失败例子

[中文证明](fc/pair-limit-zh.md) · [权重充要判据](formal/Frankl/PairDualEquivalence.lean) · [精确数量](formal/Frankl/PairExactTwelve.lean) · [递推与取整](formal/Frankl/PairLimitDigits.lean) · [极限](formal/Frankl/PairLargest.lean)

构造中每一行至少碰到指定三列中的一列，迫使这三列权重都取到上限。用二进制末段构造严格失败，给出五至十二列的最大失败行数 6、13、27、54、108、216、432、865。对更大维数，该构造给出的极限与最大失败比例的极限相差小于 0.0009591。

## 77. 含固定两列的内部并的精确阈值

[中文证明](fc/pair-optimum-zh.md) · [恰好三列](formal/Frankl/PairOptFinal.lean) · [八截面求和](formal/Frankl/PairThreeCharge.lean) · [逐维取整](formal/Frankl/PairSharpCount.lean) · [核验](fc/verification.md#the-exact-fixed-pair-threshold)

逐坐标最大化辅助检验允许的权重，证明主检验的极小违反者在缺失行上恰有三列恒为零。把这三列切成八个截面，得到与二进制递推匹配的上界。上节中的两个极限相等。失败时，从零到最大值的每个整数都能实现。

## 78. 全部极值投影及其计数

[一般形式](fc/pair-models-zh.md) · [有限维数](fc/pair-finite-zh.md) · [Lean 充要条件](formal/Frankl/PairAll.lean) · [核验](fc/verification.md#projections-at-the-maximum)

五列起，所有极值投影都可以沿一列切开，下半面为碰到指定两列的全部行，上半面为满足一条严格边界不等式的递增族。七列起切分唯一。固定标记及其中一对后，七至十一列分别有 30、300、1,575、5,880、17,640 个不同的极值投影。[十二至十七列](fc/pair-second-zh.md)的上半面由互不相交的四元集和五元集决定。[Lean 计数](formal/Frankl/PairSecondCount.lean) · [独立证书](fc/check_pair_second.py)

## 79. 一般内部密度下降到 31/128

[中文证明](fc/thirty-one-zh.md) · [英文证明](fc/thirty-one.md) · [两列反射](formal/Frankl/ThirtyOneHarris.lean) · [分区合并](formal/Frankl/ThirtyOneZones.lean) · [标记列上的完备性](formal/Frankl/ThirtyOneDensity.lean) · [严格多数](formal/Frankl/ThirtyOneGap.lean)

对九个标记列，内部并的充分数量由 128 降到 124。取实际第二大不平衡度，对两个方向同时使用反射估计，再把权重达到上限时可保留的子集界和严格不等式一并代入 294 个区域。若没有严格多数且内部密度达到 $31/128$，则实际内部密度只能是 $1/4,1/2,1$，原有四类残余结构仍然适用。

## 核验方法 · Reproduction

第 28 节的[复算命令](rows/verification.md#one-interval-on-fifteen-columns)须以 653 行为起点重新生成参数。只核对这条证明时，偏序枚举最多用到九条边。

第 27 节的[复算命令](rows/verification.md#two-deleted-columns)包含两种交偏序枚举、四至六列的小规模穷举和两套整数计算，核对 35 对可能的行数损失。

第 26 节的[复算命令](rows/verification.md#rank-tails-and-fifteen-edges)包含两套偏序枚举和 10,272 项末位检查。只核对行数定理时，交偏序枚举运行至九条边即可。

第 25 节的[复算命令](rows/verification.md#signed-projections-and-seven-edges)包含前缀截面、有符号投影和 10,128 项末位检查。

第 24 节的[复算命令](free/verification.md#nested-pairs-in-exterior-fibres)核对两套计算和具体分组测试，使用 Python 标准库。

第 23 节的[复算命令](free/verification.md#trace-polynomials-and-residues)包括五点穷举和两种内部行数计算，需要 C++17 编译器和 Python 标准库。

第 22 节的[复算命令](free/verification.md#free-sets-through-2084-rows)在七列、十一列核验之后运行，使用 Python 标准库。

第 21 节的[复算命令](free/verification.md#seven-and-eleven-points)使用 Python 标准库、C++17 和 XZ Utils。

第 14 节的[有理数检查器](rows/check_golden.py)可在仓库根目录用 `python3 rows/check_golden.py` 运行。它核验切线系数的数值区间，解析推导另见 [Lean 证明](formal/Frankl/GoldenPair.lean)。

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

## Citation

Huang, S. (2026). *Partial results on Frankl's union-closed sets conjecture* (Version snapshot-2026-12-28) [Technical note]. Zenodo. [10.5281/zenodo.25703331](https://doi.org/10.5281/zenodo.25703331)

[下载 BibTeX / Download BibTeX](https://shenhuang343.github.io/frankl/Frankl-Zenodo.bib) · [CITATION.cff](CITATION.cff) · [GitHub 快照 / Release](https://github.com/shenhuang343/frankl/releases/tag/snapshot-2026-12-28)

引用这份快照时请使用上面的版本 DOI。引用整个项目时可使用[全部版本的 DOI](https://doi.org/10.5281/zenodo.25703330)。

### Hexagon preprints

点击标题可阅读摘要和核验说明。引用具体结果时，请使用对应的 Hexagon 版本号。

下表前五篇于 2026 年 12 月 30 日发布，基于[研究版本 782435c](https://github.com/shenhuang343/frankl/tree/782435c10c801c827ce650c4c2587f2c34072637f697d10e9ea1824675dbd7e7)。Hexagon 将 Shenhao Huang 列为贡献者，未声明人类作者身份。五篇均主要由 OpenAI Codex 生成，人工只核查并理解了部分内容，未经独立人类同行评审。

| 预印本 | Hexagon | 文件 | 引用 |
| --- | --- | --- | --- |
| [Frankl-completeness at one quarter of the marked cube](https://shenhuang343.github.io/frankl/fc-quarter.html) | [2612.12139v1](https://hexagonmath.org/2612.12139v1) | [PDF](docs/fc-quarter-v1.pdf) · [TeX](docs/fc-quarter-v1.tex) | [BibTeX](docs/fc-quarter-v1.bib) · [RIS](docs/fc-quarter-v1.ris) |
| [Two overlapping triples in union-closed families and a sharp 137-set bound](https://shenhuang343.github.io/frankl/fc-two-triples.html) | [2612.12136v1](https://hexagonmath.org/2612.12136v1) | [PDF](docs/fc-two-triples-v1.pdf) · [TeX](docs/fc-two-triples-v1.tex) | [BibTeX](docs/fc-two-triples-v1.bib) · [RIS](docs/fc-two-triples-v1.ris) |
| [The largest non-Frankl-complete families on seven elements](https://shenhuang343.github.io/frankl/fc-seven-marks.html) | [2612.12142v1](https://hexagonmath.org/2612.12142v1) | [PDF](docs/fc-seven-marks-v1.pdf) · [TeX](docs/fc-seven-marks-v1.tex) | [BibTeX](docs/fc-seven-marks-v1.bib) · [RIS](docs/fc-seven-marks-v1.ris) |
| [Frankl-completeness above a fixed pair and sharp counts through twelve marks](https://shenhuang343.github.io/frankl/fc-fixed-pair.html) | [2612.12137v1](https://hexagonmath.org/2612.12137v1) | [PDF](docs/fc-fixed-pair-v1.pdf) · [TeX](docs/fc-fixed-pair-v1.tex) | [BibTeX](docs/fc-fixed-pair-v1.bib) · [RIS](docs/fc-fixed-pair-v1.ris) |
| [Prescribing element frequencies in union-closed extensions](https://shenhuang343.github.io/frankl/fc-frequencies.html) | [2612.12138v1](https://hexagonmath.org/2612.12138v1) | [PDF](docs/fc-frequencies-v1.pdf) · [TeX](docs/fc-frequencies-v1.tex) | [BibTeX](docs/fc-frequencies-v1.bib) · [RIS](docs/fc-frequencies-v1.ris) |
| [A 15/8 mean size criterion for Frankl's union-closed sets conjecture](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html) | [2612.11168v1](https://hexagonmath.org/2612.11168v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-mean-15-8-v1.pdf) · [TeX](docs/frankl-mean-15-8-v1.tex) | [BibTeX](docs/frankl-mean-15-8-v1.bib) · [RIS](docs/frankl-mean-15-8-v1.ris) |
| [Sharp mean size under an internal shadow condition for union-closed families](https://shenhuang343.github.io/frankl/frankl-internal-mean.html) | [2612.11167v1](https://hexagonmath.org/2612.11167v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-internal-mean-v1.pdf) · [TeX](docs/frankl-internal-mean-v1.tex) | [BibTeX](docs/frankl-internal-mean-v1.bib) · [RIS](docs/frankl-internal-mean-v1.ris) |
| [Projection lifts and a 731-set bound for Frankl's conjecture](https://shenhuang343.github.io/frankl/frankl-731.html) | [2612.10847v1](https://hexagonmath.org/2612.10847v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-731-v1.pdf) · [TeX](docs/frankl-731-v1.tex) | [BibTeX](docs/frankl-731-v1.bib) · [RIS](docs/frankl-731-v1.ris) |
| [Sharp edge stability on the discrete cube and Ellis's Conjecture 11](https://shenhuang343.github.io/frankl/ellis-stability.html) | [2612.10844v1](https://hexagonmath.org/2612.10844v1) | [PDF](https://shenhuang343.github.io/frankl/ellis-stability-v1.pdf) · [TeX](docs/ellis-stability-v1.tex) | [BibTeX](docs/ellis-stability-v1.bib) · [RIS](docs/ellis-stability-v1.ris) |
| [Sharp average degrees for Frankl-completeness of linear set systems](https://shenhuang343.github.io/frankl/fc-exact-average.html) | [2612.10848v1](https://hexagonmath.org/2612.10848v1) | [PDF](https://shenhuang343.github.io/frankl/fc-exact-average-v1.pdf) · [TeX](docs/fc-exact-average-v1.tex) | [BibTeX](docs/fc-exact-average-v1.bib) · [RIS](docs/fc-exact-average-v1.ris) |
| [Computing the Frankl-completeness threshold for linear set systems](https://shenhuang343.github.io/frankl/fc-computable.html) | [2612.10849v1](https://hexagonmath.org/2612.10849v1) | [PDF](https://shenhuang343.github.io/frankl/fc-computable-v1.pdf) · [TeX](docs/fc-computable-v1.tex) | [BibTeX](docs/fc-computable-v1.bib) · [RIS](docs/fc-computable-v1.ris) |
| [Minimal Frankl-complete systems at the least possible maximum degree](https://shenhuang343.github.io/frankl/fc-minimal.html) | [2612.10850v1](https://hexagonmath.org/2612.10850v1) | [PDF](https://shenhuang343.github.io/frankl/fc-minimal-v1.pdf) · [TeX](docs/fc-minimal-v1.tex) | [BibTeX](docs/fc-minimal-v1.bib) · [RIS](docs/fc-minimal-v1.ris) |
| [A density threshold below 4% for Frankl's union-closed sets conjecture](https://shenhuang343.github.io/frankl/density.html) | [2612.10095v1](https://hexagonmath.org/2612.10095v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-density-v1.pdf) · [TeX](docs/frankl-density-v1.tex) | [BibTeX](docs/frankl-density-v1.bib) · [RIS](docs/frankl-density-v1.ris) |
| [Counterexamples to Frankl's union-closed sets conjecture need at least 653 sets](https://shenhuang343.github.io/frankl/counterexample.html) | [2612.10096v1](https://hexagonmath.org/2612.10096v1) | [PDF](https://shenhuang343.github.io/frankl/frankl-653-v1.pdf) · [TeX](docs/frankl-653-v1.tex) | [BibTeX](docs/frankl-653-v1.bib) · [RIS](docs/frankl-653-v1.ris) |
| [A sharp remainder for the Chase–Lovett binary entropy inequality](https://shenhuang343.github.io/frankl/entropy-remainder.html) | [2612.10038v1](https://hexagonmath.org/2612.10038v1) | [PDF](https://shenhuang343.github.io/frankl/entropy-remainder-v1.pdf) · [TeX](docs/entropy-remainder-v1.tex) | [BibTeX](docs/entropy-remainder-v1.bib) · [RIS](docs/entropy-remainder-v1.ris) |

Use the version DOI above to cite this snapshot. For the project as a whole, use the [DOI for all versions](https://doi.org/10.5281/zenodo.25703330).

引用具体结论时，请注明稿件标题、所用定理或章节及版本。打开证明文件，按 `y` 将当前链接固定到该次提交，再复制地址。引用条件下界时，请同时列明所用前提。

To cite a result, give the note title, theorem or section, and a link to the exact revision. Open the note on GitHub and press `y` to get a permanent link. For conditional bounds, include the assumptions.
