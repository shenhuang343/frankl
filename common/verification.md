# What the shared-threshold proof checks

[English](README.md) · [Counting columns](columns.md) · [中文](proof-zh.md) · [列数](columns-zh.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## Formal results

The statements below are in the [audit list](../formal/Audit.lean). The [recorded types](../formal/check.txt) give all parameters and hypotheses.

| Statement | Conclusion |
|---|---|
| [CommonTree.bound](../formal/Frankl/CommonTree.lean) | An upper bound by the expected log size of the possible outputs for each pair of labels. The finite probability spaces and threshold transitions are part of the proof. |
| [CommonFamily.family, gap, kl, exact_case](../formal/Frankl/CommonFamily.lean) | Formula (6), its consequence with $L-H+U$, transfer to a reference distribution including the divergence of label marginals, and the exact endpoint. |
| [CommonMixture.approximation, exact_mixture](../formal/Frankl/CommonMixture.lean) | The first bound in (1) and (2). The model probability space can include rows outside the target family. The true row law must be absolutely continuous with respect to the model for the finite KL statement. |
| [CommonBlocks.square](../formal/Frankl/CommonBlocks.lean) | Formula (8) including the entropy of the union of two independent representative traces. |
| [CommonCount.loss, size, count](../formal/Frankl/CommonCount.lean) | The estimates $K-D\le b g(P)$, $K\le b$ and formula (9). These statements begin with a finite family and a chosen cover. |

The Lean results use the convention that a true bit denotes omission. The conditional entropy is written as the difference of joint and label entropies. The row map in the two mixture statements is injective when read in the specified list. Take all binary vectors as row states to allow mass outside the family. In (8) and (9) the representative map is an input. It is enough that the presence of every point implies the presence of its assigned representative. Zero and duplicate columns are allowed. One can obtain the stronger count on distinct nonzero columns by applying the theorem after deleting duplicates and zeros. The displayed Lean loss rate uses $(1-q)(B+Aq)/\ln 2$ at $q=1-P$. The equivalent quadratic is proved in [CommonParabola.cap_id](../formal/Frankl/CommonParabola.lean).

The bound $1/h(1/2+\eta)-1\ge2\eta^2/\ln 2$ follows by applying [CommonBinary.tangent](../formal/Frankl/CommonBinary.lean) at $1/2$ and $h\le1$. This substitution, the optimization following (7), the interpretation of the component count, the bound for a selected subset $J$, the maximal-column reduction and the asymptotic claim (10) are written arguments. No comparison from a preprint is needed for the finite bounds. The verification does not resolve the general conjecture.

## Independent small cases

Run from the root of the repository.

```sh
python3 -IBS common/check.py | diff -u common/check.txt -
cd formal
bash replay.sh
```

The [formal instructions](../formal/README.md) give the Lean version, dependencies and platform requirements. The [Python test](check.py) uses the standard library. On four labelled points it enumerates all 4,959 nonempty union-closed families, allowing unused coordinates, and all 12,366 proper nonempty covers in them. It tests the remaining columns in increasing and decreasing order, counting an identical order once. For each experiment it constructs the joint row distribution with rational threshold transitions and checks the marginals exactly. The conditional entropy, square and loss comparisons use floating-point evaluation with tolerance $10^{-10}$. The tests include families with high frequencies. Only 316 covers meet the half cap.

Dropping closure can fail on the rows encoded by $0,1,2,5,10$ with representatives the first two bits. Dropping coverage can fail on the full two-bit cube with just one representative. The [output](check.txt) also tests the order-sensitive model in the introduction.

**Why marks cannot be changed midstream.** With a single label, take the uniform law on $00,10,11$ in that order of coordinates. The arms always agree under common thresholds. The first score is $h(1/3)$ and the second is $2/3$. After a zero first bit the second bit must be zero. If one dynamically counts that event as a marked label of mass $1/3$, the claimed total would be

$$
 h(1/3)^2 + 2(1/3)(2/3)+(2/3)^2
 =1.732156\ldots>\log_2 3 .
$$

The legal static mark has mass zero. The program verifies that the dynamic version fails and the static inequality holds.

## 中文核验范围

[混合模型模块](../formal/Frankl/CommonMixture.lean)证明 (1) 的第一个界及 (2)，包含模型后验和可达前缀的支撑条件。[代表列模块](../formal/Frankl/CommonBlocks.lean)证明 (8)，[显式计数模块](../formal/Frankl/CommonCount.lean)证明 (9)。这些有限结论直接从定义推出，无须引用外部预印本的熵引理。从二元熵切线推出 (1) 的简化常数、(7) 后的参数选择、换算所需分量数、子集 $J$ 的推论、极大列的选取和 (10) 的渐近论证仍以文字给出。

另写的[小规模检查](check.py)在四个带标号的点上遍历 4,959 个非空并封闭族以及 12,366 个非空真代表子集，进行 17,544 次共用阈值抽样。转移概率和两侧边缘用精确分数，熵值用容差 $10^{-10}$ 的浮点比较。反向测试包含漏掉并封闭、漏掉代表覆盖、颠倒读列顺序、临时扩大标记四种情形。例如在三行 $00,10,11$ 上，读到第一位为零时临时标记第二位，会给出 $1.732156\ldots$ 比特，超过总熵 $\log_2 3$。正式定理只按整组标签标记。机器检查只验证写入的命题及依赖，不能替代人工同行评审。
