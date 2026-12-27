# Verification of the signal theorem

[English proof](README.md) · [中文证明](proof-zh.md) · [Scalar comparison](scalar.md) · [Lean instructions](../formal/README.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## What is proved in Lean

The [last module](../formal/Frankl/SignalFamily.lean) uses an actual finite family of finite sets. `Closed` is the condition $r,s\in\mathcal F\Rightarrow r\cup s\in\mathcal F$. `degree` counts rows containing a given point. `Biased` uses joint masses, so a null label causes no division by zero. `uniform` assigns each row reciprocal family size.

* `Frankl.SignalFamily.family` proves (1) for arbitrary finite inputs with a row and label identifying each input atom. For a randomized signal one can take the atoms to be the possible pairs of row and label, with their joint law. The conditional entropy is written as joint entropy less label entropy.
* `Frankl.SignalFamily.uniform_bias` and `half` give the finite inequality for a deterministic label on the uniform family. `label_frequency` eliminates all scalar parameters. For $m>1$ and $\beta=1/2$ it finds a point with frequency $p$ satisfying $p\ln m\ge0.42024650111937058(\ln m-2H(B))$.
* `Frankl.SignalFamily.frequency` derives the weaker unconditional conclusion $p>0.38288525996679779$ from just $m>1$, nonempty finite ground and closure.
* `Frankl.SignalRoot.exist` proves existence of the constants. `Parameters.majorant` and `Parameters.unique` verify the diagonal bound and unique maximizer. `Frankl.SignalSharp.optimal` checks the obstruction for the displayed pointwise class.

The statements use no assumed entropy comparison. The proofs include the Gram expansion, diagonal analysis, mixed derivative, arithmetic enclosures, conditional pair calculation and a finite induction. They do not import a proof from another Frankl project. Converting the finite bounds into statements about sequences, comparing papers and interpreting the scalar sharpness example are written arguments. None of the theorems gives a half bound for arbitrary families.

## How the finite induction accounts for closure

For a current pair of input prefixes, retain the subset of all possible outputs agreeing with the corresponding union prefix. The potential is its log cardinality. Each new column splits that subset into disjoint parts. The [log-sum inequality](../formal/Frankl/Information.lean) bounds the expected decrease below by the binary entropy of the union bit. [SignalCap](../formal/Frankl/SignalCap.lean) proves that each positive-probability branch has a witness, including in the dependent experiment. A null cell contributes zero to the expectation. The convention $\ln 0=0$ in Lean is harmless for those cells.

[SignalHistory](../formal/Frankl/SignalHistory.lean) extends the common sign sequence and proves the marginal law and conditional label preservation. [SignalTree](../formal/Frankl/SignalTree.lean) iterates the two potentials, each starting at $\ln m$. When no columns remain, the partition identifies the input and the remaining potential is nonnegative.

## Reproduction

From the repository root, run

```sh
python3 -IBS signals/check.py | diff -u signals/check.txt -
cd formal
lake build Frankl.SignalFamily
lake env lean -DwarningAsError=true Audit.lean
```

Use [the full replay](../formal/README.md) to check the listed declarations with the six kernels. That export includes the earlier project results. To find the exact theorem types and axioms, search [the recorded output](../formal/check.txt) for `Frankl.SignalFamily`. The external kernels check proof terms and their dependencies. Matching the mathematical question with the theorem statement still requires reading that statement.

The standard-library [companion program](check.py) reads no coefficient table. Starting with a polynomial $P$ and a positive polynomial $Z$, it differentiates $P\ln Z$ by writing its $n$th derivative as $P^{(n)}\ln Z+T_n/Z^n$. It updates

$$
 T_{n+1}=P^{(n)} Z' Z^n + T'_n Z-nT_n Z'.
$$

After five steps it clears $100[g(1-g)(1-x)(1+x)]^5$ and makes the positive-variable substitutions in the paper. The resulting 374 nonzero coefficients are positive. The Lean proof uses a smaller multiplier with 310 coefficients. Both expansions give the same sign. The program also checks the displayed digits by rational series with longer tails and rejects the altered coefficient zero. Its [short output](check.txt) is a consistency test. The Lean proof does not use this output.

## 中文核验边界

[集合族模块](../formal/Frankl/SignalFamily.lean)从有限集合的并封闭定义出发。`family` 的输入允许带标签的任意有限联合分布，要求行和标签合起来能唯一确定输入原子。`uniform_bias` 和 `half` 处理均匀行的确定性分组。`label_frequency` 直接给出 $p\ln m\ge0.42024650111937058(\ln m-2H(B))$。`frequency` 不要求标签条件，给出 $p>0.38288525996679779$。用到的熵不等式、对数界、系数表、随机历史和有限归纳都已进入 Lean。转换为渐近结论、与文献对照及单列例子的解释属于书面推导。机器检查只能核验实际写出的命题和依赖，不能替代人工同行评审。
