# Counting rows when a free set cannot be extended

**AI research draft without independent human peer review.** [Rank argument](README.md) · [中文证明](proof-zh.md) · [Checker](trace.py) · [Integer certificate](trace.txt)

[多项式证明](residues-zh.md)把下面十二至十四列的内部行数下界分别提高到 209、146 和 399，并去掉全族行数上限。[English version](residues.md)

## 结论与证明

设 $\mathcal F$ 是有非空并集的有限并封闭族，含空集，每个元素的度数都严格小于总行数的一半。对列集 $V$ 限制到完全包含在 $V$ 内的行，记所得族为 $\mathcal A$。记 $s=|\bigcup\mathcal A|$，$\tau$ 为碰到其每个非空行所需的最少点数。这里 $\mathcal A$ 包含空行。

| $s$ | $\tau$ 下界 | $\lvert\mathcal A\rvert$ 下界 |
|---:|---:|---:|
| 11 | 6 | 292 |
| 12 | 6 | 186 |
| 13 | 6 | 126 |
| 14 | 7 | 364 |

这些是[删点计数](proof-zh.md#四内部行的计数)的另一组目标。删掉未用的点后，支撑本身是顶行。`system.target(s,-1,0,True)` 给每个非空行权重 1，空行留到最后加回。用 `system.interior` 的原不等式，把四张整数乘子表分别代入。以十三点为例，非空行数至少为 $1240666665323/10^{10}>124$，向上取整再加空行给出 126。`recount` 按嵌套集合对的实际个数重新计算，得到四个完全相同的有理下界。

当 $|V|=13$ 且其中没有八列自由时，$\tau\ge6$，所以 $s\ge11$。前三行表格均保证至少 126 行完全包含在 $V$ 内。当 $|V|=14$ 且全族至多 900 行时，如果其中没有八列自由，则 $\tau\ge7$。在支撑上用[自由集定理](proof-zh.md)得 $\tau\le\lfloor s/2\rfloor$，故 $s=14$，表格最后一行给出 364 行。相同推理在十二列中没有七列自由时给出至少 186 行。

十二列有更强的已有界。[Long 的十二列计数](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601/count.md)在相应假设下给出至少 189 条非空行。本表对四种支撑大小统一采用原来的删点系统。

## Statement and proof

Let $\mathcal F$ be a finite union-closed family containing the empty set, with nonempty union and all degrees strictly below half its size. For a set $V$ of columns, keep only rows contained in $V$. Denote this family by $\mathcal A$, its support size by $s$, and its hitting number on nonempty rows by $\tau$. The table gives lower bounds for $|\mathcal A|$, including the empty row, at the indicated support size and lower bound on $\tau$.

Delete unused points so the support is the top row. Use the same interior inequalities as in the [deletion proof](README.md), this time giving every nonempty row unit price and adding the empty row at the end. The four lists of nonnegative multiples give the scaled lower bounds in [the transcript](trace.txt). For instance the thirteen-point nonempty count is at least $1240666665323/10^{10}>124$. Round up and add one. A separate calculation in actual nested counts gives the same four rational bounds before rounding.

If 13 columns contain no free eight then $\tau\ge6$, so $s\ge11$. All three applicable lines give at least 126 rows. For 14 columns with no free eight and a full family of at most 900 rows, $\tau\ge7$. Apply the [free-set theorem](README.md) to the support to obtain $\tau\le\lfloor s/2\rfloor$. Thus $s=14$ and there are at least 364 internal rows. Likewise twelve columns with no free seven have at least 186 internal rows.

For twelve columns [Long's counting certificate](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601/count.md) gives the stronger count of 189 nonempty rows under its hypotheses. The table here uses one common system for four support sizes.

## Reproduction

From the repository root, run the original local and rank checks and then the four new tests.

~~~sh
python3 -IBS free/check.py
python3 -IBS free/recount.py
python3 -IBS free/trace.py | diff -u free/trace.txt -
~~~

The arithmetic uses Python integers and rational numbers. The two calculations share the multiplier lists and the written rank argument. The negative controls discard all the multipliers and require that the resulting estimates fail to imply the claimed thresholds.
