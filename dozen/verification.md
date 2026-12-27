# Replaying the column bound

[English argument](README.md) · [中文证明](proof-zh.md) · [Finite inequalities](calculation.md) · [Output](checked.txt)

Use Python 3.10 or newer with the standard library and a C++17 compiler supporting signed `__int128`. All tests run offline. From this directory on Linux run

```sh
set -euo pipefail
d=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv direct.cpp -o "$d/direct"
{
    sha256sum witnesses.txt
    python3 -IBS edges.py
    python3 -IBS replay.py
    "$d/direct"
    python3 -IBS negative.py "$d/direct"
} | diff - checked.txt
rm -f "$d/direct"
rmdir "$d"
```

The [83 lines](witnesses.txt) are the only numerical input. [edges.py](edges.py) checks small sizes, rounding of the analytic cutoffs and the polynomial in the [pair lemma](pair.md). [replay.py](replay.py) and [direct.cpp](direct.cpp) each read the complete list and verify the frequency cover, all sign conditions, 65 tangent and 18 direct diameter bounds, the row inequalities for every real row score, and the remaining gap. The two implementations use the same mathematics, with separate enclosures and partitions. Their closed row interval counts are 12,233 and 25,645 respectively.

* Python uses fractions, with directed rounding to units of $2^{-104}$ for elementary functions. Reduce the logarithm to $x\in[1,2]$ and use the odd series for $2\operatorname{atanh}((x-1)/(x+1))$ through degree 65. The remainder is at most $2\cdot3^{-67}/(67(1-1/9))<2^{-104}$. For exponentials use a reciprocal if needed, halve to $[0,1/4]$, then square back. The degree 25 series has error below $2(1/4)^{26}/26!<2^{-104}$. Integer floor and ceiling divisions enclose all operations.
* C++ uses intervals in units of $10^{-14}$ with widened products and explicit range checks. For $1\le x\le2$, sum $-\ln(1-y)$ through degree 52 at $y=1-1/x$. The tail is bounded by $2^{-52}/53$. For exponentials use halving to $[-1/2,1/2]$ and a degree 17 expansion, with error at most $2/(2^{18}18!)$. Both errors are smaller than one unit. The small error in the power series is added before repeated squaring. The C++ program computes mutual information directly, whereas Python uses joint and marginal entropies.

A search mesh alone failed here. The first proposal for line 83 used $H_0=3.32935137$ at $p=.46$. At $y=17509/32768$ its residual in (9) exceeds $1.98\cdot10^{-7}$. The published value is $3.32945137$. [negative.py](negative.py) checks the violation from below and requires both programs to reject the old value and nine further changes. None of these failures is a counterexample to the conjecture.

To search for more certificates, fix a band, tilt, ratio, frequency interval and trial pairs $(j,t_j)$. View $c,a,k,u,b_j$ and the endpoint multipliers as variables. On a sampling mesh, impose the diameter bound at the upper frequency using several distances. For the row bounds add a variable per sampled score to majorize the exponential, impose supporting tangents for that exponential, solve a linear program maximizing the minimum outer slack and add tangents at violations. Fit a contact point for the resulting $k,u$, round proposals to integers and verify on closed intervals. The search, mesh and optimizer are outside the acceptance test.

## Verification scope · 核验范围

The [Lean modules](../formal/README.md) prove the tilt and normalizer statements, the marked block, the power test, the algebra of selected reductions and the full [real-variable transfer](../formal/Frankl/PairCurve.lean) from two tangent tests. The entropy chain rule argument for the given family, the application of the product inequality and the numerical certificate are outside this Lean proof. This is an AI research draft without independent human peer review.

本目录两套程序各自检查整份证书。Python 用二阶导数控制弦线误差，C++ 用区间运算和一阶导数。两者分别覆盖 12,233 和 25,645 个闭区间。早期第 83 行的参数在网格点之间失效，已修正。反向测试要求两套程序都能拒绝这组旧参数和另外九组故意破坏的参数。Lean 覆盖权重选取、归一化、标记、幂测试、部分代数推导和两列切线比较。熵的链式推导、乘积不等式的应用以及数值证书仍须另行核验。本稿未经独立人工同行评审。
