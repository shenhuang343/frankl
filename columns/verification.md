# Reproduction and scope

[English proof](README.md) · [中文证明](proof-zh.md) · [Finite argument](calculation.md) · [Tail](tail.md) · [Run log](checked.txt)

## Reproduce the run

Clone the entire repository to include two earlier elementary-function libraries. The Python checks need only Python 3.10 or newer with its standard library. For the second implementation use Linux with a C++17 compiler, a 64-bit `long` and GMP including `gmpxx.h`. From `columns/` run

```sh
set -euo pipefail
d=$(mktemp -d)
g++ -std=c++17 -O3 -Wall -Wextra -Werror -ftrapv direct.cpp -lgmpxx -lgmp -o "$d/check"
{
    sha256sum bands.txt cert.txt
    python3 -IBS edges.py
    python3 -IBS replay.py
    "$d/check"
    python3 -IBS negative.py "$d/check"
} | diff - checked.txt
rm -f "$d/check"
rmdir "$d"
```

The three Python commands without arguments also work offline without compiling C++. None of the checks runs a numerical optimizer.

## Files

Each line in [bands.txt](bands.txt) has five integers. Divide by the scales in order.

| Values | Scales |
|---|---|
| $\tau,l,h,b,e$ | $1,10^3,10^3,10^{12},10^{16}$ |

The first two lines cover the lower frequencies through $.4043$. Each remaining line covers the upper frequencies within its size interval. The two covers both start at $10.39$ and end at $10^5$. The programs check that the same power is used on the two frequency ranges within each band.

Each line in [cert.txt](cert.txt) has the following format.

| Positions from 1 | Contents | Scales |
|---|---|---|
| 1–3 | band index from 0, $x_0,x_1$ | $1,10^{12},10^{12}$ |
| 4–9 | $c_0,a_0,k_0,c_1,a_1,k_1$ | $10^{10}$ |
| 10–15 | $A,D,C,T,E,Z$ | $10^{10}$ |
| 16 onward | quadruples $h_i,n_i,b_{0i},b_{1i}$ | $100,1,10^{10},10^{10}$ |

## Arithmetic and limitations

* [replay.py](replay.py) uses integer fractions and the [earlier rational enclosures](../dozen/replay.py) for elementary functions. See the [remainder bounds](../dozen/verification.md). It checks the scale and frequency intervals and bounds the two output exponentials by a second derivative method on every row interval. It checks each frequency endpoint, choosing the most adverse endpoint of each other scalar term by sign.
* [direct.cpp](direct.cpp) reads the integer files separately and uses GMP integers with grid $10^{-24}$. It compares the cutoff with $-\ln e$ and tests all sixteen outer endpoint combinations per trial. Logs reduce to $[1,2]$, then use the series for $-\ln(1-y)$ at $0\le y\le1/2$ through degree 80 with tail at most $2^{-80}/81$. The exponential uses halving to $[-1/2,1/2]$ and the degree 23 series with error at most $2/(2^{24}24!)$. Both remainders fit one unit. All divisions are directed. The row tests use direct enclosures and first derivatives including one-sided slopes.
* [edges.py](edges.py) uses [a separate log routine](../hidden/edges.py) with exact fractions for an odd series through degree 41. It checks constants, endpoint inequalities for the analytic range and examples. The continuous arguments, including monotonicity, are in the proof.
* [negative.py](negative.py) supplies sixteen bad inputs. In particular it reproduces a failure with a negative integrated price. A trial that would pass if the price were evaluated at the upper scale alone gives a gap below $-2$ at the lower scale. Both implementations must reject it.

The proposals were found by solving linear relaxations, adding tangents to the exponentials of the two scores at violated rows and increasing the constant term in the row bound before rounding. The [finite checks](checked.txt) accept 186 trials over 179 size intervals with two shared lower ranges. The two programs use different row partitions, respectively 10,127 and 19,241 closed intervals.

The [Lean project](../formal/README.md) proves both signs of the entropy multiplier, three choices of the moment estimate starting from binary columns, the marked normalization bounds, selected score inequalities, the pointwise discount and its finite sum. It does not formalize (H3) from the conditional entropy definitions or translate either numerical program into a Lean theorem. The proof needs the [hidden-label extension](../hidden/labels.md). These are AI research drafts awaiting independent mathematical review.

## 中文核验说明

在完整仓库的 `columns/` 目录运行上面的命令。Python 版只需标准库，C++ 版另需 GMP 开发库及 64 位 `long`。规模表前两行覆盖低频率，其余 179 行覆盖高频率。两套程序均检查全部 186 组参数。Python 用有理数和二阶导数界，C++ 用整数区间和一阶导数界，各自划分闭区间。反向测试要求两套程序均拒绝 16 组错误输入。

[形式化核验](../formal/README.md)覆盖乘数的两个分支、二阶矩的三种选择、分数标记下的归一化范围、若干得分不等式和扣减步骤。由条件熵定义推导 (H3) 的论证以及计算证书的有效性仍需另行审查。本文依赖[隐藏标签推广](../hidden/labels-zh.md)，未经人工同行评审。
