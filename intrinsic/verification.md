# Verification of the four rate bounds

[Proof](README.md) · [中文正文](proof-zh.md) · [Certificate](tree.txt) · [Expected output](checked.txt) · [Finite Lean lemmas](../formal/Frankl/Intrinsic.lean)

The two implementations verify (16) of the proof with outward integer bounds. The auxiliary script checks the rational endpoints in the variance lemma. The arguments justifying the reductions, entropy inequalities and limits are written proofs. The Lean file covers selected finite steps only.

中文说明。程序核验正文 (16) 及方差引理中的端点。四棵二叉树合计 16,018 个闭矩形，分别用于完整族和部分保留的三个参数值。分支在中点分割，两个子区间共用端点。每个叶子只记录一个有理数 $R$。Python 重放从根区间开始重建叶子并重新计算不等式，无需信任生成器给出的中间值。每个矩形都检查有限多个阶数和覆盖所有更高阶数的尾界。这里的计算没有核验全部概率论证，也不构成人工同行评审。

## Reproduce offline

Run in `intrinsic/` with the Python 3.10+ standard library. The third script imports the local `replay.py`.

```sh
python3 -IBS points.py
python3 -IBS replay.py tree.txt
python3 -ESB negative.py
```

Regenerate the certificate on Linux with a C++17 compiler supporting signed 128-bit integers:

```sh
g++ -O3 -std=c++17 -Wall -Wextra -Wconversion -Werror \
    -fsanitize=undefined -fno-sanitize-recover cover.cpp -o /tmp/frankl-cover
/tmp/frankl-cover /tmp/frankl-tree.txt
cmp /tmp/frankl-tree.txt tree.txt
sha256sum tree.txt
```

The tree has SHA-256 `45b5ad763b3de63ec0ee3cf06e5fc5f3de47ccedf537bbefbeb15913d15564a4`. There are four preorder traversals in the order of the table in (16). A line `c` or `u` bisects that coordinate, rounding the midpoint down to the $10^{-12}$ lattice. Both children contain the dividing line, left child first. A positive integer ends a branch and encodes $10^{12}R$. A reader rejects incomplete trees, an excessive depth, a non-interior split, a failed inequality, or trailing data. [negative.py](negative.py) tests a missing branch, three inappropriate lengths and an interchanged split.

| Case | Leaves | Maximum depth | Largest first order covered by a tail estimate, using Python |
|---|---:|---:|---:|
| Full | 3,278 | 21 | 21 |
| Partial, $\eta=0$ | 10,235 | 22 | 14 |
| Partial, $\eta=1$ | 1,051 | 18 | 11 |
| Partial, $\eta=3/2$ | 1,454 | 19 | 10 |

## 1. What the intervals enclose

Take a box $a\le c\le b,\ l\le u\le h$ within $[.38196,.5]\times[0,1/4]$. We need only $c\ge(3-\sqrt5)/2,\ c<.5$. Testing rectangles past the lower endpoint and up to the upper endpoint supplies enclosures on the intersection. In particular $b_s\le1$ comes from the actual range. Set $q_-=1-b,\ q_+=1-a,\ x_-=1-2b,\ x_+=1-2a$.

For each order take $q_-^s\le q^s\le q_+^s<1/2$. Use $h(q_-^s)-h(b)$ for the lower entropy difference (here $h(\cdot)$ denotes binary entropy), and bound $b_s$ from above by

$$
 \min\left(1,\max\left\{\frac{s A(q_+^s)}{A(q_-)},\frac{h(q_+^s)}{h(a)}\right\}\right).
$$

Use $S_3(x_-,l)$ as a lower bound by expanding the differences in nonnegative terms. For the sharp coefficient take nonnegative lower bounds using the smaller numerator and the larger denominator in each of

$$
 \frac{A(q_-)-s A(q_+^s)}{q_+^2},\qquad
 \frac{h(a)-h(q_+^s)}{b(1-b)}.
$$

Negative numerators may be replaced by zero here since $K_s\ge0$. Apply the triple version only if $3q_-^2\ge1$. The larger entropy saving of the two methods is valid.

Use $Q=q_+^2,\ C=b(1-b)$ for $q^2,cq$ in the nonnegative expansion for $T_s$. Python uses that expansion. C++ uses the equivalent recurrences $T_1=0,\ H_1=1,\ T_{s+1}=Q T_s+H_s,\ H_{s+1}=QH_s+(Q+C)^s$, where $H_s$ is a local auxiliary variable. Use $T_s h^2$ with these upper bounds. For (13) use the upper variance, $q_-^{2s}$ below and $b+(1-b)\bar\pi_{s-1}$ with the previous upper bound. In (14) use

$$
 \frac{b\,[C(Q+3(3b-1)/2)-l^2]_+}{(q_-/2)(4a-1)}.
$$

The multipliers $\lambda_F,\lambda_D$ are nondecreasing throughout the rectangle in $c$, so use their values at $b$ as upper bounds.

## 2. Pair and higher-order tests

For $t=\ln(j/10)$ the affine mean has lower bound

$$
 t(1-q_+^s)-\ln(1+b(j/10-1)).
$$

For the support test the subtracted term is at most $t(\min(sb,1)-1+q_+^s)$. The trial numerators $j$ in the two programs are the same. All are greater than ten. $B_s$ increases with the affine mean and decreases with the variance term. For any required threshold $y$, the test $B_s\ge y$ is equivalent to $a_t,R\ge y$ and $4(a_t-y)(R-y)\ge t^2 T_su^2$. The quadratic pair bound uses $\min(2,R/b^2)((a(1-a))^2+l^2)$.

To avoid a singular loss near $c=1/2$ put

$$
 F=\frac{cq\ln(q/c)}x=\frac{1-x^2}{2}\sum_{j\ge0}\frac{x^{2j}}{2j+1},\quad
 D=d_c(z_2)=xF+h(c)-h(z_2).
$$

The series shows $F(a)\le F(c)\le1/2$ by collecting powers. Also $D\le D(b)$ since $D'=2q\ln((1+q)/q)-1\ge\ln3-1>0$ (the first term is increasing in $q$). C++ evaluates $D(b)$ as $(1-q_-^2)\ln(2-b)+q_-^2\ln q_-$, Python by the entropy formula.

Choose $A=xF+e$ with $e$ a certified lower bound on $A_2-xF$. This bound may be **positive or negative**. It is the lower entropy saving at order two plus the best available divergence lower bound minus an upper bound on $D$. For the exact pair tangent $t_2=\ln((2-c)/(1-c))$ we use the cancellation $a_{t_2}=D$ before rounding:

$$
 B_2(t_2)-D=\frac{\Delta-\sqrt{\Delta^2+t_2^2 u^2}}2,\qquad \Delta=R-D .
$$

Use $\Delta\ge R-D(b)$ and $t_2\le\ln((2-b)/(1-b))$. When $\Delta>0$ this expression is at least $-t_2^2u^2/(4\Delta)$. Since $S_3\ge2u$, an additional lower bound $e=0$ is valid if $8(1-b_2)\Delta\ge t_2^2 h$ holds throughout. A box touching $1/2$ must certify nonnegative $e$.

## 3. The line in (16)

For $g=ce/x-R\lambda$ use the lower bound $g_-$ obtained with $a/x_+$ for the multiplier of $e$ if $e\ge0$ and $b/x_-$ otherwise, and an upper bound on $R\lambda$. Thus $v=cF+g\ge aF(a)+g_-=:v_->0$ as tested by both programs. For $s\ge3$, write $n=s-2$. The inequality follows from

$$
 (na-x_+)F(a)+n g_- -e
 +\mathcal H_s+[D_s-R\bar\pi_s]_+-\eta R\bar\pi_s\ge0
$$

using lower enclosures of the last three terms. The coefficient of $F(a)$ is positive. At the first order with $n v_-\ge x_+/2+e+\ln2+\eta R$, all remaining inequalities follow from $A_s\ge-\ln2-\eta R$. The code rejects a leaf without such an order by 22. This is an all-orders bound.

## 4. Arithmetic

[cover.cpp](cover.cpp) uses a grid of $10^{-12}$, signed 128-bit products and directed integer division. A floating square root only supplies an initial guess, followed by exact integer tests on both sides of the root. Logs are reduced by powers of two to $[1,2]$. For $r$ there, write $\ln r=2\operatorname{atanh}((r-1)/(r+1))$ and keep through degree 35. The remainder is at most $2\cdot3^{-37}\cdot9/(8\cdot37)<10^{-12}$.

[replay.py](replay.py) uses Python integers, a $10^{-24}$ scale, exact powers for the binomial variances, and a different logarithm series. After the same range reduction use $-\ln(1-y)$ with $y=1-1/r\in[0,1/2]$. The remainder after degree 90 is at most $2^{-90}/91<10^{-24}$. It uses integer square roots including in the higher-order tests. Neither implementation relies on approximate logarithms. The checkers share the mathematical estimates and the certificate. Reproduction is evidence for these calculations, with a separate need to scrutinize their mathematical use.
