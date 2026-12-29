# The 18 quadratic identities · 18 个二次恒等式

**AI research draft without independent human peer review. AI 研究稿，未经独立人工同行评审。** [English proof](prices.md) · [中文证明](prices-zh.md) · [Exact checker](check_prices.py) · [Output](check_prices.txt)

Take $v=h-d$, $w=h+d$ and $q=Q(h)$. In blocks A, B and C respectively the formulas for $q$ are $9+48h$, $72h$ and $30$, on successive intervals with endpoints $5/18,3/8,5/12,2/3$. In every block require $1/6\le d\le\min(h,1-h)$.

令 $v=h-d$, $w=h+d$, $q=Q(h)$。以 $5/18,3/8,5/12,2/3$ 为端点顺次分成 A、B、C 三段，$q$ 分别为 $9+48h$, $72h$, $30$。每段都要求 $1/6\le d\le\min(h,1-h)$。

## 1. Domains · 分区

The test at each branch sends points satisfying $\le$ to the left child and points satisfying $\ge$ to the right. Either child works at equality. The table gives the ranges derived by intersecting all the half-planes along each path.

每处分支分别取 $\le$ 和 $\ge$，等号处任选。各行范围由路径上全部半平面的交集求得。

### [A](../formal/Frankl/SmallPrice.lean)

| Cell | Branches 分支 | $h$ | $d$ | $v$ | $w$ |
|---|---|---|---|---|---|
| A1 | $v\le 1/12,\ w\le 7/12,\ v\le 1/32$ | $[5/18,59/192]$ | $[71/288,7/24]$ | $[0,1/32]$ | $[151/288,7/12]$ |
| A2 | $v\le 1/12,\ w\le 7/12,\ v\ge 1/32,\ h\le 7/24,\ d\le 11/48$ | $[5/18,7/24]$ | $[7/36,11/48]$ | $[7/144,1/12]$ | $[17/36,25/48]$ |
| A3 | $v\le 1/12,\ w\le 7/12,\ v\ge 1/32,\ h\le 7/24,\ d\ge 11/48,\ d\le 1/4$ | $[5/18,7/24]$ | $[11/48,1/4]$ | $[1/32,1/16]$ | $[73/144,13/24]$ |
| A4 | $v\le 1/12,\ w\le 7/12,\ v\ge 1/32,\ h\le 7/24,\ d\ge 11/48,\ d\ge 1/4$ | $[9/32,7/24]$ | $[1/4,25/96]$ | $[1/32,1/24]$ | $[17/32,53/96]$ |
| A5 | $v\le 1/12,\ w\le 7/12,\ v\ge 1/32,\ h\ge 7/24$ | $[7/24,1/3]$ | $[5/24,53/192]$ | $[1/32,1/12]$ | $[1/2,7/12]$ |
| A6 | $v\le 1/12,\ w\ge 7/12$ | $[7/24,3/8]$ | $[1/4,3/8]$ | $[0,1/12]$ | $[7/12,3/4]$ |
| A7 | $v\ge 1/12$ | $[5/18,3/8]$ | $[1/6,7/24]$ | $[1/12,5/24]$ | $[4/9,2/3]$ |

### [B](../formal/Frankl/MediumPrice.lean)

| Cell | Branches 分支 | $h$ | $d$ | $v$ | $w$ |
|---|---|---|---|---|---|
| B1 | $v\le 1/12$ | $[3/8,5/12]$ | $[7/24,5/12]$ | $[0,1/12]$ | $[2/3,5/6]$ |
| B2 | $v\ge 1/12,\ d\le 7/32,\ d\le 3/16$ | $[3/8,5/12]$ | $[1/6,3/16]$ | $[3/16,1/4]$ | $[13/24,29/48]$ |
| B3 | $v\ge 1/12,\ d\le 7/32,\ d\ge 3/16$ | $[3/8,5/12]$ | $[3/16,7/32]$ | $[5/32,11/48]$ | $[9/16,61/96]$ |
| B4 | $v\ge 1/12,\ d\ge 7/32$ | $[3/8,5/12]$ | $[7/32,1/3]$ | $[1/12,19/96]$ | $[19/32,3/4]$ |

### [C](../formal/Frankl/CappedPrice.lean)

| Cell | Branches 分支 | $h$ | $d$ | $v$ | $w$ |
|---|---|---|---|---|---|
| C1 | $d\le 1/4,\ h\le 7/16,\ d\le 5/24,\ v\le 1/4$ | $[5/12,7/16]$ | $[1/6,5/24]$ | $[5/24,1/4]$ | $[7/12,31/48]$ |
| C2 | $d\le 1/4,\ h\le 7/16,\ d\le 5/24,\ v\ge 1/4$ | $[5/12,7/16]$ | $[1/6,3/16]$ | $[1/4,13/48]$ | $[7/12,5/8]$ |
| C3 | $d\le 1/4,\ h\le 7/16,\ d\ge 5/24$ | $[5/12,7/16]$ | $[5/24,1/4]$ | $[1/6,11/48]$ | $[5/8,11/16]$ |
| C4 | $d\le 1/4,\ h\ge 7/16$ | $[7/16,2/3]$ | $[1/6,1/4]$ | $[3/16,1/2]$ | $[29/48,11/12]$ |
| C5 | $d\ge 1/4,\ v\le 1/12,\ w\le 5/6$ | $[5/12,11/24]$ | $[1/3,5/12]$ | $[0,1/12]$ | $[3/4,5/6]$ |
| C6 | $d\ge 1/4,\ v\le 1/12,\ w\ge 5/6$ | $[5/12,13/24]$ | $[3/8,1/2]$ | $[0,1/12]$ | $[5/6,1]$ |
| C7 | $d\ge 1/4,\ v\ge 1/12$ | $[5/12,2/3]$ | $[1/4,11/24]$ | $[1/12,5/12]$ | $[2/3,1]$ |

## 2. Lines · 仿射下界

Write $L_i(x)=m_i x+b_i$. Each line is used only on the intervals listed. The [Lean line numbers](../formal/Frankl/ProfileLines.lean) have the same indices. They follow from doubling or reflecting the [binary profile](density.md#4-edge-profile-and-the-two-targets).

记 $L_i(x)=m_i x+b_i$。每条直线只在列出的区间使用。[Lean 中的编号](../formal/Frankl/ProfileLines.lean)与表一致，可用[二进制边界函数](density-zh.md)的加倍或反射公式验证。

| $i$ | $m_i$ | $b_i$ | Intervals 区间 |
|---|---|---|---|
| 1 | $1$ | $0$ | $[4/9,2/3]$ |
| 3 | $0$ | $1/2$ | $[3/16,5/6]$ |
| 4 | $-1$ | $1$ | $[1/3,7/12]$ |
| 7 | $1$ | $1/4$ | $[1/12,5/24]$ |
| 9 | $1$ | $1/4$ | $[1/3,5/12]$ |
| 10 | $-3$ | $3$ | $[5/6,1]$ |
| 13 | $1$ | $1/4$ | $[1/12,5/12]$ |
| 15 | $-2$ | $2$ | $[2/3,1]$ |
| 19 | $0$ | $5/8$ | $[3/8,11/24]$ |
| 21 | $-1$ | $5/4$ | $[7/12,3/4]$ |
| 22 | $2$ | $1/8$ | $[7/144,1/12]$ |
| 25 | $4$ | $0$ | $[0,1/12]$ |
| 31 | $-3$ | $2$ | $[11/24,1/2]$ |
| 35 | $-1$ | $5/4$ | $[7/12,11/12]$ |
| 38 | $2$ | $1/8$ | $[1/12,19/96]$ |
| 40 | $0$ | $5/8$ | $[9/16,11/16]$ |
| 48 | $1$ | $5/16$ | $[5/32,11/48]$ |
| 52 | $-2$ | $3/2$ | $[5/12,1/2]$ |
| 56 | $3$ | $1/16$ | $[1/32,1/12]$ |
| 64 | $5$ | $0$ | $[0,1/24]$ |
| 71 | $3$ | $-1$ | $[73/144,13/24]$ |
| 79 | $4$ | $-1/2$ | $[1/4,13/48]$ |
| 102 | $2$ | $-1/2$ | $[1/2,7/12]$ |
| 111 | $1$ | $1/16$ | $[151/288,7/12]$ |
| 117 | $-1$ | $3/4$ | $[5/24,1/4]$ |
| 197 | $1$ | $1/16$ | $[13/24,29/48]$ |
| 266 | $4$ | $-3/2$ | $[1/2,25/48]$ |
| 267 | $2$ | $-15/32$ | $[17/32,53/96]$ |

An independent way to check the lines uses $P_0(x)=\min(2t,1-t)$ with $t=\min(x,1-x)$, and $P_{k+1}(x)=t+P_k(2t)/2$. Then $\phi(x)\ge P_k(x)$ at all dyadic arguments. Indeed apply $\phi(t)\ge2t$ for $t\le1/3$ and $\phi(t)\ge1-t$ for $t\ge1/3$, then use the recursion. The checker compares $P_6$ with each line at both endpoints and at all intervening multiples of $1/384$. Every break of $P_6$ is on this grid since the breaks of $P_0$ are multiples of $1/6$ and each step halves the mesh.

独立检查法取 $t=\min(x,1-x)$，令 $P_0(x)=\min(2t,1-t)$ 以及 $P_{k+1}(x)=t+P_k(2t)/2$。在二进有理数处有 $\phi(x)\ge P_k(x)$。起始步在 $t\le1/3$ 用 $2t$，在 $t\ge1/3$ 用 $1-t$。迭代六次后所有转折点都落在步长为 $1/384$ 的网格上，因为初始网格步长为 $1/6$，每次减半。程序比较区间端点与中间全部网格点，覆盖整段。

## 3. Identities · 恒等式

Use $s_{ij}=d+(L_i(v)+L_j(w))/2$ and $y_k=L_k(2d)$. In $A_0,B_0,C_0$ of [Section 4](prices.md#4-three-quadratic-comparisons) substitute $s_{ij},y_k$ for $s,y$, giving $A_{i,j,k},B_{i,j,k},C_{i,j}$. The substitution decreases or preserves each margin. The column $F$ is a positive combination of these lower bounds.

在[证明第 4 节](prices-zh.md)的 $A_0,B_0,C_0$ 中，分别用 $s_{ij}=d+(L_i(v)+L_j(w))/2$ 和 $y_k=L_k(2d)$ 代替 $s,y$，得到三个下界 $A_{i,j,k},B_{i,j,k},C_{i,j}$。表中 $F$ 是这些下界的正系数组合。

For $x\in\{h,d,v,w\}$ write $x_l=x-\min x$, $x_u=\max x-x$ using the cell ranges above. In every row the identity is $F=G+c$. The indices $l,u$ indicate lower and upper endpoints. Each $G$ is a sum of nonnegative terms.

对 $x\in\{h,d,v,w\}$，按该行范围取 $x_l=x-\min x$, $x_u=\max x-x$。每行的等式为 $F=G+c$。下标 $l,u$ 分别指下端点、上端点，$G$ 全部由非负项组成。

| Cell | $F$ | $G$ | $c$ |
|---|---|---|---|
| A1 | $3B_{64,111,1}$ | $1976h_l v_l+2136h_l v_u+36h_l w_u+44v_l^2+64v_u w_l$ | $5/288$ |
| A2 | $18B_{22,3,19}+13B_{22,4,19}$ | $556h_l h_u+32h_l v_u+868d_u^2+248d_u v_l$ | $3503/1728$ |
| A3 | $5B_{56,71,31}$ | $1216h_l v_l+2800h_l v_u+180h_l w_u+1224d_l v_l+1404v_l^2$ | $365/2304$ |
| A4 | $B_{64,267,266}$ | $468h_l v_u+48d_l d_u+4524d_l v_l+2496v_l^2+2112v_u w_l$ | $3/32$ |
| A5 | $5B_{56,102,4}$ | $1368h_l v_l+1416h_l v_u+120h_l w_u+24v_l^2+156v_u w_l$ | $95/384$ |
| A6 | $4B_{25,21,3}$ | $6h_l w_l+72d_u^2+42v_l v_u+111v_l w_u+3w_l^2$ | $1/3$ |
| A7 | $36A_{7,1,4}+17A_{7,3,4}$ | $1440h_l h_u+576d_l^2+324d_u v_l+372v_l^2$ | $37/6$ |
| B1 | $17B_{25,3,35}+7C_{25,3}$ | $768h_l^2+576h_l w_l+1128d_u v_l+240v_l w_u$ | $5/4$ |
| B2 | $A_{3,197,4}$ | $284h_u v_l+224h_u v_u+48v_u^2+24v_u w_u$ | $1/96$ |
| B3 | $7A_{48,40,19}$ | $1740h_u v_l+1348h_u v_u+84h_u w_u+280v_u^2+112v_u w_u$ | $7/32$ |
| B4 | $C_{38,21}$ | $144h_u d_u+48h_u v_l+192h_u v_u+36d_u w_u+72v_u^2$ | $29/384$ |
| C1 | $11A_{117,21,4}+A_{117,21,9}$ | $3168h_l d_l+2304h_l d_u+576h_l w_u+288v_l^2$ | $1/4$ |
| C2 | $A_{79,21,4}$ | $228h_l w_l+480d_l d_u+336d_l v_l+1152d_u v_l+312v_l v_u$ | $1/12$ |
| C3 | $113A_{48,40,52}+21C_{48,40}$ | $10404h_l d_u+65872h_l v_l+72652h_l v_u+4980d_l^2$ | $227/12$ |
| C4 | $115A_{3,35,4}+5C_{3,35}$ | $4612h_l v_u+1380h_l w_u+1448d_u v_l+1852v_l^2$ | $885/64$ |
| C5 | $C_{25,3}$ | $2052h_l v_l+2154h_l v_u+6d_l v_u+102v_l^2$ | $41/24$ |
| C6 | $7B_{25,10,15}+3C_{25,10}$ | $2200d_l v_l+168d_u^2+3028d_u v_l+420v_l v_u$ | $0$ |
| C7 | $8C_{13,15}$ | $792h_l d_u+123h_l v_l+195h_l v_u+792d_l^2+72v_l^2$ | $83/6$ |

**C6.** The term $168d_u^2$ vanishes only at $d=1/2$. Then $d\le h\le1-d$ forces $h=1/2$. This is the only possible equality case for a nonempty cut.

**C6。** 其中 $168d_u^2$ 仅在 $d=1/2$ 时为零，进而 $d\le h\le1-d$ 迫使 $h=1/2$。这给出非空截集唯一可能的取等情形。
