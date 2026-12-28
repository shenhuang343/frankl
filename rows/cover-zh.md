# 每个方向都有两个基行覆盖几乎满度的列

**AI 研究稿，未经独立人工同行评审。** [English](cover.md) · [Lean 证明](../formal/Frankl/TwoBases.lean) · [核验范围](verification.md#two-covering-bases) · [投影与删行](signatures-zh.md#1-投影与第一次删行)

设有并集非空、所有点的度数都严格小于行数一半的有限并封闭族。先最小化行数，再最小化列数，取含空行的代表 $\mathcal F$。记行数 $m=2D+1$，原族中 $x$ 的度数为 $d_x$，亏量 $\delta_x=D-d_x$。$d_x=D$ 时称 $x$ 满度。

固定任一方向 $i$。令 $Q$ 为遗漏 $i$ 的行组成的族，其中添上 $i$ 仍在原族内的行称为**基行**。记基行族为 $P$，$r=|P|$，$M=\bigcup Q$，$G$ 为删去 $i$ 并合并重复行后的投影。

**定理。** 在 $G$ 中度数最高的点里，选一个在基行中出现次数最少的点 $y$。则有两个不同的基行 $B,C$ 都严格包含于 $M$，$y\in B\setminus C$，且

* 至少两个不同的基行同时严格包含于 $B$ 和 $C$。
* 若 $x\ne i$ 且 $x\notin B\cup C$，则
$$
                   d_x\le d_y-2 . \tag{1}
$$

所以除 $i$ 外，所有度数至少 $D-1$ 的点都在 $B\cup C$ 中。若 $y$ 本身未满度，则所有度数至少 $D-2$ 的点也都被覆盖，仍须除去 $i$。结论对每个方向同时成立，不限制行数、列数和完整边数。

[Long 第 10 版](https://hexagonmath.org/pdf/2612.01184v10)引理 11 给出了五条或六条完整边情形所需的得分估计，见[逐步推导](directions-zh.md)。下文对任意 $r$ 得到同形的估计，并保留了由 $d_y$ 决定的系数和相交部分的全部权重。证明只需要极小性，不使用数值排除区间。

## 1. 选出两个基行

记 $j_x=d_P(x)$。对 $x\ne i$，令 $\alpha_x=D-d_G(x)=\delta_x+j_x$。取
$$
 a=\min_{x\ne i}\alpha_x,\qquad
 y\in\arg\min_{\alpha_x=a} j_x .
$$
由[投影的删行论证](signatures-zh.md#1-投影与第一次删行)，$2\le j_y\le a$，$2a<r$，且有 $X\in Q\setminus P$ 及 $z\ne i$ 满足
$$
                 y\in X,\quad z\notin X,\quad \alpha_z < r-a . \tag{2}
$$
简述如下。$G$ 只有 $2D+1-r$ 行，因此极小性给出 $2a<r$。去掉 $i$ 若不减行数，也会减少列数。含 $i$ 的行中至少有 $r-j_y$ 行不含 $y$，故 $Q\setminus P$ 中至少有 $r-a-j_y\ge r-2a$ 行含 $y$。从中依大小由小到大删去前 $r-2a$ 行，仍保持并封闭。因为在 $G$ 中，被删行的任一含 $y$ 真子行也在此名单中且更小。余下 $2(D-r+a)+1$ 行，若 (2) 不成立，每个度数都至多 $D-r+a$，违反极小性。

任何基行与 $Q$ 中任一行的并仍为基行，所以 $M\in P$。在 $M$ 外，各点投影度数至多 $D-r$。故 $y,z\in M$，且二者均被某个基行遗漏，因为 $j_y,j_z<r$。令
$$
 B=\bigcup\{R\in Q:z\notin R\},\qquad
 C=\bigcup\{R\in Q:y\notin R\}.
$$
这两个并各自都用到一个基行，故也都是基行。由 $X\subseteq B$，有 $y\in B\setminus C$。$B,M$ 是两个不同的含 $y$ 基行，这也补上了 $j_y\ge2$ 的证明。

## 2. 同时位于两者下方的行

至少有 $M$ 一个基行同时含 $y,z$。于是同时遗漏两点的基行数至少为
$$
        r+1-j_y-j_z\ \ge\ 2+\delta_y+\delta_z, \tag{3}
$$
这里用了 $j_y=a-\delta_y$ 和 $j_z\le r-a-1-\delta_z$。这些基行都包含于 $B\cap C$，而且都不同于 $B$。

若 $z\in C$，它们也都不同于 $C$。若 $z\notin C$，则 $C\subsetneq B$，所有 $r-j_y$ 个遗漏 $y$ 的基行都同时遗漏两点。去掉 $C$ 之后至少剩 $r-j_y-1\ge a\ge2$ 行。故两种情形都能选出两个不同的公共真子行 $A,L\in P$。更精确地，公共真子行数至少为 (3) 最右端减 $\mathbf 1_{\{z\notin C\}}$。

若 $j_y=2$ 且 $z\in C$，则 $B\cup C=M$，因为 $B\cup C$ 是含 $y$ 的基行且严格大于 $B$。一般情形不使用这一等式。

## 3. 漏掉的列要损失两次

设 $x\ne i$，$x\notin B\cup C$。由 $B,C$ 的最大性，$Q$ 中每个含 $x$ 的行必同时含 $y,z$。基行 $B$ 含 $y$ 却不含 $x$。故 $j_x<j_y$。这排除了 $\alpha_x=a$，因为选 $y$ 时已在并列中最小化 $j$。于是
$$
 d_y-d_x = \bigl(d_G(y)-d_G(x)\bigr)+(j_y-j_x)\ \ge\ 1+1 .
$$
这就证明了 (1)。若正好相差两次，则两个差都恰为一。此时所有含 $y$ 的基行中恰有 $B$ 不含 $x$。

## 4. 加权推论

给各点任意非负权重 $w_x$，记 $s(R)=\sum_{x\in R}w_x$，$W=\sum_{x\ne i}w_x$，$\sigma_i=\sum_{x\ne i}w_x\delta_x$。则
$$
 s(B)+s(C)+\frac{\sigma_i}{2+\delta_y}
        \ \ge\ W+s(B\cap C)
        \ \ge\ W+\frac{s(A)+s(L)}2 . \tag{4}
$$
第一步把 $B\cup C$ 漏掉的每个点用 (1) 补回，再用容斥。第二步来自两个包含关系。若总权为一，可取 $W=1-w_i$，并可把左侧的分式放宽为 $\tfrac12\sum_x w_x\delta_x$。四个基行 $A,L,B,C$ 两两不同，都不等于 $M$。无需假设所有正权列都极大。

## 5. 两个局部检验

只看基行、遗漏行和附在列上的非负整数亏量。下面的例子检验这部分推理，不假定能由反例实现。以字母串表示行，每条列出的行再添上两个公共点 $a_0,b_0$ 得到 $P$，允许这两个点自由取舍得到 $Q$。

* 取 $\varnothing,u,v,uv,uvw,uvwy,uvwyx,uvwyxh$，标记 $\delta_x=1,\delta_h=3$，其余为零。$y,x$ 并列达到最小的 $\alpha=3$，但 $j_y=3,j_x=2$。若选 $y$，再取 $z=x$，则两基行漏掉 $x,h$，其中 $x$ 只差一次。改选 $x$，再取 $z=h$，则只漏掉 $h$，正好比 $x$ 多差两次。
* 取 $\varnothing,u,v,uv,uvy,uvz,uvyz,uvyzx$，只有 $\delta_x=3$ 非零。选 $y,z$ 时两基行不可比较，仍漏掉 $x$。

[Lean 文件](../formal/Frankl/TwoBases.lean)从 `Global` 的明确前提出发证明 `cover`、`strict_drop`、`equal_case`、`weighted` 和 `four_rows` 等结论。由假想反例归约到这些极小性前提的步骤见[书面说明](signatures-zh.md)。[小规模检验](verification.md#two-covering-bases)还覆盖至多五点的基行族。一般猜想仍未解决。
