# 极小反例的方向性质

**AI 研究稿，未经人工同行评审。** [返回行数证明](proof-zh.md) · [核验范围](verification.md)

下文展开 [Long 第 10 版](https://hexagonmath.org/pdf/2612.01184v10) 引理 4、5、11 的推导，核对它们在更大行数上的使用条件。还可参阅原作者的[极小列分拆](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/five-edges.md)和[六条边情形](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite551/sixedges/README.md)。

[两个基行的覆盖](cover-zh.md)把下面的四行得分不等式推广到任意完整边数。

[十五列上的加强](stopped-zh.md)在全局极小性下给出每个方向至少七条完整边。

## 投影与删行

按行数、列数依次最小化严格反例，保留空行。记 $m=2D+1$，$\delta_z=D-\deg(z)$。固定方向 $i$，记 $Q$ 为遗漏 $i$ 的行，$P$ 为其中添上 $i$ 仍在族内的行，称为基行。置
$$
 r=|P|,\qquad j_z=|\{A\in P:z\in A\}|,\qquad
 \alpha_z=\delta_z+j_z,\qquad d=\min_{z\ne i}\alpha_z.
$$
投影掉 $i$ 并去重得到并封闭族 $G$，行数 $m-r$，最大度数 $D-d$。$G$ 及其所有并集非空的并封闭子族均满足 Frankl 猜想。若没有损失行，列数也减少了。因此 $2(D-d)\ge 2D+1-r$，即 $r\ge 2d+1\ge1$。

记 $M=\bigcup Q$。对 $A\in Q,E\in P$，把 $A$ 分别与完整边的两端取并，得 $A\cup E\in P$。故 $M\in P$，$P$ 本身也并封闭。若 $A\in Q\setminus P$，则在 $G$ 中包含于 $A$ 的每一行都只能从不带 $i$ 的行投影而来。否则把带 $i$ 的原像与 $A$ 取并就得 $A\cup\{i\}$。

后面两次删行使用同一个事实。固定 $y\ne i$，从 $Q\setminus P$ 中含 $y$ 的行，按大小递增取前 $l$ 行，从 $G$ 中删除。若删除行曾是两个保留行的并，其中至少一个是包含 $y$ 的真子行。由上一段，它也属于 $Q\setminus P$，且已更早删除，矛盾。投影顶行有带 $i$ 的原像，故仍保留。

## 至少五条完整边

若 $j_z=0$，则 $z\notin M$。它只能与 $i$ 一起出现，又不出现于 $r$ 个完整边的上端，所以 $\delta_z\ge\delta_i+r>d$。这也说明凡 $\alpha_z<r$ 者都在 $M$ 中。

假设某个达到最小值 $d$ 的点 $y$ 只有 $j_y=1$。于是 $d=\delta_y+1$，只有基行 $M$ 含 $y$。至少 $r-1$ 个含 $i$ 的行漏掉 $y$。故 $Q\setminus P$ 中至少有
$$
 D-\delta_y-((D-\delta_i)-(r-1))-1
 =r-2+\delta_i-\delta_y\ge r-2d
$$
行含 $y$。每个这样的 $A$ 与任一基行取并都是含 $y$ 的基行，必为 $M$。若 $\alpha_z<r$，则 $z\in M$，且有基行漏掉 $z$，故 $z$ 在每个这样的 $A$ 中。

按上节删除 $l=r-2d$ 行。原来 $\alpha_z<r$ 的点度数降至至多 $D-d-l=D-r+d$，其余点本已至多 $D-r$。剩下 $2(D-r+d)+1$ 行，构成更小严格反例。故每个极小点有 $j_y\ge2$，于是 $d\ge2$ 且 $r\ge5$。

## 五条或六条时的共同限制

若 $r\in\{5,6\}$，则 $d=2$，每个极小点 $y$ 有 $j_y=2,\delta_y=0$。记含 $y$ 的两个基行为 $B,M$。至少 $r-2$ 个含 $i$ 的行漏掉 $y$，所以 $Q\setminus P$ 中至少有 $r-4$ 行含 $y$。

其中某行 $H$ 一定漏掉一个 $\alpha_z<r-2$ 的点 $z\ne i$。否则按前述方法删除 $r-4$ 行，所有 $\alpha_z<r-2$ 的点度数至多为 $D-2-(r-4)=D-r+2$，其余点度数也至多为这个值。剩余 $2(D-r+2)+1$ 行，矛盾。

该 $z$ 在 $M$ 中。任一遗漏 $z$ 的基行与 $H$ 取并，只能得 $B$。故 $B$ 漏掉 $z$ 且包含所有遗漏 $z$ 的基行。这样的基行至少有三个，因为 $j_z\le r-3$。设 $C_*$ 是所有遗漏 $y$ 的基行的并，它本身也是基行。

* 若 $z\in C_*$，取 $C=C_*$，再取 $B$ 以外漏掉 $z$ 的两个基行 $A,D'$。它们都在 $B\cap C$ 中，且 $B\cup C=M$，因为只有 $M$ 是同时含 $y,z$ 的基行。
* 若 $z\notin C_*$，则 $C_*\subseteq B$。每个 $v\in M\setminus B$ 只在一个基行出现，因此 $\delta_v+1>2$，即 $\delta_v\ge2$。给定支撑于极大列的非负单位总权 $w$，用 $s$ 表示行得分，$\sigma=\sum_x w_x\delta_x$，即有 $\sigma\ge2(1-w_i-s(B))$。在 $B$ 以外的普通基行中取最高分的 $C$，再任取另两个为 $A,D'$。

两种情况下都得到四个不同的普通基行，满足
$$
 s(B)+s(C)-\tfrac12(s(A)+s(D'))+\tfrac12\sigma\ge1-w_i.
$$

## 恰好五条时的次序

若 $r=5$，上述 $z$ 也达到 $d=2$，所以有极小点对应的两个不同基行 $B=B_y,C=B_z$，各自包含 $y,z$ 中恰好一个。除 $C,M$ 之外所有基行均遗漏 $z$，因而都在 $B$ 内。对极小点 $z$ 重复同一论证，得除 $M$ 外至多一个基行不在 $C$ 中，显然只能是 $B$。余下两个基行都在 $B\cap C$ 内，它们的并仍是两者之一，故可比较。记为 $L,N$，则
$$
 L\subsetneq N\subsetneq B,C\subsetneq M,\qquad B\cup C=M.
$$
这也给出基行在立方体中的若干距离下界。例如从 $M$ 到另四个基行的距离依次至少为 $1,1,2,3$。从任何一个普通基行到其余四个基行，至少有一个距离不小于 2。对 $N$ 用 $M$，对 $L$ 用 $B$，对 $B,C$ 用彼此的不可比性。

整个证明仅用到上述投影的极小性及度数不等式，没有用到 $m\le600$。
