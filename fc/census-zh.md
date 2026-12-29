# 用三列计数把 Frankl 完备性的内部密度界降到 39/148

**未经独立人工同行评审的 AI 研究稿。** [English](census.md) · [55 个恒等式](triple-identities.md) · [Lean 主定理](../formal/Frankl/TripleDensity.lean) · [核验范围](verification.md#three-column-counts)

设 $V$ 有 $n\ge2$ 个标记列，$P$ 是有限集合的有限族。称集合为行。记 $\langle P\rangle$ 为用 $P$ 的子族取并得到的所有行，包括空并。给定任意族 $B$，其在 $V$ 上的内部密度为 $|B\cap2^V|/2^n$。并封闭扩张 $H\supseteq P$ 可引入任意有限个新列。

**定理 1。** 若
$$
 \boxed{\quad 148|\langle P\rangle\cap2^V|\ge39\cdot 2^n,\quad}
$$
则每个有限并封闭扩张 $H$ 中，都有某一标记列出现至少 $|H\cup\{\varnothing\}|/2$ 次。特别地，$P$ 在 $V$ 上 Frankl 完备。缺空行时必有标记列严格过半。

**定理 2。** 若 $H$ 自身的内部密度属于 $[39/148,1/2)$，则必有标记列在 $H$ 中严格过半。更一般地，若其内部密度至少为 $39/148$ 且标记列都至多出现一半，则 $\varnothing\in H$。令 $F=\{i\in V:\{i\}\in H\}$，$N=V\setminus F$。从 $H$ 的任何行出发，任意改动 $F$ 中的列后仍在 $H$ 中，且内部行只能如下。

| $\# N$ | $H\cap 2^V$ | 密度 |
|---|---|---|
| 0 | $2^V$ | 1 |
| 1 | $2^F$ | $1/2$ |
| 2 | $2^F\cup\{N\cup X:X\subseteq F\}$ | $1/2$ |

例如九个标记列时，定理 1 需要的内部行数从[上版的 141](sections-zh.md) 降到了 135。定理 2 计入实际扩张的全部内部行。仅凭指定的并的密度低于 $1/2$ 无法保证严格多数，整个立方体就是所有列恰好取半的扩张。

## 1. 删三列后还剩多少行

以下常数固定为
$$
 p=\frac{39}{148},\quad K=\frac{3p}{2},\quad C=\frac{67}{148},\quad c=\frac{10}{148}.
$$

先证明一个只用三种计数的充分条件。设 $B\subseteq 2^V$，$M=2^{n-1}$，令 $r(S)=|\{X\in B:X\cap S\ne\varnothing\}|/M$。假设
$$
 r(\{i\})\ge p,\qquad r(\{i,j\})\ge K,\qquad r(\{i,j,k\})\ge 7p/4 \tag{1}
$$
对各自任意互异的列都成立。$B$ 本身不必并封闭。对每列令
$$
 B_i=\{X\in B:i\in X\},\quad
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},\quad
 x_i=|B_i|/M,\quad u_i=|\Gamma_i|/M .
$$
用原计数与向上闭包的计数给出权重
$$
 f_i=(2x_i+u_i)/3,\qquad q_i=\min(C,f_i),\qquad w_i=c+q_i. \tag{2}
$$
我们将证明这些正权重通过[逐面判据](proof-zh.md)，故 $B$ 在 $V$ 上完备。若需正整数权重，乘 $444M$ 即可。

先说明定理 1 如何随之得到。在 $V$ 的子集中取极小的 $W$，满足 $|W|\ge2$ 且 $\langle P\rangle$ 在其上的内部密度至少为 $p$。将 $W,\langle P\rangle\cap2^W$ 重新记为 $V,B$。若 $2\le n\le4$，行数是整数，至少分别为 $2,3,5$，满足 [11/40 定理](sections-zh.md)。若 $n\ge5$，删去任意 $l=1,2,3$ 列后剩下少于 $pM/2^{l-1}$ 行，原有至少 $2pM$ 行，故有 (1)。将完备性用于 $H\cup\{\varnothing\}$ 即可，因为它包含所有给定的并，且添空行不改变各列的出现次数。[Lean](../formal/Frankl/TripleDensity.lean)

## 2. 一次补列带来的成对约束

固定 $i$，记 $U=V\setminus\{i\}$。取任意向上封闭的 $\mathcal A\subseteq 2^U$，要求其中每条行都与 $B_i$ 中每条行相交。令
$$
 h=1-|\mathcal A|/M,\quad
 \delta_j=\frac{2|\{X\in\mathcal A:j\in X\}|-|\mathcal A|}{M},\quad v_j=h-\delta_j
 \quad(j\in U).
$$
沿 $j$ 方向进入 $\mathcal A$ 的边数除以 $M$ 即为 $\delta_j$，故 $0\le\delta_j\le\min(h,1-h)$。记 $s=\sum_{j\in U}\delta_j,\ t=\sum_{j\in U}\delta_j^2,\ z=\sum_{j\in U}w_j\delta_j$。逐面判据要求
$$
 z\ge(c+q_i)(1-h). \tag{3}
$$

取 $V$ 中的补集将 $\Gamma_i$ 单射到 $2^U\setminus\mathcal A$，所以 $p\le x_i\le u_i\le h$。其中含 $j$ 的可用位置只有 $Mv_j/2$ 个，因此 $\Gamma_i$ 中缺 $j$ 的行至多有 $Mv_j/2$ 条。于是
$$
 x_j\ge K-v_j/2,\qquad x_j\ge x_i-v_j/2,\qquad u_j\ge u_i-v_j .
$$
前两式来自 $B_i\subseteq\Gamma_i$ 和 (1)。对于第三式，$\Gamma_i\setminus\Gamma_j$ 中含 $j$ 的行删去 $j$ 后仍在 $\Gamma_i$，因为作为见证的 $B_i$ 中的行必缺 $j$。所以差集大小不超过 $\Gamma_i$ 中缺 $j$ 的行数的两倍。[Lean](../formal/Frankl/TripleClosure.lean)

令 $q=q_i$，$Q=\min(h,C)$，则 $q\le Q$。由上式和 $C\ge K$，
$$
 q_j\ge p,\qquad q_j\ge q-2v_j/3,\qquad
 a_j=q_j-K+v_j/2\ge\max(0,q-K-v_j/6). \tag{4}
$$

**成对约束。** 先不截断 $f_j$，令 $a'_j=f_j-K+v_j/2$。对不同的 $j,k\in U$ 有
$$
 a'_j+a'_k\ge G(q),\qquad G(q)=q-(h+2p)/3. \tag{5}
$$
为证明这一点，记 $b_j=|B_j\setminus B_i|/M$，$y_k=|\{Y\in\Gamma_k:i\notin Y\}|/M$。把碰到 $\{i,j,k\}$ 的行按第一个命中的列分组。第三组中的每条 $X$ 都给出 $\Gamma_k$ 中缺 $i$ 的两条行 $X,X\cup\{j\}$。两组像由是否含 $j$ 区分，删去 $j$ 可还原原行。因此
$$
 x_i+b_j+y_k/2\ge 7p/4.
$$
另一方面 $x_j\ge x_i-v_j/2+b_j$，$u_k\ge x_i-v_k/2+y_k$。代入得
$$
 2x_j+u_k+v_j+v_k/2\ge 7p/2+x_i.
$$
交换 $j,k$ 再相加，得到 $a'_j+a'_k\ge 2(x_i-p)/3$。由 $3q\le2x_i+u_i\le2x_i+h$ 得 (5)。[双计数](../formal/Frankl/TripleRows.lean) · [成对约束](../formal/Frankl/TripleCensus.lean) · [列权重](../formal/Frankl/TripleFees.lean)


## 3. 逐面测试若失败会怎样

记 $\phi(x)$ 为密度 $x$ 时最小边界边数除以整个立方体的顶点数。对二进有理数，$\phi(x)=\phi(1-x)$，在 $x\le1/2$ 时有 $\phi(x)=x+\phi(2x)/2$。[边界估计](density-zh.md)给出 $s\ge\phi(h)$，当 $h\ge2/3$ 时有 $s\ge2(1-h)$。因 $2(c+p)>c+C$，此时 (3) 成立。以下只需考虑 $p\le h\le2/3$。

假设 (3) 失败。对某个方向记 $d=\delta_j,\ v=h-d,\ w=h+d$。为避免混淆，以下无下标的 $w$ 仅表示截面缺失率。定义
$$
\begin{aligned}
 F&=(c+p)s-(Q+c)(1-h),\\
 D&=F+(Q-p-2v/3)d,\\
 L&=F+(C-p)d,\qquad R=2(C-Q)+5(h-p)/3-d,\\
 T&=(c+K-h/2)s+t/2-(Q+c)(1-h),\\
 A&=T+G(Q)s/2,\\
 B&=T+G(Q)(s-d),\\
 E&=B+(Q-K-v/6)(2d-s).
\end{aligned}\tag{6}
$$
这里的 $B$ 是一个数。由 (4) 先给每列用下界 $p$，或对所取方向改用 $q-2v/3$，分别得 $F<0$ 和 $D<0$。两式中将 $q$ 提升到 $Q$ 只会减小或保持下界，因为 $d\le1-h$。由 $F<0$ 可得 $s<2(1-h)$。

**先处理截断。** 若有 $f_j>C$ 且 $a_j\le G(q)$，取该列为所考察的方向。由 $q_j=C$ 和其他列的下界 $p$ 得 $L<0$。由 $C-K+v/2\le G(q)\le G(Q)$ 得 $R\le0$。尤其 $d\ge5(C-p)/3>1/10$。这一方向无须最大。

若没有这样的列，则截断后仍有 $a_j+a_k\ge G(q)$。这是因为发生截断的项自身已大于 $G(q)$，其余项非负。并且
$$
 z=(c+K-h/2)s+t/2+\sum_j a_j\delta_j.
$$
分两种情况。

1. 若 $\sum_j a_j\delta_j\ge G(q)s/2$，取最大的 $\delta_j$ 为 $d$。此时 $A<0$，因为把 $q$ 换成 $Q$ 的系数为 $s/2-(1-h)\le0$。
2. 否则有一项 $a_j<G(q)/2$，其余各项都至少为 $G(q)-a_j$，于是
$$
 \sum_k a_k\delta_k\ \ge\ G(q)(s-d)+a_j(2d-s),\qquad d=\delta_j .
$$
若 $2d\le s$，右侧至少为 $G(q)s/2$，矛盾。故 $2d>s$，该方向最大。对 $a_j$ 先后用 (4) 中的两个下界即得 $B<0,\ E<0$。将 $q$ 提升到 $Q$ 的系数分别为 $s-d-(1-h)$ 与 $d-(1-h)$，均非正。

综上，只需排除三种失败情形。[Lean 推导](../formal/Frankl/TripleBranches.lean)

| 情形 | 必须同时成立的条件 | 方向 | 恒等式分块 |
|---|---|---|---|
| 1 | $F,D,A<0$ | 最大 | A、B |
| 2 | $F,D,B,E<0$ | $2d>s$ | C、D |
| 截断 | $L<0,\ R\le0$ | 任意 | E、F |

## 4. 排除全部情形

沿所选方向切开 $\mathcal A$，两侧截面缺失率为 $v,w$，两侧之差占各自立方体的比例为 $2d$。边界分解给出
$$
 s\ge d+(\phi(v)+\phi(w))/2.
$$
对最大方向还有 $t\le ds$ 及以下[矩估计](density-zh.md)与[布尔导数估计](prices-zh.md)。
$$
\begin{aligned}
 s+2t&\ge 4h(1-h),\\
 s+4t&\ge 4h(1-h)+d,\\
 s+2t&\ge 4h(1-h)+\phi(2d)/4-d+2d^2.
\end{aligned}\tag{7}
$$

**最大方向不超过 $1/10$。** 此时 $s\ge(10/3)h(1-h)>2d$，只余情形 1。若 $h\ge1/2$，上述下界直接给出 $F\ge0$。若 $h\le1/2$，用 (7) 第一行得
$$
 A\ge m s-(Q+c-h)(1-h),\qquad
 m=c+K-h/2+G(Q)/2-1/4.
$$
在 $p,C,1/2$ 三点，$m$ 分别为 $3/37,11/222,2/111$，而 $(10/3)hm-(Q+c-h)$ 分别为 $5/1369,355/49284,13/1332$。前者分段仿射，后者在两段上分别为凹二次式，所以两者均为正。故 $A>0$。[Lean](../formal/Frankl/TripleSmall.lean)

**所选方向至少为 $1/10$。** [恒等式表](triple-identities.md)按三种情形分别覆盖整个 $p\le h\le2/3,\ 1/10\le d\le\min(h,1-h)$，共 55 块。每个区域的检验步骤如下。

* 对 $A,B,E$ 先用 (7) 后两行之一为 $t$ 给出下界。表中上标 $V$ 使用末行，上标 $W$ 使用倒数第二行。
* 用列出的仿射函数下界替换 $\phi(v),\phi(w)$ 以及必要时的 $\phi(2d)$，并代入 $s$ 的下界。每次所替换变量的系数都非负。
* 各行给出等式 $I=J+c_0$。左侧是相应失败条件的正系数组合，右侧是若干非负乘积加非负常数。常数为正的有 51 行。剩下四行的左侧至少包含一项在失败时严格为负的量，因此也得到矛盾。

举例说，$h=d=3/8$ 时可以有 $s=5/8,\ t=11/64$，对应三个非零方向 $3/8,1/8,1/8$。这时 $B=0$，见表中 C4。此处必须允许非严格下界。这个数值等号并未说明原集合族的密度阈值最优。

于是 (3) 对所有方向和所有截集成立，定理 1 得证。[Lean 分区](../formal/Frankl/TripleRegions.lean) · [合并](../formal/Frankl/TripleCompare.lean) · [独立有理数检查](check_triples.py)

## 5. 严格多数与分类

假设每个标记列在 $H$ 中都至多出现一半。若内部密度至少为 $p$，定理 1 说明 $\varnothing\in H$。若密度又小于 $1/2$，由于 $p>1/4$，[删除短行的论证](atoms-zh.md)给出至少三列的子集 $W\subseteq V$，其内部密度不减，且 $H\cap2^W$ 在 $W$ 上不完备。这与定理 1 矛盾。故密度至少为 $1/2$，[已有分类](equality-zh.md)给出定理 2 的其余结论。Lean 证明在固定的有限环境中也适用，直接用[极小非空行的定量估计](../formal/Frankl/StrictAtoms.lean)排除剩余情形。[Lean 分类](../formal/Frankl/TripleEquality.lean)
