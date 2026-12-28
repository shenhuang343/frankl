# Frankl 反例的平均行大小比 Reimer 下界高出一个单位以上

**AI 研究稿，未经独立人工同行评审。** [English](cone.md) · [Lean 结论](../formal/Frankl/LargeGap.lean) · [核验范围](verification.md#cone-gap)

[后续证明](lines-zh.md)用两条直线把常数项推到 $53/48$。以下给出其中用到的上影估计与逐步取整方法。

设 $\mathcal F$ 是有限并封闭族，成员是互异的有限集，且至少有一个成员非空。以下称成员为行，元素为列，记 $m=|\mathcal F|$，$w(\mathcal F)=\sum_{X\in\mathcal F}|X|$。对数以 2 为底，约定 $0\log 0=0$。令
$$
 c=\tfrac32\log 3-\tfrac43=1.0441104177\ldots,\qquad
 d=11-6\log 3=1.4902249956\ldots .
$$

**定理 1。** 若
$$
 \frac{w(\mathcal F)}m\le \tfrac12\log m+c+\frac d m,
 \tag{1}
$$
则有一列至少出现 $m/2$ 次。行数与列数均不限。也可先补入空集，再用补入后的行数测试 (1)。

例如 $m=731$ 时，总大小至多 4,242 即可用 (1)。[早先的五分之一间隔](gap-zh.md)只覆盖到 3,623。对 $m\ge5$ 可以完全用整数检验 (1)，只要比较
$$
 2^{6w(\mathcal F)+8m}\le 2^{66}m^{3m}3^{9m-36}.
 \tag{2}
$$
这里 $m=731$ 只作示例。证明不需要反例规模下界、数值证书或条件熵假设。对更大平均值的情形，Frankl 猜想仍未解决。

## 1. 每个子底集上的递推条件

对非空有限列集 $S$ 和 $i\in S$，定义
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
考虑条件
$$
 \text{对每个非空 }S\text{ 都存在 }i\in S\text{ 使 }6|U_i(S)|<2^{|S|}.
 \tag{3}
$$
若所有列均出现不到一半，则 (3) 成立。若某个 $S$ 违反 (3)，固定 $S$ 外的部分，把行按这个部分分组。每组在 $S$ 内的迹族 $R$ 都并封闭，也对 $\mathcal F\cap 2^S$ 中的行取并保持稳定。[局部秩不等式](../rows/boolean-zh.md)推出每组的 $\sum_{X\in R}(2|X|-|S|)\ge0$。相加可知 $S$ 内各列出现次数的平均值至少是一半。[Lean 推导](../formal/Frankl/InsideDensity.lean)也覆盖原族不含空集的情形。

**定理 2。** 若并封闭族满足 (3)，那么在任何有限 $S$ 上，内部子族 $P=\mathcal F\cap 2^S$ 只要有 $m\ge3$ 行，就满足
$$
 w(P)\ge G(m),\qquad G(x)=\tfrac12 x\log x+cx+d .
 \tag{4}
$$
这里重新用 $m$ 表示内部行数。内部子族只保留完全落在 $S$ 中的原始行。递推过程中它可以有高频列。

由定理 2 可立刻得到定理 1。事实上，严格反例至少有五行，否则每列至多出现一次，每个非空行都和它与任意行的并相同，故至多有一个非空行，矛盾。对整个底集用 (4)。当 $m\ge5$ 时，$w=G(m)$ 会使 (2) 两端相等，而右边有因子 3，左边只有因子 2。因此 $w>G(m)$。补入空集会保持并封闭，并保留严格反例的性质。

## 2. 含指定列的那一面

从 (3) 选 $i$，置 $V=S\setminus\{i\}$。拆成
$$
 A=\mathcal F\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
记 $a=|A|$、$b=|B|$，则 $m=a+b$，$w(P)=w(A)+w(B)+b$。$B$ 并封闭，且 $X\in B,Y\in A$ 时 $X\cup Y\in B$。假设 $b>0$。令 $\uparrow B$ 为 $2^V$ 中包含某个 $B$ 的成员的所有集合。由 (3) 及[并集像不等式](relative-zh.md)，
$$
 3|\uparrow B|<2^{|V|},\qquad a|\uparrow B|\le b\,2^{|V|}.
$$
因此可取 $q=\max\{a,3b\}$，使 $q|\uparrow B|\le b\,2^{|V|}$。事实上第二式中的 $a$ 可换成 $|A\cup B|$，因为 $B$ 对这整个投影取并保持稳定。

令 $F(k)$ 为从 0 到 $k-1$ 的二进制表示中 1 的总数。对每个非负整数 $r$ 有
$$
 L_r(q):=r+1-\frac{2^r}{q}\le\frac{w(B)+F(b)}{b}.
 \tag{5}
$$
简述推导。对 $B$ 用 [Reimer 上移映射](relative-zh.md)，所得两两不交的区间 $[X,f(X)]$ 均在 $\uparrow B$ 内。若 $\ell_X=|f(X)\setminus X|$，则 $\sum_X 2^{\ell_X}\le b\,2^{|V|}/q$。区间上端点的补集构成下集，所以 $\sum_X |V\setminus f(X)|\le F(b)$。对整数 $j$ 有 $1+j\le2^j$，取 $j=r+\ell_X-|V|$ 后相加，得到 (5)。这个论证只要求 $B$ 并封闭及上述关于上闭包的界。

## 3. 密度三分之一处的增量

**引理。** 若非空并封闭族 $B\subseteq 2^V$ 满足 $q|\uparrow B|\le b\,2^{|V|}$，其中 $q\ge3b$ 为整数，则
$$
 w(B)\ge \tfrac12 b\log b+\tfrac53 b+\tfrac12 b\log\frac{q}{3b}.
 \tag{6}
$$

先在 $q=3b$ 估计 (5) 的左端。取 $M=2^k\le b<2M$，置 $t=b-M$。由 $x\log x$ 的凸性，
$$
 T=\tfrac12 kb+t\ \ge\ \tfrac12 b\log b.
$$
又有 $F(b)=F(M)+F(t)+t=T-\Phi_M(t)/2$，其中 $\Phi_M(t)=kt-2F(t)$。用[二进制边数估计](../stability/proof-zh.md)分两段。

* 若 $3b\le4M$，则 $3t\le M$，故 $\Phi_M(t)\ge 2t$。取 $r=k+2$ 后，$bL_r(3b)-F(b)-T-5b/3\ge (b-M)/3$。
* 若 $3b\ge4M$，则 $3(M-t)\le2M$，故 $\Phi_M(t)=\Phi_M(M-t)\ge M-t$。取 $r=k+3$ 后，同一差值至少为 $(2M-b)/6$。

再从 $3b$ 递增到 $q$。若 $n\ge3$，则
$$
 \tfrac12\log((n+1)/n)\le\frac1{n+1}
$$
由 $\ln(1+1/n)\le1/n$ 和 $\ln 2\ge2/3$ 即得。若 $2^r\ge n$，则
$L_r(n+1)-L_r(n)=2^r/(n(n+1))\ge1/(n+1)$。若 $2^r<n$，则
$$
 L_{r+1}(n+1)-L_r(n)=1-\frac{(n-1)2^r}{n(n+1)}\ge\frac2{n+1}.
$$
每步保留 $r$ 或把它加一，即可补上 (6) 中最后一项。参见 [RankTransfer](../formal/Frankl/RankTransfer.lean) 和 [ThirdCone](../formal/Frankl/ThirdCone.lean)。

## 4. 一次拆分的代价

记 $J(x)=x\log x$。由于 $0\le a\le q$ 且 $3b\le q$，凸性给出
$$
 \begin{aligned}
 J(a+b)-J(a)&\le J(q+b)-J(q)\\
 &\le \tfrac{3b}q\big(J(4q/3)-J(q)\big)\\
 &= b\log q+4b\log(4/3).
 \end{aligned}
$$
第一步用 $[a,q+b]$ 上的弦同时估计 $a+b,q$ 两点，第二步用 $[q,4q/3]$ 上的弦估计 $q+b$。与 (6) 相减便得到
$$
 w(B)+b\ge \tfrac12(J(a+b)-J(a))+c b=G(a+b)-G(a),
 \tag{7}
$$
因为 $1+5/3-\tfrac12\log3-2\log(4/3)=c$。参见 [WeightSecants](../formal/Frankl/WeightSecants.lean)。

## 5. 起点和归纳

若 $X$ 是非空行，用 $S=X$ 于 (3)，每个 $U_i(X)$ 都含 $X$，故 $|X|\ge3$。若 $m\ge3$，至少有两个不同的非空行，它们的并至少有四个元素。因此 $w(P)\ge3m-2$。这足以处理 $m=3,4$，因为 $G(3)=7$，$G(4)=29/3$。三行链 $\varnothing,\{1,2,3\},\{1,2,3,4\}$ 满足 (3)，在 (4) 中取等。它有高频点。

现对 $|S|$ 归纳。若 $m\ge5$，照第 2 节拆分。若 $b=0$，直接使用 $A$ 的归纳结论。若 $b>0,a\ge3$，将 (7) 与 $w(A)\ge G(a)$ 相加。每步继续使用原族在所有子底集上的 (3)。

剩下 $a\le2$。由非空行至少三元，逐一代入 $a=0,1,2$ 得
$w(A)\ge J(a)/2+2(a-1)$。又有 $J(m)-J(a)-J(b)\le m$，因为二元熵至多为一。由 (6) 得
$$
 w(P)-G(m)\ge
 2(a-1)+\tfrac83 b-(\tfrac12+c)m-d
 \ \ge\ b+a/3-7/2>0.
$$
这里用了 $c\le7/6,d\le3/2$ 和 $m\ge5,a\le2$。常数界由 $19/12\le\log 3\le8/5$ 得出，两端分别可用 $2^{19}\le3^{12}$ 和 $3^5\le2^8$ 检查。归纳完成。

## 6. 仅有内部行数限制时

先前的[五分之一估计](gap-zh.md)还适用于更弱的条件 $3|\mathcal F\cap2^S|\le 2^{|S|}$ 对 $|S|\ge2$ 成立。对这类族，若 $m=2^k\ge5$，可把五分之一改进为四分之一。令 $H$ 为上移后取补所得下集，$E=m\log m-2w(H)$。若 $E\ge m/2$，由 $w(\mathcal F)+w(H)\ge m\log m$ 即得。否则[等尺寸稳定性](../stability/proof-zh.md)给出一个大小为 $m$ 的子立方体，和 $H$ 的对称差至多为 $E$。下集允许把固定位全设成零，交的大小不会变小。故有 $2^S$ 至多缺 $E/2$ 行。用 [短区间估计](gap-zh.md) 得
$$
 w(\mathcal F)+w(H)-m\log m\ge m/3-E/2 ,
$$
从而这一分支的间隔至少为 $1/3$。[Lean 证明](../formal/Frankl/PowerGap.lean)与主定理独立。

## 7. 保留逐步取整

对总行大小另设整数下界 $D(0),\ldots,D(4)=0,0,3,7,10$。当 $m\ge5$ 时令
$$
 D(m)=\min_{0\le a<m}\left\{
 D(a)+(r+2)b-\left\lfloor b2^r/q\right\rfloor-F(b)
 \right\},
 \quad b=m-a,\ q=\max(a,3b),\ r=\lceil\log q\rceil .
$$
同样按底集大小归纳，在 (3) 下有 $w(P)\ge D(m)$。若 $b=0$，直接删除未使用的列，继续归纳。若 $b>0$，由 (5) 得到 $w(B)$ 的下界后向上取整，再加回 $b$ 和 $D(a)$。$a<3$ 的起点来自非空行至少三元。允许所有 $a$ 只会削弱下界。因为 $L_{r+1}(q)-L_r(q)=1-2^r/q$，这里使用的 $r$ 达到最大值。

例如 $D(731)=4,326$，而 $\lceil G(731)\rceil=4,243$。在 1,024 行时，两者分别为 6,270 与 6,191。[两个程序](verification.md#cone-gap)在 1,024 以内的全部条目以及从 5 开始每项取到最小值的最小 $a$ 上一致。这个递推用已形式化的 (5) 作书面推导，数表由程序复核。

## 8. 证明范围

定理 1 和 2 从有限集定义出发在 Lean 中证明。主要入口为 [ConeGap.internal](../formal/Frankl/PeelColumn.lean) 所在文件及 [ConeGap.abundant](../formal/Frankl/LargeGap.lean)。[核验记录](verification.md#cone-gap)列有独立枚举、整数复算和各模块的作用。Reimer 上移映射、Rodaro 的上闭包估计和本文使用的相对平均大小结果见[前一稿的文献说明](README.md#5-sources-and-verification)。
