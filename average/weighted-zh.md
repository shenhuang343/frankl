# 平均大小判据的加性常数达到 15/8

**未经独立人工同行评审的 AI 研究稿。** [English](weighted.md) · [Lean 定理](../formal/Frankl/FifteenEighths.lean) · [独立算术复核](check_weighted.py) · [验证范围](verification.md#fifteen-eighths)

[英文预印本与引用](https://shenhuang343.github.io/frankl/frankl-mean-15-8.html) · [Hexagon 2612.11168v1](https://hexagonmath.org/2612.11168v1) · [PDF](../docs/frankl-mean-15-8-v1.pdf)

设 $P$ 是由有限集组成的有限并封闭族，至少有一个成员非空。把不同的集合称为行，元素称为列。记 $m=|P|$，$w(P)=\sum_{X\in P}|X|$。下文的对数均以二为底，约定 $J(x)=x\log x$，$J(0)=0$。不等式中的有限小数均为精确值。

**定理。** 若
$$
 \boxed{\quad\frac{w(P)}m\le\frac12\log m+\frac{15}8\quad}
 \qquad\Longleftrightarrow\qquad
 2^{8w(P)}\le m^{4m}2^{15m},
 \tag{1}
$$
则至少有一列在不少于一半的行中出现。也可以取 $m=|P\cup\{\varnothing\}|$ 检验 (1)，结论仍针对原族 $P$。

因此，假如有一个 731 行的反例，总大小至少为 4,848。若缺空集，则至少为 4,856。[11/6 判据](adjacent-zh.md)给出的两个数分别是 4,818 和 4,825。这项结果约束总大小，Frankl 猜想的一般情形仍未解决。

本次增加的一步是在删列过程中，持续计算指定列集上的出现次数。可以先固定整条删列次序，**再选参照列集**。把相应的迹表达式乘以 $1/5$ 加入原估计后，稀疏部分有了四档更强的下界。分别用两个参照列集，就得到作用在同三个子族上的两条不等式。

[Lean 证明](../formal/Frankl/FifteenEighths.lean)以[内部条件下最优常数](refinement-zh.md)所用的 90 条局部估计为前提，覆盖最后计算的全部 88 个分支。局部估计本身的推导以及 5,069 个证书叶节点的核验仍在 Lean 之外。本文不依赖反例至少有 731 行的结论。

## 1. 三个子族与初始不等式

假设所有列出现的次数都严格小于行数的一半。设
$$
 E(H)=2w(H)-J(|H|),\qquad K(H)=4|H|-E(H),\qquad P_V=P\cap2^V.
$$
目标为 $K(P)<m/4$。处理小子族只需先证 $m\ge39$。

由[小行数论证](adjacent.md#1-setup-and-a-short-count-reduction)已有 $m\ge31$。若存在不足 39 行的反例，取行数最小的一个。保留每种非零列的一个代表，共 $n$ 列。投影后仍有 $m$ 行，所有列的频率仍严格小于一半。令 $d_0=\lfloor(m-1)/2\rfloor$，同一论证给出 $2n+(m-d_0)\le2d_0+2$。投影后的总大小 $w'$ 至多为 $nd_0$，故当 $m=31,\ldots,38$ 时，$6w'$ 的上界依次为
$$
 720,\ 630,\ 768,\ 768,\ 918,\ 816,\ 972,\ 972 .
$$
逐项代入都有 $2^{6w'}\le m^{3m}2^{11m}$，与旧判据矛盾。见 [WeightStart](../formal/Frankl/WeightStart.lean)。

取 $k=\lfloor\log(7m)\rfloor-1$，则 $7m/4\le N=2^k\le7m/2$。把每列出现次数的上界相加，再用 7/4 判据，即知实际出现的列至少有 $k+2$ 个。见[列数估计](../formal/Frankl/AdjacentBound.lean)。

沿用[选影子最小的列删除](signed.md#2-which-increments-suffice)的方法。在当前非空列集 $S$ 内，选择使下列数量最小的列 $i$，即有多少个 $Y\subseteq S$ 使得存在行 $R\in P$ 满足 $i\in R\subseteq Y$。删除 $i$，保留完全落在 $S\setminus\{i\}$ 内的行。剩 $k$ 列时停止。倒序看最后三个列集，记为
$$
 V,\quad W=V\cup\{i\},\quad U=W\cup\{j\},\qquad |V|=k.
$$
令 $A=P_V$，$B=P_W$，$C=P_U$，行数依次为 $X,Y,Z$，相应的 $K$ 值记为 $a,b,c$，另记 $g=K(P)$。于是 $0\le X\le Y\le Z\le m$。

所有这样得到的子族都继承[内部条件](truncation.md#1-internal-rows)。对于有 $s$ 行的子族 $H$，用
$$
 \begin{array}{ll}
 s\ge10 &: K(H)\le .456s,\\
 s\le9 &: 39s\le9m,\qquad K(H)\le(23/195)m.
 \end{array}\tag{2}
$$
第一行来自[内部条件下的平均大小定理](refinement-zh.md)，它给出 $E(H)/s>28/15+\log(16/5)>3.544$。第二行来自 [AdjacentRows](../formal/Frankl/AdjacentRows.lean) 的 $K(H)\le23/5$ 和 $m\ge39$。计算中对 $A,B$ 使用 (2)。

对于相邻的两对 $(X,Y,N,a,b)$ 和 $(Y,Z,2N,b,c)$，还保留[上篇的 (4) 及 (6) 至 (9)](adjacent-zh.md)。只有较小的行数至少为十时才使用 (4)。第 5 节列出具体的使用方式。

## 2. 固定参照列集

取列集 $L$ 以及非空的 $D\subseteq P_L$。对删列途中包含 $D$ 的每个子族 $H$，定义
$$
 Q(H)=2\sum_{R\in H}|R\cap L|+J(|H|)-2|H|\log |D|.
$$
因为每列的频率都小于一半，
$$
 Q(P)\le |L|m+J(m)-2m\log |D|. \tag{3}
$$
设一次删列从 $H$ 变为 $H'$，行数从 $s+t$ 降到 $s$。则
$$
 Q(H)-Q(H')\ge J(s+t)-J(s)-J(t). \tag{4}
$$
把删去的 $t$ 行按 $L$ 外面的部分分组。每组在 $L$ 上的迹都并封闭，与 $D$ 的行取并后仍在这一组。这是因为取并后仍在 $H$，仍含本次删除的列，且在 $L$ 外的部分不变。组内有 $e>0$ 行时，由[相对平均大小不等式](relative-zh.md)，组内迹的总大小至少为 $e(2\log|D|-\log e)/2$。用 $e\le t$ 后求和即得 (4)。$t=0$ 时也成立。

一次删列后，设剩余列集的幂集大小为 $M$。当 $s+t>0$ 时记 $v=M/(s+t)$。倒过来把删去的行加回，下面两列分别给出 $E$ 和 $E+Q/5$ 的增量除以 $t$ 的下界。正式使用时把两边乘以 $t$，对 $v$ 的要求也都写成乘以 $s+t$ 后的不等式。

| $v$ 至少为 | $E$ 的系数 $h_0$ | $E+Q/5$ 的系数 $r$ |
|---:|---:|---:|
| 7 | 3.9416 | 4.68 |
| 8 | 4 | 4.72 |
| 10 | 4 | 4.77 |
| 12 | 4 | 4.81 |

第一列系数取自[上篇的表](adjacent.md#3-bounds-at-a-deletion)，对应倒密度 13.5 和 16。第二列见第 3、4 节。

若表中某行门槛 $v_0$ 满足 $v_0m\le4N$，则从原族删到 $C$ 的每一步都适用该行，原因是这段路上 $M\ge4N$ 且 $s+t\le m$。逐步相加得
$$
 g\le c+(4-h_0)(m-Z),\qquad
 g\le c+(4-r)(m-Z)-\tfrac15(Q(C)-Q(P)). \tag{5}
$$
即使 $C$ 为空族，第一式仍成立。每步选择删除哪一列只用到原族与当前列集，所以同一路径对所有适用的系数和非空的 $D\subseteq C$ 都有效。见 [TracePotential](../formal/Frankl/TracePotential.lean) 与 [TraceSteps](../formal/Frankl/TraceSteps.lean)。

对 $u>0$ 记
$$
 R(u)=2Z\log(Z/u)+2m\log(u/m)-m\log(N/m).
$$
当参照族非空时，分别取 $(D,L)=(A,V)$ 和 $(B,W)$，得到
$$
 \begin{aligned}
 Q(C)-Q(P)&\ge4Z-c+R(X)-2((Z-Y)+(Z-X)),\\
 Q(C)-Q(P)&\ge4Z-c+R(Y)-2(Z-Y)-m.
 \end{aligned}\tag{6}
$$
这里两行各用自己的 $Q$。在 $C$ 中，至多 $Z-X$ 行含 $i$，恰有 $Z-Y$ 行含 $j$。第一式从 $w(C)$ 中减去这两项上界。第二式只减去 $Z-Y$，但在 (3) 中要用 $|W|=k+1$，因而多减了 $m$。代入即得 (6)。见 [DoubleTrace](../formal/Frankl/DoubleTrace.lean)。


## 3. 有限表之外的带权增量

在一次删列中，避开该列的下半面记为 $D_0$，含该列的行去掉该列后形成的上半面记为 $D_1$，两者行数分别为 $s,t$。令 $n=\log M$，$T=2w(D_1)-nt$，$h=|\uparrow D_1|/M$。最小影子规则给出 $h\le1/3$、$sh\le t$，并满足[稀疏估计](signed.md#4-uniform-estimates-for-sparse-faces)中控制遗漏事件的条件。由 (4)，只需证
$$
 L(s,t)+rt\le2(w(D_1)+t),\qquad
 L(s,t)=\tfrac45(J(s+t)-J(s))+\tfrac15J(t). \tag{7}
$$
$t=0$ 时显然，以下设 $t>0$。

**保留行数较多时。** 若 $s\ge6t$，由 $J$ 的凸性，
$$
 J(s+t)-J(s)-J(t)\ge(7\log7-6\log6)t>4.1t.
$$
因为每一行都有 $r\le h_0+.82$，把 (4) 的五分之一加到无权估计上即可。

**当 $v\ge64$ 时。** 三个影子大小范围都能取 $r=4.81$。下列三个 $T$ 的下界来自[此前的证明](signed.md#4-uniform-estimates-for-sparse-faces)。

* $h\le1/11$ 时取 $q=\max(s,6t)$，有 $T\ge(15/4)t-t(n-\log q)$。
* $1/11\le h\le1/6$ 时，任意满足 $32q\le M$ 且 $qh\le t$ 的 $q>0$ 都给出 $T\ge(18/5)t-t(n-\log q)$。当 $s\ge2t$ 取 $q=\max(s,6t)$，否则取 $q=2(s+t)$。两项要求都可用 $M\ge64(s+t)$、$sh\le t$ 和 $h\le1/6$ 验证。
* $1/6\le h\le1/3$ 时取 $q=\max(s,3t)$，有 $T\ge-(2/5)t(n-\log q)$。

在前两个范围只需证 $L(s,t)\le t(\log q+.79)$。若 $q\ge\max(s,6t)$，用 $J(s+t)-J(s)\le t(\log q+8/5)$，额外的常数至多为 $32/25-\log(6)/5<.79$。若 $s\le2t$ 且 $q=2(s+t)$，用 $s\log(1+t/s)\le(25/19)t$ 与 $\log t\le\log(s+t)$。$s=0$ 时取连续极限。

在第三个范围证
$$
 L(s,t)\le t\left(\tfrac25\log q+\tfrac35\log(s+t)+.79\right). \tag{8}
$$
取 $(x,y)=(3,3.2),(3.2,3.6)$。当 $xt\le q$ 且 $s\le yt$ 时，(8) 左边除以 $t$ 后减去右边括号中的两项对数，至多为
$$
 \tfrac15\log(1+y)+\tfrac45y\log(1+1/y)-\tfrac25\log x<.79.
$$
这覆盖了 $s\le3.6t$。当 $s\ge3.6t$ 时用[已有的对数估计](../formal/Frankl/LevelIncrement.lean)
$$
 J(s+t)-J(s)\le t\left(\tfrac25\log q+\tfrac35\log(s+t)+\tfrac32\right).
$$
同一个差至多为 $6/5-(2\log3.6+3\log4.6)/25<.79$。最后用 $n-\log(s+t)\ge6$ 及 $2+(3/5)6-.79=4.81$ 即得 (7)。见 [EntropyFifth](../formal/Frankl/EntropyFifth.lean) 和 [RemoteBoost](../formal/Frankl/RemoteBoost.lean)。

## 4. 有限区间的检查

余下 $s/t\le6$ 且 $7\le v\le64$。若 $xt\le s\le yt$，展开 $J$，利用 $u\log(1+1/u)$ 的单调性得
$$
 L(s,t)\le t(\log(s+t)+p),\qquad
 p=\tfrac45y\log(1+1/y)-\tfrac15\log(1+x).
$$
根据 $h\le1/3$ 和 $xh\le1$，从[已有局部估计](signed.md#5-the-remaining-local-estimates)选取 $ut-T\le D_u M$ 的系数。

| $x$ | $y$ | $D_{3/2}$ | $D_1$ | $D_0$ |
|---:|---:|---:|---:|---:|
| 0 | 2 | .03 | .018 | .0068 |
| 2 | 3.25 | .03 | .018 | .0068 |
| 3.25 | 3.8 | .03 | .018 | .0068 |
| 3.8 | 4 | .0296 | .018 | .0068 |
| 4 | 4.1 | .0294 | .018 | .0068 |
| 4.1 | 4.25 | .0283 | .018 | .0068 |
| 4.25 | 4.4 | .02685 | .018 | .0068 |
| 4.4 | 4.5 | .02685 | .018 | .0068 |
| 4.5 | 5 | .02436 | .0163 | .0068 |
| 5 | 6 | .02065 | .01209 | .0058 |


由于 $M\le v(1+y)t$，只需验证
$$
 2+\log v+u-p-D_u(1+y)v\ge r .
$$
对上表每一行，逐一检查下表五个区间的两个端点。左侧关于 $v$ 是凹函数，所以整个区间成立。在两个区间的交点，需要较高系数时用右边的区间。

| $v$ | $u$ | $r$ |
|---:|---:|---:|
| $[7,8]$ | 1.5 | 4.68 |
| $[8,10]$ | 1.5 | 4.72 |
| $[10,12]$ | 1 | 4.77 |
| $[12,18]$ | 1 | 4.81 |
| $[18,64]$ | 0 | 4.81 |

[有理数复算](check_weighted.py)通过整数幂比较给所有对数作界。Lean 分别验证了[区间判据](../formal/Frankl/FifthBands.lean)和[全部十种情形](../formal/Frankl/FifthGrid.lean)，并合并了第 3 节的估计。

## 5. 最后的线性计算

为便于不用数值优化器复核，下面给出完整计算规则。按 $7/4,2,5/2,3,7/2$ 将 $N/m$ 划为四个区间，分别用 (5) 的四组系数。每个区间再分成 $X\ge10$、$X\le9<Y$ 和 $Y\le9$ 三种情形，无须另设 $Z$ 的下界。余下每次切分考察的量依次编号为 0 至 4，即
$$
 N/m,\qquad X/m,\qquad Y/m,\qquad 2N/Y,\qquad 4N/Z .
$$
切分统一写成两边交叉相乘后的非严格不等式。分母为零时归入没有有限上端点的分支。

对于相邻的两对，分别用 $(u,v,D,e,f)=(X,Y,N,a,b)$ 和 $(Y,Z,2N,b,c)$。

* [上篇 (4)](adjacent.md#eight-affine-consequences) 给出 $u+\lambda(v-u)\le A m+B D$，系数由 $D/m$ 所在区间查表。
* 已知 $Lv\le2D$ 时，取[增量表](adjacent.md#3-bounds-at-a-deletion)中门槛不超过 $L$ 的系数，得 $f-e\le(4-r_0)(v-u)$。若 $L\ge8$，还可用 $f-e\le.13(v-u)+.074u$。
* 已知 $Lv\le2D\le Uv$ 时，可用
$$
 f-e\le p u+q v+sD .
$$
给定 $i>0$ 和 $T_-=1.44269<1/\ln2<T_+=1.4427$，只需检查
$$
 p\ge\log i-1/2-T_-,\qquad
 \tfrac2j(1/2-q-\log(j/2))\le s-.03-T_+/i
 \quad(j=L,U).
$$
这正是相邻亏损的[弦线与切线估计](../formal/Frankl/SliceChords.lean)。

对于 (6)，若 $Lm\le u\le Um$ 且 $0<L<U$，取任意 $i,d>0$。当下列条件满足时，
$$
 \begin{aligned}
 q&\le2(\log i+T_-),& s&\le-T_+/d,\\
 (p+2T_+i)j+s_0&\le2\log j\quad(j=L,U),&
 s_0&=t+\log d-T_- ,
 \end{aligned}
$$
就有 $R(u)\ge p u+q Z+sN+t m$。事实上，在比值 $i$ 和 $d$ 处的切线分别给出 $Z\log(Z/u)\ge(\log i+T_-)Z-T_+i u$ 和 $m\log(N/m)\le(\log d-T_-)m+(T_+/d)N$。其余项用 $\log(u/m)$ 的弦线，故检查两个端点即可。见 [TraceLines](../formal/Frankl/TraceLines.lean)。

[切分树](weighted.json)记载每一次切分和叶节点使用的不等式。内部节点依次记录轴编号、有理数切点、小的一侧和大的一侧。叶节点用[核验程序](check_weighted.py)中的键名指明不等式。小写 a 和 b 分别选取第一对和第二对相邻子族。大写 A 和 B 对应 (6) 的两行。平面和迹估计中的数字后缀指定 $i$。迹估计的 $d$ 取当前 $N/m$ 区间的中点。

所有不等式统一写成变量 $(N,X,Y,Z,a,b,c,g,m)$ 的线性式不大于零。求正乘子，使相加后的前八项系数恰好是 $g$ 的系数向量，于是有 $g\le\gamma m$。带感叹号的叶节点改为让九项系数拼成 $m$，与 $m>0$ 矛盾。每一个乘积与加和都以有理数等式核验。5 个叶节点不可行，余下 83 个叶节点中最大的系数为
$$
 \frac{672581590766478031}{2696638270559026250}<\frac14.
$$
[TraceCover](../formal/Frankl/TraceCover.lean) 用逐次切分证明所有情形都已覆盖。[WeightedRoot](../formal/Frankl/WeightedRoot.lean) 合并各分支给出 $g<m/4$。取逆否命题即得 (1)。补入空集保持并封闭性、所有列频率严格小于一半以及总大小不变。[最后一个 Lean 文件](../formal/Frankl/FifteenEighths.lean)验证了两种计数方式及 731 行时的两个整数下界。
