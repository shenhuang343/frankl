# 逐列指定相对于一半的差值

**未经独立人工同行评审的 AI 研究稿。** [English](bias.md) · [普通完备性](proof-zh.md) · [严格多数](atoms-zh.md) · [Lean 等价定理](../formal/Frankl/ExactBias.lean) · [有限上界](../formal/Frankl/NearColumns.lean) · [核验范围](verification.md#exact-marked-biases)

[英文预印本与引用](https://shenhuang343.github.io/frankl/fc-frequencies.html) · [Hexagon 2612.12138v1](https://hexagonmath.org/2612.12138v1) · [PDF](../docs/fc-frequencies-v1.pdf)

固定并封闭族 $P\subseteq2^V$，其中 $n=|V|\ge1$。考虑由有限集组成的有限并封闭族 $H$，允许使用新列。其**内部行**组成 $H\cap2^V$，这里要求它恰好等于 $P$。记
$$
 r_i(H)=|\{X\in H:i\in X\}|,\qquad b_i(H)=2r_i(H)-|H|\quad(i\in V).
$$
整数 $b_i$ 是包含该列的行数减去缺少该列的行数。它们模二都等于 $|H|$，所以必须具有相同的奇偶性。

**定理 1。** 以下三个条件等价。

1. $P$ 在 $V$ 上不具备 Frankl 完备性，即存在一个包含 $P$ 的有限并封闭族，其中每个标记列出现次数都严格低于一半。
2. 对**任意**坐标奇偶性相同的整数向量 $z$，都存在 $H$ 使 $H\cap2^V=P$ 且 $b(H)=z$。
3. 存在 $H$ 使 $H\cap2^V=P$，且**每个**标记列都恰好出现 $(|H|-1)/2$ 次。

$H$ 的大小可以随 $z$ 变化。定理指定每列的两种行数之差，总行数不作预设。构造出的扩张可以有许多新列严格过半。结论只控制 $V$ 中的列。

**定理 2。** 在条件 3 中，**连同原来的 $n$ 列一起计算**，总列数可以控制在
$$
 \boxed{\quad n^2+1\quad(n\ge13),\qquad n^2+6\quad(1\le n\le12).\quad}
$$
条件 2 也有一个更细的界。置 $K=2^{n-1}$，取整数 $m,a,\ell,s,u$ 满足
$$
 m\ge1,\quad m^2\ge n,\quad a\ge0,\quad \ell\ge0,\quad
 2^\ell\ge n(a+1)m,\quad 1\le u\le s,\quad \binom{s}{u}\ge 2n+1 .
$$
若条件 2 的目标向量满足 $|z_i|\le aK$，则至多需要
$$
 (n-1)^2+\ell+s \tag{1}
$$
个新列。条件 3 可直接使用 $a=0$ 的同一上界。可用的新列也能预先指定。以下给出两种证明，第二种同时控制规模。

## 1. 构造任意同奇偶性的增量

若 $B\subseteq2^V$ 并封闭，且每个 $X\in B,Y\in P$ 都满足 $X\cup Y\in B$，称之为**稳定测试族**。令 $M$ 为所有这类 $b(B)$ 的有限和组成的集合，允许空和，也允许重复使用同一测试族。

内部族恰为 $P$ 时，可实现的向量全体等于
$$
 b(P)+M.\tag{2}
$$
事实上，按每行在 $V$ 外的部分分组后，各组在 $V$ 内的投影都是稳定测试族。外部为空的一组贡献 $b(P)$。反过来，保留 $P$，给每个加项一个专用的新列，把该列添到相应测试族的每条行上。对每种至少选中两个新列的情形，标记列允许任意取值。所得族并封闭，因为各测试族都对添加基础族中的行稳定。所有完整立方体的差值贡献均为零。构造中的各行互不重复。[Lean 加法与分解](../formal/Frankl/BiasAddition.lean)

设 $P$ 不完备。取任意见证不完备的扩张并按上段分组，将其全部内部行也看作一个测试族，得 $M$ 中有一个各坐标全为负的向量 $y$。对任意 $i$，所有含 $i$ 的子集组成稳定测试族，差值向量为 $K e_i$。因此
$$
 2^n z\in M\qquad(z\in\mathbb Z^V).
$$
具体地，选整数 $t\ge0$ 使每个 $ty_i\le z_i$。从 $2^n t y$ 开始，各坐标余下的差额都是 $2^n$ 的非负整数倍，可用刚才的测试族分别补齐。于是对 $x\in M$ 有
$$
 -x=(2^n-1)x+2^n(-x)\in M .
$$
所以 $M$ 是群。[Lean](../formal/Frankl/BiasDirections.lean)

$P$ 中没有单点行，否则添加该行就能证明完备性。因此可以使用下列稳定测试族。
$$
\begin{array}{c|c}
 \text{测试族}&\text{差值向量}\\ \hline
 2^V\setminus\{\varnothing\}&\mathbf1\\
 2^V\setminus\{\{i\}\}&\mathbf1-2e_i
\end{array}
$$
对于第二行，若两个集合的并为 $\{i\}$，至少有一个集合本身是 $\{i\}$，而取并的两个输入都不可能是它。用减法可得 $M$ 含所有 $2e_i$，又含 $\mathbf1$，故包含所有坐标奇偶性相同的整数向量。$b(P)$ 也满足奇偶性要求，所以 (2) 实现了全部这样的向量。取 $z=-\mathbf1$ 就是条件 3，条件 3 又直接见证了不完备性。[奇偶性](../formal/Frankl/ParitySteps.lean) · [等价定理](../formal/Frankl/ExactBias.lean)

## 2. 所有列同时减少相同的整数

以下控制测试族的份数。对不完备的 $P$ 使用[单面反向证书](proof-zh.md#4-共同权重与每点一个反向证书)，为每个 $i$ 选一个包含 $P$ 和整个缺 $i$ 下半面的测试族 $T_i$。矩阵
$$
 B_{ij}=-b_j(T_i)
$$
的非对角元非正，并且有 $q>0$ 使 $Bq>0$。由[最小比值论证](witness-zh.md)，$B^{-1}$ 存在且逐项非负。

记 $R=2^{(n-1)^2}=K^{n-1}$。存在整数 $D,c_i$ 使
$$
 \boxed{\quad 1\le D\le R,\qquad 0\le Kc_i\le mR,\qquad
             \sum_i c_i b(T_i)=-D\mathbf1 .\quad}\tag{3}
$$
把 $B$ 的第 $i$ 行换成 $\mathbf1^\top$ 得 $B_i$。令 $D=|\det B|/K$，$c_i=|\det B_i|/K$。每行的各项同奇偶，在其余各列上减去第一列即可看出这些数都是整数。方程 $B^\top x=\mathbf1$ 有非负解，由克拉默法则得 $x_i=c_i/D$。

根据[立方体上的贝塞尔不等式](witness-zh.md)，原矩阵每一行的欧氏范数都至多为 $K$，故由阿达马不等式得 $D\le R$。把替换行乘以 $K/m$，由 $m^2\ge n$ 知该行范数也至多为 $K$。于是 $(K/m)|\det B_i|\le K^n$，得到 (3)。[Lean 证明](../formal/Frankl/CommonDrop.lean)

## 3. 匹配目标差值

将目标写成
$$
 z_i=w-2u_i,\quad -1\le w\le aK,\quad 0\le u_i\le aK,\quad w,u_i\in\mathbb Z .
$$
若 $|z_i|\le aK$，按奇偶性选择 $w=aK$ 或 $aK-1$ 即可。若目标为 $-\mathbf1$，取 $a=0,w=-1,u_i=0$。

有 $|P|\le K$，因为 $n\ge2$ 时可用[密度界](density-zh.md)，$n=1$ 时没有单点行。令 $p_i=r_i(P)+u_i$。从基础族 $P$ 出发，对每个 $i$ 取 $p_i$ 份删去 $\{i\}$ 行的立方体。在第 $j$ 列差值合计为
$$
 2r_j(P)-|P|+\sum_i p_i-2p_j=\sum_i p_i-|P|-2u_j.
$$
与目标相比，各列还需要增加**同一个整数** $U=w+|P|-\sum_i p_i$。它的绝对值至多为 $E=n(a+1)K$。因为 $p_i\le(a+1)K$，$w+|P|\le(a+1)K$，而 $w+|P|\ge0$ 仅在 $P$ 为空族且 $w=-1$ 时例外。例外情形下 $\sum_i p_i\le naK$。

取最小的非负整数 $h$ 使 $v=U+hD\ge0$，则 $h\le E$ 且 $v\le\max(E,D)$。取每个 $T_i$ 各 $h c_i$ 份，再取 $v$ 份删去空行的立方体，就得到所需的 $U\mathbf1$。因为 $K\le R$，由 (3) 可得每个重数都至多为
$$
 n(a+1)mR .
$$
特别地，$h c_i\le E c_i\le n(a+1)mR$。[Lean 计数](../formal/Frankl/BiasBudget.lean)


## 4. 控制新列数

使用 $(n-1)^2+\ell$ 个复制位和 $s$ 个标签列。给 $2n+1$ 类测试族分配不同的 $u$ 元标签。若某类的重数为 $p$，按数值顺序取最后 $p$ 个二进制掩码，将该测试族的每个成员与每个选中的掩码和该类标签取并。保留不使用新列的 $P$。若标签大小超过 $u$，就允许其余各列任意取值。

这沿用了[有限见证构造](witness-zh.md)，其中只需要测试族 $T$ 对添加基础族 $P$ 中的行稳定，即对 $X\in T,Y\in P$ 有 $X\cup Y\in T$。即使测试族缺少某些指定行也可以。固定标签时，选中的掩码对取并封闭。两个不同的 $u$ 元标签取并后大小超过 $u$。完整立方体对标记列的差值贡献为零，且新增行都有非空标签。这就证明了 (1)。[稳定测试族的复制](../formal/Frankl/StableCopies.lean) · [两列清单](../formal/Frankl/TwoLists.lean) · [精确差值](../formal/Frankl/ExactCounts.lean)

当 $a=0$ 且 $n\ge13$ 时，令 $k=\lfloor(n-13)/2\rfloor$，取
$$
 m=4+k,\qquad \ell=6+k,\qquad s=7+k,\qquad u=3 .
$$
上端点 $14+2k$ 至多为 $(4+k)^2$，且满足
$$
 (14+2k)(4+k)\le2^{6+k},\qquad 2(14+2k)+1\le\binom{7+k}{3}.
$$
这两式在 $k=0$ 成立。每增加一步，左边的乘积至多翻倍，右边的二项式系数至少增加 21。因为 $\ell+s\le n$，故总列数至多为 $n^2+1$。对 $1\le n\le12$，取 $m=\lceil\sqrt n\rceil$、$\ell=\lceil\log_2(nm)\rceil$ 和满足 $\binom{s}{\lceil s/2\rceil}\ge2n+1$ 的最小 $s$。按 $n$ 从小到大的顺序，总列数上界依次为
$$
 4,\ 9,\ 15,\ 21,\ 31,\ 42,\ 54,\ 68,\ 84,\ 104,\ 124,\ 146 .
$$
都至多为 $n^2+6$。[Lean 算术及最终定理](../formal/Frankl/NearColumns.lean)

## 5. 仅用十个新列的两个例子

以下两个例子都在七个标记列上同时实现差值 $-1$。令 $P$ 为表中指定行的所有并，包括空并。用数字串表示集合。

| 生成行 | 内部行数 | 总行数 | 每个标记列的出现次数 |
|---|---:|---:|---:|
| [Pulaj](https://arxiv.org/pdf/1702.05947v2#page=19) · $23467,1234,1346,567,347$ | 14 | 44,403 | 22,201 |
| [六个四元集](uniform-zh.md) · $1245,1356,2356,3456,1237,1247$ | 16 | 43,371 | 21,685 |

对于六个四元集，[原先构造](seventeen.py)也使用 17 列，其中额外添加了内部行 $356$。这里两个例子都严格保持原来的全部内部行。各取五个标签列、$u=3$ 和五个复制位。为压缩一般上界，在每个方向使用一条按包含关系递增的测试族链。两例的各链长度分别为
$$
 (21,2,61,61,17,22,44),\qquad(31,31,47,17,47,36,15).
$$
把每条链顺次分成每段至多 32 项，需要时让首段较短。两组清单都恰好需要十段。每段使用一个不同的三元标签。在该段中，按数值由小到大的顺序，把链上测试族依次放在最后若干个掩码上。两个掩码取并后，数值至少与任一输入一样大，所以相应的测试族包含原来的两个测试族，因而包含两行的并。

[构造与核验程序](signed_seven.py)以[第一份](examples/pulaj.blocks.json)和[第二份](examples/six.blocks.json)证书中的测试族为基础，在各链末尾增添少量行。程序还原了所有测试族和两个扩张中的全部行，并核对了闭包。每个新列的出现次数都严格过半。[完整计数](signed_seven.txt)

## 6. 复现指定向量

[构造器](bias.py) · [独立计数检查](check_bias.py) · [小维数结果](bias_cases.txt) · [范围和命令](verification.md#exact-marked-biases)

在仓库根目录使用 Python 3.10 或以上版本，只需标准库即可生成另一组奇数目标。

```sh
set -e
f=fc/examples/pulaj
out=$(mktemp)
python3 -IBS fc/bias.py "$f.json" "$f.blocks.json" --target -3 1 5 -7 3 -5 7 > "$out"
python3 -IBS fc/check_bias.py "$f.json" "$f.blocks.json" "$out"
```

省略 `--target` 时默认所有坐标都是 $-1$。默认基础族为输入行的所有并，包括空并。若输入不含空行，可以使用 `--omit-empty` 只取非空子族的并。`--direct` 使用第 2、3 节的构造，并把 (3) 的整数解约去公因子。默认还会在统一调整前尝试对有理数解作取整。每次尝试都要通过精确整数核验。输出的份数依次对应 $n$ 个单面测试族、$n$ 个删去单点行的立方体，再到删去空行的立方体。较大方案按计数核验。仅在全部行能放入内存时使用检查程序的 `--expand` 选项。
