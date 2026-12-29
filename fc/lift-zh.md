# 在精确平均度上直接构造连通实例

**AI 研究稿，未经独立人工同行评审。** [English](lift.md) · [阈值公式](central-zh.md) · [Lean 定理](../formal/Frankl/ExactAverage.lean) · [核验范围](verification.md#sharpness-in-lean)

[阈值稿定理 1](central-zh.md) 给出了最小规模上的构造。为了确定上确界，只需任意大的例子。本文给出第二种构造，从整除条件到上确界的整个论证都已写入 Lean。

## 结论

取 $r=k-1\ge6$、$D=2^r-1$，要求 $k(k-1)\mid 2D$。记
$$
 \theta=\frac D{k-1}-\frac{k-1}{k+1}\frac{kD}{4D^2-k}.
$$
不完备线性 $k$ 元族的平均度集合以 **$\theta$ 为上确界**，其中每个平均度都严格小于 $\theta$。平均度的分母取原族所有边的并集大小。

更具体地，给定任意正整数 $m$，都有一个连通、线性的极小完备族，点数 $n\ge m$，平均度恰等于 $\theta$，度数只取 $\lfloor D/r\rfloor$ 和 $\lceil D/r\rceil$。删去任意一条边，剩下的族仍有 $n$ 个点，不完备，平均度为 $\theta-k/n$。线性及允许新点的 Frankl 完备性定义见[阈值稿第 1 节](central-zh.md)。

## 1. 先造关联表

写成 $k=2h+1$、$D=kh(2u+1)$，取[阈值稿第 5 节的正整数](central-zh.md)。类型 $i$ 的点取 $N_i$ 个，类型 $c$ 的边标签取 $M_c$ 个。每对类型取 $C_{ic}$ 个互异位置。[矩形表分配引理](../formal/Frankl/QuotaSplit.lean) 将点侧次数分给各个点，再独立地将边侧次数分给各条边。每格两侧的位置同样多，用一个双射把它们配起来。

由此得到三个非空有限集，分别为位置集 $I$、点集 $U$ 和边标签集 $L$，以及两个映射 $v:I\to U$、$e:I\to L$。此时允许 $(v(i),e(i))$ 重复。按重数计，第 4 节的局部计数表对每个点和每条边都成立。记点的两位标记为 $s(x),z(x)$，边的两位标记为 $j(y),o(y)$。[分配及求和](../formal/Frankl/CellMatching.lean) · [多重图](../formal/Frankl/CentralMatching.lean)

## 2. 使集合族线性

为每个点和每个边标签制作由下列有限群编号的副本。
$$
 G=(\mathbb Z/m\mathbb Z)\times(\mathbb Z/3\mathbb Z)^I.
$$
对于 $i\in I$，用 $\delta_i$ 表示对应的单位向量，取
$$
 d_i=\big(\mathbf1_{s(v(i))=j(e(i))},\delta_i\big).
$$
在标签 $(y,g)$ 上放置实际的边
$$
 E(y,g)=\{(v(i),g+d_i):e(i)=y\}.
$$
因为 $i\mapsto d_i$ 是单射，同一条边的各个位置给出不同的点。更强的是，当 $i\ne l$ 时，$\delta_i-\delta_l$ 中 $1$ 和 $-1$ 的位置唯一确定有序对 $(i,l)$。因此一条边上两个不同点的副本编号之差可以确定两个位置。任选一个位置就能读出 $y$，再由该点的编号求得 $g$。不同的边标签得到不同的集合，任意两条不同的边至多共用一个点。

旧点 $x$ 处的每个位置 $i$ 恰好给出一条过 $(x,g)$ 的边，即 $E(e(i),g-d_i)$。这些边的副本编号互异，反过来每条经过该点的边都来自这样的位置。所以继承原有类型后，局部计数表在两侧都完整保留。[编号差的唯一性](../formal/Frankl/LinkCode.lean) · [所有局部次数](../formal/Frankl/LiftProfile.lean)

## 3. 取足够大的连通分量

本节称一个点集为闭集，是指与它相交的每条边都包含在其中。在支撑集内取一个最小非空闭集，它诱导出一个连通分量。否则诱导系统中的非空真闭子集会违反最小性。这个分量保留其中每一点的所有关联边。

因为 $0<\ell+(u+1)s+z<a+s$，每个点都与两种第一位的边关联。从第一位为 $s$ 的点出发，选取第一位为 $1-s$ 的边，当前关联的第一坐标偏移量为零。在同一条边中选取第一位为 $1-s$ 的点，这由 $0<h+j<k$ 保证。新关联的第一坐标偏移量为一，所以循环编号加一。任何非空闭集都经过全部 $m$ 个循环编号，故至少有 $m$ 个点。[闭集](../formal/Frankl/LiftComponent.lean) · [循环步进](../formal/Frankl/CyclicComponent.lean) · [连通实现](../formal/Frankl/FourRealization.lean)

## 4. 在一个分量内计数

这里给出计算每个分量平均度的另一种方法。沿用 $A=h(2u+1)$、$F=(k+1)A$、$a=ku+h$、$\ell=(A-1)/2$、$J=4kA^2-1$。令
$$
 b=(F+1)(F+h-1),\qquad f=h[2(h+1)(2u+1)-1],\qquad c=-kf-2h(h+1).
$$
给类型为 $(s,z)$ 的点和类型为 $(j,o)$ 的边之间的每个关联赋值
$$
 b+cs-kz+(f+2hs)j+o .
$$
在这个点上求和得
$$
 (a+s)(b+cs-kz)+(f+2hs)[\ell+(u+1)s+z]+\ell+s+(u+s)z=ab+\ell(f+1).
$$
在这条边上求和得
$$
 k(b+fj+o)+(c+2hj)(h+j)-k(h+o)=(h+1)^2J .
$$
两个和都是常数，且
$$
 2[ab+\ell(f+1)]=(h+1)[(h+1)(2u+1)J-2hA].
$$
因此两者之比为 $\theta/k$。把一个分量内的全部关联按点和按边各算一次，就得到平均度 $\theta$。[赋值恒等式与求和](../formal/Frankl/EqualIncidence.lean)

## 5. 删边与上确界

由[阈值稿第 4 节的特征向量等式](central-zh.md) 和[极小性判据](critical-zh.md)，所得连通族极小完备。每点至少关联两条边，删去任意一边后支撑集不变，剩余族不完备。[删边论证](../formal/Frankl/RealizedCritical.lean)

给定任意 $t<\theta$，取 $m>k/(\theta-t)$，删边后的平均度为 $\theta-k/n>t$。另一方面，[充分界](../formal/Frankl/CentralArithmetic.lean) 保证不完备族的平均度都小于 $\theta$。这就证明了上确界结论，[七元和十九元情形的精确值](../formal/Frankl/ExactAverage.lean) 也已单独核验。构造允许使用很大的有限群，对起始配对没有连通性或扩张性的额外要求。
