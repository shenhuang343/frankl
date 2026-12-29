# Ellis 子立方体稳定性问题中的二进距离

[英文预印本 · Hexagon 2612.10844v1](https://hexagonmath.org/2612.10844v1)

**AI 研究稿，未经独立人工同行评审。** [English](README.md) · [Lean 定理](../formal/Frankl/DyadicWitness.lean) · [原文与形式化的对应、复验命令](verification.md)

本文证明 [David Ellis《Almost isoperimetric subsets of the discrete cube》猜想 11](https://arxiv.org/pdf/1310.8179#page=17) 中的公式。问题来自研究 [Frankl 猜想的低平均大小情形](../average/gap-zh.md)时用到的下集稳定性估计。以下论证适用于立方体中任意顶点集。一般的 Frankl 猜想仍未解决。

## 1. 问题与结论

设 $A\subseteq\{0,1\}^n$ 非空，$m=|A|$。两个顶点恰有一位不同时连一条边。记 $e(A)$ 为 $A$ 内部的无向边数，$\partial A$ 为恰有一个端点属于 $A$ 的边集。以下对数均以二为底。设
$$
 E(A)=|\partial A|-m\log(2^n/m)=m\log m-2e(A).
$$
子立方体 $C$ 可将任意一些坐标固定为指定的 0 或 1，其余坐标自由取值。记 $D(A,C)=|A\triangle C|$。在以下定义中，维数 $n$ 可变，$m$ 限于二的幂。
$$
 f(\delta)=\inf\left\{\frac{E(A)}m:
   D(A,C)\ge\delta m\ \text{对所有子立方体 }C\text{ 成立}\right\}.
$$

**定理 1。** 对每个正整数 $j$，
$$
 f(2^{-j})=j\,2^{-j}.
$$
下确界可在 $j+2$ 维达到。这里取 $j>0$ 是因为 $\delta=1$ 时，取 $A$ 内任一点作单点子立方体，距离即为 $m-1$，没有符合条件的族。

Ellis 证明了公式对一切充分大的 $j$ 成立，在注 4 给出了取等构造。本稿的下界用到两条估计。

* **定理 2。** 对任意非空 $A$，不限制 $m$ 是二的幂，存在子立方体 $C$ 满足
  $$
  (3\log 3-4) D(A,C)\le E(A). \tag{1}
  $$
  系数最优。删去一个顶点的正方形有三个顶点、两条内部边，到最近子立方体的距离为一。
* **定理 3。** 若 $m=2^d$ 且 $E(A)<m/2$，则存在 $d$ 维子立方体 $C$ 满足 $3D(A,C)<2m$。第 5 节还给出 $D(A,C)\le E(A)$。

定理 2 给出不限制超额的线性估计，允许逼近的子立方体有任意大小。可与 Ellis 关于小超额的定理 7 至 9 以及 [Ellis、Keller 与 Lifshitz 关于给定大小的字典序初始段的定理 1.5](https://arxiv.org/abs/1612.06680) 对照。本题需要具体的常数，还要处理逼近者的大小。

## 2. 分层后的距离

令 $D_*(A)=\min_C D(A,C)$，$\gamma=3\log 3-4$。由 $3^{12}>2^{19}$、$3^3<2^5$ 得 $3/4\le\gamma\le1$。

沿任一坐标分层，删去该位，得到 $P,Q$。记 $a=|P|\ge b=|Q|$，$k=|P\cap Q|$。空层可以直接删去，以下设 $b>0$。把第一层的最优子立方体留在第一层，代价为 $D_*(P)+b$。同理有第二层的代价 $D_*(Q)+a$。也可将其中一个最优子立方体复制到两层。由三角不等式，代价分别至多为
$$
 2D_*(P)+D(P,Q),\qquad 2D_*(Q)+D(P,Q).
$$
取后两项的平均，与前两项比较，得
$$
 D_*(A)\le D_*(P)+D_*(Q)+\min\{a,b,a+b-2k\}. \tag{2}
$$
另一方面，
$$
 E(A)-E(P)-E(Q)=m h_2(b/m)-2k ,
$$
其中 $h_2$ 是二元熵。在 $0,1/3,1/2$ 分出的两个区间内用凹性，得到
$$
 h_2(p)-2p\ge\gamma\min(p,1-2p)\qquad(0\le p\le1/2).
$$
三个端点都取等。故超额的增量至少为
$$
 \gamma\min(b,a-b)+2(b-k)\ge\gamma\min(a,b,a+b-2k).
$$
结合 (2)，从零维情形归纳即得定理 2。这里两层无需相互包含。参见 [StabilityRate](../formal/Frankl/StabilityRate.lean) 和 [CubeStability](../formal/Frankl/CubeStability.lean)。

## 3. 二进制边数函数

记 $F(k)$ 为 $0,\ldots,k-1$ 二进制表示中数字一的总数。任意 $k$ 个顶点诱导的内部边数至多为 $F(k)$。这是因为有[两层不等式](../formal/Frankl/Profile.lean)
$$
 F(a)+F(b)+\min(a,b)\le F(a+b),
$$
且两层间至多有 $\min(a,b)$ 条边。两层不等式可按初始段的奇偶部分归纳，见[前期核验](../audit/density-zh.md)。二进制初始段本身达到这个上界。

令 $N=2^r$，定义 $\Phi_N(k)=rk-2F(k)$，允许 $k>N$。由初始段的反向取补与最高位递推得到
$$
 \Phi_N(N-k)=\Phi_N(k),\qquad
 \Phi_N(N+k)=\Phi_N(k)-2k\qquad (0\le k\le N).
$$
当 $r\ge1$ 时还有 $\Phi_N(k)=k+\Phi_{N/2}(k)$。以下各行是各自区间内均成立的下界。
$$
 \Phi_N(k)\ge
 \begin{cases}
  k & 3k\le2N,\\
  2k & 3k\le N,\\
  3k & 6k\le N .
 \end{cases} \tag{3}
$$
前两行同时归纳。首先，由立方体边数界知 $k\le N$ 时 $\Phi_N(k)\ge0$。当 $k\le N/2$ 时，递推式给出第一行。用 $N/2$ 时的第一行得第二行。若 $N/2<k\le2N/3$，令 $t=k-N/2\le N/6$。由 $N/2$ 时的第二行，$\Phi_N(k)=k+\Phi_{N/2}(t)-2t\ge k$。归纳起点为 $N=1$。再递推一次得到第三行。

两个推论是
$$
 \begin{aligned}
 \Phi_N(k)&\ge N/2&&(N/6\le k\le2N/3),\\
 \Phi_N(k)&\ge\min(4k,N/4+k)&&(0\le k\le N/4).
 \end{aligned}\tag{4}
$$
第一式按 $N/4,N/3,N/2$ 切成四段。依次用 $k+\Phi_{N/2}(N/2-k)\ge N/2$，以及下界 $2k$、$N-k$、$k$。第二式用 $2k+\Phi_{N/4}(k)$。若 $k\le N/12$ 就对 $k$ 用 (3)，否则反射后对 $N/4-k$ 用 (3)。较小立方体不存在时直接检验 $N=1,2$。参见 [StopProfile](../formal/Frankl/StopProfile.lean) 与 [HalfProfile](../formal/Frankl/HalfProfile.lean)。

## 4. 逼近子立方体只有目标的一半大时

现在设 $m=2^d$ 且 $E(A)<m/2$。由 (1) 得到一个子立方体 $C$，满足 $3D(A,C)<2m$。由于 $\big||C|-m\big|\le D(A,C)$ 且两个基数都是二的幂，故 $|C|=m$ 或 $m/2$。只需处理后者。

设 $N=|C|=m/2=2^r$，故 $r=d-1$。令 $t=|C\setminus A|$。于是 $|A\setminus C|=N+t$，且 $D(A,C)=N+2t$，从而 $6t<N$。反设将 $C$ 的任意一个固定位放开后，所得子立方体都至多含 $3N/2$ 个 $A$ 中的点。

每个位于 $C$ 外的顶点在 $C$ 内至多有一个邻点。对于 $C$ 的一个固定位，若某点在该位的值与 $C$ 规定的值不同，称它在该位有偏离。

**情形一。** 每个固定位上有偏离的 $A$ 中顶点都至多有 $N/2$ 个。任意排列固定位，按首次偏离的位置将 $A\setminus C$ 分组。大小为 $b$ 的一组由 (3) 知至多有 $F(b)\le(r-1)b/2$ 条内部边。将跨组边归给首次偏离较早的端点，把 $C$ 排在所有组之后。该边必须把这个端点的首次偏离改正，所以每个外部顶点至多分得一条边。故
$$
 2e(A)\le 2F(N-t)+(r+1)(N+t).
$$
代入 $2F(N-t)=r(N-t)-\Phi_N(t)$ 得 $E(A)\ge N-t+\Phi_N(t)\ge N$，矛盾。

**情形二。** 某个固定位有 $u>N/2$ 个偏离。沿这个位分成两层。其余外部顶点数为 $v=N+t-u$。若两层之间有 $k$ 条边，则
$$
 k\le u,\qquad k\le v+N/2+t. \tag{5}
$$
在与规定位相同的那一层，至多有 $v$ 条连边的端点在 $C$ 外。其余连边的另一端都落在放开该位的扩大子立方体内。由于 $A\cap C$ 已占 $N-t$ 个位置，扩大后能用的偏离顶点至多还有 $3N/2-(N-t)$ 个。对两层分别计边，得
$$
 2e(A)\le2F(N-t)+2F(v)+2v+2F(u)+2k.
$$
因此只要证明
$$
 2v+2k\le N+\Phi_N(t)+\Phi_N(u)+\Phi_N(v) \tag{6}
$$
就能得到 $E(A)\ge N$。

细看 (6)。现有 $v\le2N/3$，$u\le7N/6$，$\Phi_N(t)\ge3t$。若 $N/2\le u\le N$，反射后用 (4) 得
$$
 \Phi_N(u)\ge\min\{4(v-t),\,N/4+v-t,\,N/2\}.
$$
若 $u>N$，则由 (3) 得 $\Phi_N(u)=\Phi_N(u-N)-2(u-N)\ge0$。

* 若 $v\le N/6$，则 $\Phi_N(v)\ge3v$，$\Phi_N(u)\ge v-t$，用 (5) 第二式。
* 若 $N/6\le v\le N/4$，则 $\Phi_N(v)\ge N/2$，$\Phi_N(u)\ge4v-N/2-t$。这是因为 $6t\le N$ 和 $4v\le N$ 保证上述最小值的三项都不小于这个下界。用 (5) 第二式。
* 若 $N/4\le v\le2N/3$，则 $\Phi_N(v)\ge N/2$，$\Phi_N(u)\ge N/2-t$，用 $k\le u=N+t-v$。

至此 (6) 得证。于是必有一次放开固定位后得到的子立方体含超过 $3N/2$ 个 $A$ 中的点。它的大小为 $m$，与 $A$ 的距离小于 $N=m/2$。定理 3 得证。参见 [CubeOutside](../formal/Frankl/CubeOutside.lean)、[HalfCube](../formal/Frankl/HalfCube.lean) 和 [DyadicCube](../formal/Frankl/DyadicCube.lean)。

## 5. 大小相同时

下界论证只需对大小同为 $m$ 的子立方体施加距离条件。由 $j/2^j\le1/2$，只需考虑 $E(A)<m/2$。由定理 3 取大小为 $m$ 的 $C$ 满足 $3D(A,C)<2m$。令 $q=|C\setminus A|=|A\setminus C|$。则 $3q<m$，$2q\ge m/2^j$。每个外部顶点在 $C$ 内至多有一个邻点，所以
$$
 e(A)\le F(m-q)+F(q)+q,\qquad
 E(A)\ge 2\Phi_m(q)-2q\ge 2q. \tag{7}
$$
最后一步用 (3)，也证明了定理 3 的距离推论。

令 $x=2q/m$。由 $2F(q)\le q\log q$ 和 (7)，得到 $E(A)/m\ge x\log(1/x)$。这也是 [Ellis 定理 9](https://arxiv.org/pdf/1310.8179#page=16) 中同尺寸情形的估计。此时 $2^{-j}\le x<1/2$，而 $x\log(1/x)$ 为凹函数，端点值为 $j/2^j$ 和 $1/2$，所以下界成立。

[Lean 证明](../formal/Frankl/HalfCube.lean)在最后一步只用整数。对 $3q\le m$、$2^{j+1}q\ge m$，按 $d$ 归纳证明 $2\Phi_m(q)-2q\ge jm/2^j$。若 $6q\ge m$，合并 $\Phi_m(q)\ge2q$ 与 $\Phi_m(q)\ge m/2$ 得到更强的下界 $m/2$。否则有 $j\ge2$，可对 $m/2,j-1$ 和同一个 $q$ 用归纳假设。立方体大小翻倍时左边增加 $2q\ge m/2^j$。在 $m=1$ 处假设本身不相容。

## 6. 取等例子

取 $d=j+1$，$n=d+1$，用子集代表顶点。从 $[d]$ 的幂集中删去一个顶点 $[d]$，加入 $\{d+1\}$。这是 [Ellis 注 4](https://arxiv.org/pdf/1310.8179#page=16) 中置换构造的单点情形。损失 $d$ 条内部边，增加一条，所以当 $m=2^{j+1}$ 时，$E(A)=2j$。与原立方体的距离为二。另一个同样大小的子立方体与原立方体的交至多有 $m/2$ 个顶点，所以与 $A$ 的距离至少为 $m-2\ge2$。不同大小本身就使距离至少为 $m/2\ge2$。定理 1 得证。

特别地，由单调性知 $f(\delta)=1/2$ 在整个 $[1/4,1/2]$ 上成立。本文的公式未确定 $1/2$ 以上的函数值。

## 文献与核验

* D. Ellis，[《Almost Isoperimetric Subsets of the Discrete Cube》](https://doi.org/10.1017/S0963548311000083)，Combinatorics, Probability and Computing **20** (2011)，363–380。编号按 [arXiv:1310.8179](https://arxiv.org/abs/1310.8179)。
* D. Ellis、N. Keller 与 N. Lifshitz，[《On the Structure of Subsets of the Discrete Cube with Small Edge Boundary》](https://arxiv.org/abs/1612.06680)，Discrete Analysis，2018 年第 9 篇，29 页。

下界证明和取等构造已经在 Lean 中形式化，包括从内部边数到边界的换算，以及在所有有限维数上取下确界。[核验说明](verification.md)列明子立方体的表示方式和独立的小规模复算。
