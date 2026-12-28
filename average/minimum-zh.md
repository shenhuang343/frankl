# 非空成员的平均大小与 Frankl 猜想的 7/5 判据

**未经独立人工同行评审的 AI 研究稿。** [English](minimum.md) · [Lean 主定理](../formal/Frankl/ShadowCriterion.lean) · [核验范围](verification.md#minimum-shadow)

后续[截断证明](truncation-zh.md)把常数提高到 $71/47$，可按全体行计算，也可先补入空集。

设 $\mathcal F$ 是由有限集组成的有限并封闭族，成员互异，且至少有一个非空成员。记
$$
 m=|\mathcal F\setminus\{\varnothing\}|,\qquad
 w=\sum_{X\in\mathcal F}|X|.
$$
以下把成员称为行。除 $\ln$ 外，对数均以 2 为底。记 $J(x)=x\log x$，取 $J(0)=0$。

**定理。** 如果
$$
 \frac wm\le\frac12\log m+\frac75,
 \tag{1}
$$
就有元素至少出现在原族一半的成员中。等价的整数判据为 $2^{10w}\le m^{5m}2^{14m}$。假设中的平均值只算非空行，结论中的一半按原族总行数计算。

例如，若存在 731 行的严格反例，含空集时至少需要 $w=4494$，不含空集时至少需要 $w=4501$。[此前的递推](classes-zh.md)给出 4360。这些下界本身还不能排除 731 行。

## 1. 每个子底集上的条件

对非空有限集 $S$ 和 $i\in S$，定义
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}.
$$
若每个元素的出现频率都严格小于一半，则
$$
 \forall S\ne\varnothing,\qquad 6\min_{i\in S}|U_i(S)|<2^{|S|}.
 \tag{2}
$$
否则，在违反条件的 $S$ 上给内部族 $\mathcal F\cap 2^S$ 补入空集。把原族按行在 $S$ 外的部分分组。每组在 $S$ 上的迹并封闭，且与任一内部行取并后仍在该组。由[局部秩估计](../rows/boolean-zh.md)，每组迹的平均大小至少是 $|S|/2$。对所有组求和就与严格反例矛盾。见 [Lean 证明](../formal/Frankl/InsideDensity.lean)。

以下只假设并封闭和 (2)，证明 $2w\ge J(m)+14m/5$。先删去空集，这保留两个假设。每次限制到底集 $S$ 时，只考虑删去空集后包含于 $S$ 的行，允许一行也没有。

若 $S\ne\varnothing$，选使 $|U_i(S)|$ 最小的 $i$。令 $V=S\setminus\{i\}$、$n=|V|$、$N=2^n$。沿 $i$ 拆成
$$
 A=\mathcal F\cap 2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
记 $a=|A|$、$b=|B|$、$m=a+b$。令 $\uparrow B$ 为 $V$ 内包含某个 $B$ 中成员的全体集合，记 $h=|\uparrow B|=|U_i(S)|$。于是 $3h<N$。上面族 $B$ 并封闭，且与 $A$ 中的行取并仍落在 $B$ 中。由[并像大小不等式](relative-zh.md)得到 $ah\le bN$。总大小是 $w(A)+w(B)+b$。下面估计
$$
 T=2w(B)-nb.
$$
证明不要求 $B$ 本身满足 (2)。

## 2. 上面族的两组下界

**生成元类的大小。** 沿用[生成元类证明](classes-zh.md)的记号，在 $V$ 内取 $B$ 的逐行补集，再取下闭包 $K$，有 $|K|=h$。对 $y\in K$，记包含 $y$ 的补集行之交为 $x(y)$。按 $x(y)$ 分类，$b$ 个类的大小 $J_X$ 都为正，和是 $h$。记 $F(j)$ 为 $0,\ldots,j-1$ 的二进制展开中 1 的总数。设
$$
 O=\sum_X\frac{2F(J_X)}{J_X}.
$$
由生成元类证明及其中的整数界，
$$
 \begin{aligned}
 O&\le(d-1)b+h/2^d &&(d=0,1,\ldots),\\
 O&\le b(n-\log q) &&(q>0,\ qh\le bN),\\
 T&\ge\beta b-O &&(\beta=2).
 \end{aligned} \tag{3}
$$
第一式对每个类使用 $2F(j)/j\le d-1+j/2^d$，即在[二进制估计](classes.md#5-integer-increments)中取维数 $n+d$、指标 $n$。第二式在 $b>0$ 时用对数的凹性，$b=0$ 时各和均为零。

当 $6h\le N$ 时可取 $\beta=3$，当 $5h\le N$ 时可取 $\beta=5/2$。事实上只需立方体最小归一化边界 $\phi(j/2^r)=(rj-2F(j))/2^r$ 在 $z\le h/N$ 上满足 $\phi(z)\ge\beta z$。有
$$
 \phi(z)\ge z \ (z\le2/3),\quad
 \phi(z)\ge2z\ (z\le1/3),\quad
 \phi(z)\ge3z\ (z\le1/6).
$$
前两式由[同步归纳](../formal/Frankl/StopProfile.lean)得到，第三式再用 $z\le1/2$ 时的 $\phi(z)=z+\phi(2z)/2$。此外 $1/6\le z\le1/3$ 时有 $\phi(z)\ge1/2$。在 $z\ge1/4$ 时用 $2z$，在 $z\le1/4$ 时用 $\phi(2z)=\phi(1-2z)\ge1-2z$。这就得到 $5h\le N$ 的情形。

**其余坐标。** 对 $j\in V$，在 $2^{V\setminus\{j\}}$ 上定义递增事件 $E_j$，即 $A\cup B$ 中没有含 $j$ 的行与 $y$ 不交。在这个面与 $K$ 的交上，它恰好表示 $j\in x(y)\setminus y$。因为一旦 $A$ 中有含 $j$ 的行与 $y$ 不交，把它与 $B$ 中任一和 $y$ 不交的行取并，就在 $B$ 中得到同样的见证。

从 $U_j(S)$ 中每个集合删去 $i$，所得集合都包含 $A\cup B$ 中某个含 $j$ 的行。投影的重数至多二，故由 $i$ 的最小性，像至少有 $h/2$ 个成员。在 $V$ 内取补集，含有上述行的集合恰好对应于 $E_j$ 在该面内的补集。故
$$
 2|E_j|+h\le N. \tag{4}
$$

下面用 [Long 第 2 版](https://hexagonmath.org/pdf/2612.08301v2)的进入和转移论证及 [Aguilera 第 7.3 节](https://hexagonmath.org/pdf/2612.08211v1)中的生成元权重。令 $v(y)=1/J_{x(y)}$，在 $K$ 外取零。它随包含关系递减。记 $M=\sum_{y\in K}v(y)|x(y)\setminus y|$。每个类的遗漏集构成下集，故 $2M\le O$。记 $D$ 为所有立方体边上 $v$ 的差的绝对值之和。按坐标求差，再把 $y$ 换成 $x(y)$，得到 $T=D-2M$。

设 $0\le\gamma\le1$ 且在 $z\le1-h/N$ 上有 $\phi(z)\ge\gamma z$。由 (4)，可在每个面上把[进入估计](../audit/density-zh.md#2-进入递增事件的代价引理-3)用于 $v\mathbf1_{E_j}$。进入 $E_j$ 的各条边的上端权重之和至少为 $\gamma\sum_{y\in E_j}v(y)$。对 $j$ 求和，再用截断参数为零时的[转移不等式](../audit/density-zh.md#3-从生成元到截断转移引理-4)得 $D\ge2\gamma M$。于是 $T\ge-(1-\gamma)O$。这些步骤已[在 Lean 中接通](../formal/Frankl/FractionalEntry.lean)。

当 $N\le6h$ 时，$\gamma=N/(2(N-h))$ 与 $\gamma=2h/(N-h)$ 都可取。在 $z\le2/3$ 时用 $\phi(z)\ge z$。否则 $1/6\le h/N\le1-z<1/3$，有 $\phi(z)=\phi(1-z)\ge\max(1/2,2h/N)$。代入得
$$
 (2h-N)O\le2(N-h)T,\qquad (3h-N)O\le(N-h)T. \tag{5}
$$

## 3. 五条线性估计

对 $\ell=-1,0,1,2,3$ 有
$$
 \ell b-T\le\psi_\ell N,\qquad
 (\psi_{-1},\psi_0,\psi_1,\psi_2,\psi_3)
 =\left(\frac1{156},\frac1{32},\frac1{12},\frac16,\frac13\right).
 \tag{6}
$$
在 $\ell=1,2,3$ 时，令 (3) 中的 $d=3-\ell$，再用 $3h\le N$。

在 $\ell=0$ 且 $4h\le N$ 时取 $d=3$。否则由 (3) 取 $d=2$ 得 $b\le T+h/4$ 和 $O\le b+h/4$。代入 (5) 第二式，得 $-(4N-8h)T\le h(N-3h)$。再用 $(4h-N)(6h-N)\ge0$。

对 $\ell=-1$ 分四段处理。

* $6h\le N$ 时取 $\beta=3,d=5$，得 $-b-T\le h/32$。
* $N\le6h$ 且 $4h\le N$ 时，设 $c=(N-2h)/(2(N-h))\in[1/3,2/5]$。有 $-T\le cO$。将 $O\le2b+h/8$ 和 $O\le3b+h/16$ 分别乘以 $3c-1$ 和 $1-2c$ 后相加，得到
$$
 -b-T\le(4c-1)h/16=\frac{h(N-3h)}{16(N-h)}\le N/156.
$$
最后一步用 $468(117h^2-43hN+4N^2)=(234h-43N)^2+23N^2$。
* $4h\ge N$ 且 $10h\le3N$ 时，由 (5) 得 $-T\le O/3$，取 $d=4$ 得 $-b-T\le h/48$。
* $10h\ge3N$ 时用 $-T\le O/4$ 和 $d=5$ 得 $-b-T\le h/128$。

现在取任意大小为 $s$ 的底集，记其内部非空行数为 $m$，总大小为 $w$。同步归纳证明 $3m\le2^s$，并且
$$
 (s+L)m-2w\le D_L2^s,\qquad
 (D_0,D_1,D_2,D_3,D_4)=
 \left(\frac{367}{4992},\frac9{64},\frac14,\frac5{12},\frac23\right).
 \tag{7}
$$
当 $s=0$ 时有 $m=0$。当 $s=n+1$ 时，由归纳假设 $3a\le N$，又有 $3b\le3h\le N$。式 (7) 左边拆成
$$
 (n+L+1)a-2w(A)+(L-1)b-T.
$$
当 $L=4$ 时，对 $A$ 用指标 4 的界，再用 $a\le N/3$ 和 (6)。当 $L=3,2,1,0$ 时，用 $D_L=(D_{L+1}+\psi_{L-1})/2$。这就完成同步归纳。

## 4. 密度至少为二十五分之一时

对 $m>0$ 设 $z=2^s/m$。由 (7)，
$$
 \frac{2w}m-\log m\ge\log z+L-D_Lz.
$$
在 $[3,10]$ 用 $L=2$，在 $[10,149/10]$ 用 $L=1$，在 $[149/10,25]$ 用 $L=0$。由凹性，只需检查端点。以下各界都可取整数次幂验证。
$$
 \log 3\ge19/12,\qquad\log10\ge33/10,\qquad
 \log(149/10)\ge113/29,\qquad\log25\ge65/14 .
$$
代入后每段均至少为 $14/5$。[六项精确余量](minimum-check.txt)中，在公共端点 $149/10$ 的两项为 $23/18560$ 和 $1649/1447680$。

## 5. 密度较小时

对 $s$ 归纳证明 $2w\ge J(m)+14m/5$。当 $m=0$ 时显然成立，$2^s\le25m$ 时用第 4 节。否则取 $s=n+1$ 并按前述方法拆分。若 $b=0$，对 $A$ 用归纳假设。当 $b>0$ 时，下面证明
$$
 2(w(B)+b)\ge J(a+b)-J(a)+\frac{283}{100}b. \tag{8}
$$
与 $A$ 的归纳界相加即可。

若 $5h\le N$，取 $q=\max(a,5b)$。由 $qh\le bN$ 和 (3) 得 $2w(B)\ge b(\log q+5/2)$。由 $J$ 的凸性，先把增量起点平移到 $q$，再用区间 $[q,4q/3]$ 上的弦，得到 $J(a+b)-J(a)\le b\log q+4b\log(4/3)$。此时 $2+5/2-4(2-19/12)>283/100$。

若 $5h\ge N$，取 $q=\max(a,3b)$。有 $qh\le bN$，且 (5) 给出 $T\ge-3O/8$。故
$$
 2w(B)\ge b\left(\tfrac38\log q+\tfrac58 n\right).
$$
这时对增量用
$$
 J(a+b)-J(a)\le b\left(\tfrac38\log q+\tfrac58\log(a+b)+\tfrac{13}9\right).
 \tag{9}
$$
证明时从左边减去 $\tfrac58 b\log(a+b)$。余项是 $J(a+b)-J(a)$ 与 $a\log(1+b/a)$ 以 $3/8$ 和 $5/8$ 为权重的和，当 $a=0$ 时第二项取零。由 $J$ 的凸性及对数的凹性，两项都随 $a$ 增大而不减。将 $a$ 换成 $q$，于是只需
$$
 (q+3b/8)\log(1+b/q)\le 13b/9 .
$$
当 $0\le t\le1/3$ 时，$(1+3t/8)^2\le1+t$。比较导数得 $\ln(1+t)\le t/(1+3t/8)$。取 $t=b/q$，再用 $1/\ln2<13/9$，就得到 (9)。由 $25m\le2^{n+1}$ 有 $n-\log m\ge51/14$，且 $2+(5/8)(51/14)-13/9>283/100$。这就证明了 (8)。

最后，$m>0$ 时若 $2w\ge J(m)+14m/5$ 取等，则 $2^{10w}=m^{5m}2^{14m}$。因此 $m=2^k$ 且 $10w=5km+14m$，推出 $5\mid m$，矛盾。故 (1) 中允许等号。

## 6. 内部条件的局限

[六点枚举](minimum.txt)中，所有由非空行组成、至少有一行、并封闭且满足 (2) 的族都有 $w/m-\tfrac12\log m>2$。这个现象不能推广到任意维数。

取 $r$ 点上的递增族 $P$，满足 $3|P|<2^r$。另取 $t$ 个新点，构造
$$
 \mathcal H=\{X\cup Y:X\in P,\quad \varnothing\ne Y\subseteq [t]\}.
$$
此族并封闭且满足 (2)。若 $S$ 有新点，就选一个新点为 $i$。属于 $U_i(S)$ 的集合，其旧点部分必须属于 $P$。把递增族限制到更小的底集不会提高密度，因为可以任意补入被删的坐标。所以上影比例至多为 $|P|/2^{r+1}<1/6$。若 $S$ 只有旧点，则没有内部行。若底集含未使用的点，直接选这样的点即可。

用数字串表示集合，取 $P=\{12,123,124,1234,134\}$ 及 $t=5$，则 $m=155,w=865$，差值为 $1.94258\ldots$。一般地，差值等于
$$
 \frac{w(P)}{|P|}-\tfrac12\log|P|
 +\frac{t2^{t-1}}{2^t-1}-\tfrac12\log(2^t-1).
$$
最后两项之和随 $t\to\infty$ 趋于零。再取 $3|P|+1=2^r$ 的[递增族序列](classes-zh.md)，说明只依靠并封闭和 (2)，普适常数不可能超过 $1+\tfrac12\log3=1.79248\ldots$。这些例子都有高频元素，只限制了内部条件能推出的结论。

## 7. 递增族的精确下确界

任取非负整数 $M$。在所有非空有限底集上，考虑满足 (2) 并且行数大于 $M$ 的递增族 $\mathcal H$。则
$$
 \inf\left(\frac{w(\mathcal H)}{|\mathcal H|}-\frac12\log|\mathcal H|\right)
 =1+\frac12\log3, \tag{10}
$$
且没有任何一个族取到这个值。

**下界。** 对每个点 $i$，将它添入不含它的行，得到含它的行，且映射是单射。在整个底集 $V$ 上，含它的全部行恰好是 $U_i(V)$。故 (2) 推出 $3|\mathcal H|<2^{|V|}$。又因 $\uparrow\mathcal H=\mathcal H$，可应用[三分之一条件下的严格不等式](classes-zh.md)。

**上界。** 第 6 节公式中的最后两项之和为
$$
 \frac{t}{2(2^t-1)}+\frac12\log\frac{2^t}{2^t-1}\le\frac2t\qquad(t\ge4).
$$
这里用到归纳易得的 $t^2\le2^t$。当 $x\ge3$ 时，由 $\ln(1+u)\le u$ 和 $\ln 2>2/3$ 得 $\tfrac12\log((x+1)/x)\le1/(x+1)$。取 $r=2t$，选满足 $3|P|+1=2^{2t}$ 和 $2w(P)=(2t+2)|P|$ 的递增族。再次利用此对数估计，起始族的差值至多为 $1+\tfrac12\log3+2^{-2t}$。第 6 节的乘积族仍递增，至少有 $t$ 行，差值至多为 $1+\tfrac12\log3+3/t$。可令 $t>M$ 且让最后一项任意小。

**等价的递归检验。** 对非空有限底集 $V$ 上的任意集合族，即使没有并封闭性，(2) 也等价于以下条件。可以选出一点 $i$ 使 $6|U_i(V)|<2^{|V|}$，且所有不含 $i$ 的行在剩余底集上继续满足 (2)。必要性由限制立即得到，此时任意满足不等式的点都可选。反过来，对含 $i$ 的 $S\subseteq V$，每个 $U_i(S)$ 中的集合都能以 $2^{|V|-|S|}$ 种方式扩张到 $U_i(V)$ 中。因此 $i$ 在 $S$ 上也合用。其他子集由递归假设处理。底集外未使用的点，上影为空。删至空底集时结束。按此条件逐点添加新坐标，就得到上述乘积构造。

**核验范围。** 主定理、(2) 到 (9) 在应用中所需的形式、整数比较、递归判据及 (10) 均已用 Lean 证明。[ShadowLift](../formal/Frankl/ShadowLift.lean) 给出递归等价性，[ShadowProduct](../formal/Frankl/ShadowProduct.lean) 逐次拼接两个面构造例子，[ShadowBarrier](../formal/Frankl/ShadowBarrier.lean) 对任意 $M$ 证明 (10)。另有[独立检查](verification.md#increasing-families)。(10) 限制了只靠并封闭与 (2) 能推出的常数。去掉递增性后的精确下确界仍待确定。Frankl 猜想的一般情形仍未解决。
