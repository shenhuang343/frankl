# Frankl 猜想的平均大小判据达到 71/47

**未经独立人工同行评审的 AI 研究稿。** [English](truncation.md) · [Lean 主定理](../formal/Frankl/FullCriterion.lean) · [核验范围](verification.md#truncation-and-integer-scores)

[等高集与奇偶性](levels-zh.md)已将两种计数方式下的常数都改进到 $8/5$。

设 $\mathcal F$ 是由互异有限集组成的有限并封闭族，至少有一个非空成员。把成员称为行，记 $w=\sum_{X\in\mathcal F}|X|$、$m=|\mathcal F|$。对数以 2 为底，记 $J(x)=x\log x$，取 $J(0)=0$。

**定理。** 若
$$
 \frac{w}{m}\le\frac12\log m+\frac{71}{47},
 \tag{1}
$$
则有元素至少出现在 $\mathcal F$ 一半的行中。把 (1) 中的 $m$ 换成 $|\mathcal F\cup\{\varnothing\}|$，结论仍成立。两种计数方式都可用等价整数判据
$$
 2^{94w}\le m^{47m}2^{142m}.
 \tag{2}
$$
定理不限制行数和元素个数。常数 $71/47=1.510638\ldots$ 加在 Reimer 平均大小下界上。Frankl 猜想的一般情形仍未解决。

[此前判据](minimum-zh.md)的常数是 $7/5$，只计非空行。这里对同一上半族的生成元权重采用多种截断，把所得估计加权合并。归纳前先对上半族的界取整，就能把空集也纳入平均值。

## 1. 内部行

对任一非空有限底集 $S$ 定义
$$
 U_i(S)=\{Y\subseteq S:\exists X\in\mathcal F,\ i\in X\subseteq Y\}\quad(i\in S).
$$
若所有元素的出现频率均严格低于一半，则
$$
 6\min_{i\in S}|U_i(S)|<2^{|S|}\quad\text{对每个非空 }S\text{ 成立}. \tag{3}
$$
否则，把各行按其在违反条件的 $S$ 外的部分分组。每组在 $S$ 上的迹与内部行取并后仍属于该组。[局部秩估计](../rows/boolean-zh.md)迫使每组迹的平均大小至少为 $|S|/2$，求和得到矛盾。这一步有 [Lean 证明](../formal/Frankl/InsideDensity.lean)。

下面对满足 (3) 且至少有五行的并封闭族证明
$$
 2w\ge J(m)+\tfrac{142}{47}m .\tag{4}
$$
这里 $m$ 包括可能存在的空集。条件 (3) 对子族仍然成立。对 $|S|$ 归纳时考察 $\mathcal F\cap 2^S$，用 $m,w$ 表示这个内部族的行数和总大小。

取使 $|U_i(S)|$ 最小的 $i$，令 $V=S\setminus\{i\}$、$n=|V|$、$N=2^n$，记
$$
 A=\mathcal F\cap2^V,\qquad B=\{X\subseteq V:X\cup\{i\}\in\mathcal F\}.
$$
令 $a=|A|,b=|B|$、$h=|\uparrow B|$，其中上影在 $V$ 内计算。设 $T=2w(B)-nb$。有 $m=a+b,w=w(A)+w(B)+b$，以及 $h=|U_i(S)|$、$3h<N$。由于 $B$ 并封闭且与 $A$ 中任一行取并后仍在 $B$ 中，由[并像大小不等式](relative-zh.md)得到 $ah\le bN$。

## 2. 截断转移

将 $B$ 中的行在 $V$ 内取补集，记补集行的下闭包为 $K$。对 $y\in K$，记包含 $y$ 的所有补集行之交为 $x(y)$。按 $x(y)$ 分类，$G_X=\{y:x(y)=X\}$ 的大小 $j_X\ge1$，且 $\sum_X j_X=h$。令 $v(y)=1/j_{x(y)}$，在 $K$ 外取零。由[生成元类之间的单射](classes-zh.md)，$v$ 随包含关系递减。记 $F(j)$ 为 $0,\ldots,j-1$ 的二进制展开中 1 的总数，$j\ge1$ 时设 $o(j)=2F(j)/j$。

这里的生成元权重和截断方法源自 [Aguilera 第 7.3 节](https://hexagonmath.org/pdf/2612.08211v1)和 [Long 第 2 版引理 3–5 及命题 6](https://hexagonmath.org/pdf/2612.08301v2)。下面说明符号、归一化和所需前提。对支撑在 $K$ 中的非负递减权重 $f$ 设
$$
 D(f)=\sum_{k\in V}\sum_{y\subseteq V}(f(y)-f(y\cup\{k\})),\qquad
 M(f)=\sum_{y\in K}f(y)|x(y)\setminus y|.
$$
按坐标求差可得 $D(f)=\sum_y(n-2|y|)f(y)$。特别地 $T=D(v)-2M(v)$。

设 $6h\ge N$，记
$$
 z=N/h,\qquad \gamma=\max\left(\frac z{2(z-1)},\frac2{z-1}\right).
$$
此时 $3\le z\le6$、$0\le\gamma\le1$。对 $t\ge0$ 定义
$$
 v_t=(v-t)_+,\quad p_t=\min(v,(2v-t)_+),\quad f_t=\min(v,t),\qquad
 \tau(u)=\min(1,(2-u)_+).
$$
在 $G_X$ 上有 $p_t=v\tau(tj_X)$。对 $k\in V$，在不含 $k$ 的面上定义事件
$$
 E_k=\{y\subseteq V\setminus\{k\}: A\cup B\text{ 中没有含 } k
     \text{ 的行与 }y\text{ 不交}\}.
$$
在该面与 $K$ 的交上，这恰好表示 $k\in x(y)\setminus y$。因为若有 $A$ 中的行作为见证，将它与 $B$ 中和 $y$ 不交的一行取并即可。[转移不等式](../audit/density-zh.md#3-从生成元到截断转移引理-4)表明，对各个 $k$ 把所有进入 $E_k$ 的边的上端权重 $p_t$ 加起来，所得总和的两倍至多为 $D(v_t)$。

$E_k$ 递增。沿 $i$ 投影 $U_k(S)$，重数至多二，由 $i$ 的最小性得到 $E_k$ 在该面上的密度至多为 $1-h/N$。由[最小上影证明第 2 节](minimum-zh.md)，立方体最小归一化边界在 $u\le1-h/N$ 时满足 $\phi(u)\ge\gamma u$。把[进入估计](../audit/density-zh.md#2-进入递增事件的代价引理-3)用于 $p_t\mathbf1_{E_k}$，得 $D(v_t)\ge2\gamma M(p_t)$。这里用到了 $p_t$ 的递减性，乘以事件指示函数以后，正增量只会出现在进入该事件的边上。

$f_t$ 的每个正水平集都是大小至多为 $h$ 的下集，故可用 $\phi(u)\ge2u$。对水平集的高度积分，得 $D(f_t)\ge2\sum_y f_t(y)=2\sum_X\min(1,tj_X)$。类 $G_X$ 中的遗漏集 $X\setminus y$ 构成下集，故 $\sum_{y\in G_X}|X\setminus y|\le F(j_X)$。先确定 $1-\gamma\tau(tj_X)\ge0$，再用这条上界。由 $v=v_t+f_t$ 得到对任意 $t\ge0$ 成立的估计
$$
 T\ge\sum_X\left[2\min(1,tj_X)-(1-\gamma\tau(tj_X))o(j_X)\right].
 \tag{5}
$$
形式化证明见 [CutTransfer](../formal/Frankl/CutTransfer.lean)、[CutEntry](../formal/Frankl/CutEntry.lean) 和 [CutCost](../formal/Frankl/CutCost.lean)。

对任意 $h$，未截断的生成元类估计还给出
$$
 T\ge\beta b-O,\qquad O=\sum_X o(j_X),\qquad
 O\le(d-1)b+h/2^d,\qquad O\le b(n-\log q).
 \tag{6}
$$
这里 $d=0,1,\ldots$，正整数 $q$ 满足 $qh\le bN$。总可取 $\beta=2$，当 $6h\le N$ 时可取 $\beta=3$，当 $26h\le5N$ 时可取 $\beta=13/5$。最后一项利用了[边界估计](minimum-zh.md)，在 $u\le1/6$ 时有 $\phi(u)\ge3u$，在 $1/6\le u\le5/26$ 时有 $\phi(u)\ge1/2$。

## 3. 用有限次比较覆盖所有类大小

下证
$$
 \ell b-T\le\psi_\ell N,\qquad
 (\psi_3,\psi_2,\psi_1,\psi_0,\psi_{-1})=
 \left(\frac13,\frac5{36},\frac{23}{500},\frac1{80},\frac1{192}\right).
 \tag{7}
$$
对 $\ell=3$，在 (6) 中取 $\beta=2,d=0$。若 $6h\le N$，对其余指标取 $\beta=3,d=4-\ell$。否则，对 (5) 做加权平均，下表每行的权重均除以该行总和。

| $\ell$ | $t=1$ | $1/2$ | $1/4$ | $1/8$ | $1/16$ | $1/32$ | $1/64$ | $0$ | 总和 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 6 |
| 1 | 12 | 5 | 7 | 8 | 8 | 0 | 0 | 0 | 40 |
| 0 | 0 | 0 | 6 | 8 | 9 | 11 | 12 | 2 | 48 |
| −1 | 0 | 0 | 0 | 0 | 0 | 1 | 1 | 2 | 4 |

记 $B_\ell(x,y)$ 为下式按表中相应权重所得的平均值
$$
 \ell-2\min(1,tx)+(1-\gamma\tau(tx))y .
$$
由 $\sum_X j_X=h$，只需证明 $B_\ell(j,o(j))\le\psi_\ell zj$。检查可缩减为以下几步。

* 由[二进制估计](classes-zh.md)，在 $[2^k,2^{k+1}]$ 上把 $o(j)$ 换成 $k-1+j/2^k$，表达式只会增大或不变，在两个端点取值精确。此区间上每个 $\min(1,tj)$ 和 $\tau(tj)$ 都是仿射函数。最后的乘积是凸的，因为两个仿射因子的斜率都非负。所以只需检查端点。
* 从 $j=128$ 起用 $o(j)\le6+j/128$。这时截断项和乘数均为常数，斜率至多为 $1/128\le\psi_\ell z$。因此只需检验 $j=2^k,0\le k\le7$。
* 表达式随 $\gamma$ 增大而不增。对 $\gamma$ 用三条切线下界
$$
 \gamma\ge\max((16-z)/18,(14-2z)/9,(5-z)/2).
$$
清去正分母后，利用 $(z-4)^2\ge0$ 和 $(z-3)^2\ge0$ 即可验证。代入后只剩分段仿射比较。这条下界折线的顶点 $(z,\gamma)$ 为 $(3,1),(17/5,4/5),(4,2/3),(6,5/9)$。

下表是每个顶点的最小余量 $\min_{0\le k\le7}(\psi_\ell z2^k-B_\ell(2^k,k))$。

| $\ell$ | $3$ | $17/5$ | $4$ | $6$ |
|---:|---:|---:|---:|---:|
| 2 | 0 | 2/45 | 5/36 | 5/12 |
| 1 | 1/125 | 7/625 | 1/375 | 1043/9000 |
| 0 | 1/120 | 11/300 | 1/720 | 29/5760 |
| −1 | 1/2 | 1/15 | 0 | 7/72 |

[128 项完整余量](truncation.txt)可用[精确分数](truncation.py)复算。[Lean 证明](../formal/Frankl/CutTables.lean)直接使用切线不等式做符号比较，再做[区间插值](../formal/Frankl/CutMix.lean)。

## 4. 把空集纳入归纳

对维数 $s$，用 $M$ 控制行数，用 $S_L$ 控制五个量 $(s+L)m-2w$，其中 $L=4,3,2,1,0$。零维时允许空集，初值为 $(M,S_4,S_3,S_2,S_1,S_0)=(1,4,3,2,1,0)$。当 $s=n+1$ 时，把所估计的量拆成
$$
 (n+L+1)a-2w(A)+(L-1)b-T .
$$
上半族的贡献为整数，所以用 (7) 之后可以向下取整。下一维的六个上界依次是
$$
 \begin{aligned}
 &M+\lfloor N/3\rfloor,\quad S_4+M+\lfloor N/3\rfloor,\quad S_4+\lfloor5N/36\rfloor,\\
 &S_3+\lfloor23N/500\rfloor,\quad S_2+\lfloor N/80\rfloor,\quad S_1+\lfloor N/192\rfloor .
 \end{aligned} \tag{8}
$$
在 $s=8$ 时得到 $(82,162,97,53,28,15)$。因此所有 $s\ge8$ 都满足
$$
 3m\le2^s,\qquad (s+L)m-2w\le D_L2^s,\quad
 (D_4,D_3,D_2,D_1,D_0)=
 \left(\frac23,\frac{29}{72},\frac{4039}{18000},\frac{533}{4500},\frac{8903}{144000}\right).
$$
这是因为 (8) 保持这些界，其中 $L<4$ 时有 $D_L=(D_{L+1}+\psi_{L-1})/2$。

若 $m>0$，设 $p=2^s/m$。有 $2w/m-\log m\ge\log p+L-D_Lp$。当 $p\le32$ 时，在 $[2,4],[4,8],[8,18],[18,32]$ 四段上依次取 $L=3,2,1,0$。由凹性只需检查端点，用到 $\log18\ge25/6$。八次比较中，相对于 $142/47$ 的最小保证余量为 $59/211500$，出现在 $32$。

**小规模情形。** 由 (8)，至多四个点上只能有至多四行。所以 $m\ge5$ 时，包含其余所有行的最大行至少有五个点。对任一非空行在其自身上应用 (3)，知其大小至少为三。故 $w\ge3m-1$。利用 $\log5\le5/2$ 和 $\log6\le13/5$ 就覆盖了 $m=5,6$。

对 $s\le7,m\ge7$，(8) 给出 $m\le40$ 以及
$$
 2w\ge\max(8m-15,9m-27,10m-48).
$$
若 $m=7$ 用 $\log7\le17/6$。对 $8\le m\le40$，在 $[2^k,2^{k+1}]$ 上用弦给出的 $J(m)\le(k+2)m-2^{k+1}$，依次取 $k=3,4,5$ 即可。这就证明了这些情形下的 (4)。

## 5. 稀疏族

对 $s$ 归纳。前面已经处理了 $m=5,6$、$s\le7$ 以及 $s\ge8$ 且 $2^s\le32m$ 的情形。剩下 $m\ge7,32m\le2N$。若 $b=0$ 就对 $A$ 用归纳假设。若 $b>0$，先证明
$$
 2(w(B)+b)\ge J(a+b)-J(a)+\tfrac{142}{47}b. \tag{9}
$$

**当 $26h\le5N$ 时。** 取 $q=\max(a,5b)$，从而 $qh\le bN$。由 (6) 得 $2w(B)\ge b(\log q+13/5)$。先将凸函数 $J$ 的增量起点从 $a$ 平移到 $q$，再用 $[q,6q/5]$ 上的弦，得到
$$
 J(a+b)-J(a)\le b\log q+6b\log(6/5).
$$
由 $6^{441}<2^{116}5^{441}$ 得 $6\log(6/5)\le232/147$。因此 (9) 的余量除以 $b$ 后至少是 $2+13/5-232/147-142/47=17/34545$。

**当 $26h\ge5N$ 时。** 取 $q=\max(a,3b)$，仍有 $qh\le bN$。这时 $\gamma\ge13/21$。在 (5) 取 $t=0$ 得 $T\ge-8O/21$，故
$$
 2w(B)\ge b\left(\frac8{21}\log q+\frac{13}{21}n\right).
$$
还需以下增量估计
$$
 J(a+b)-J(a)\le b\left(\frac8{21}\log q+\frac{13}{21}\log(a+b)+\frac{29}{20}\right).
 \tag{10}
$$
从左边减去 $\frac{13}{21}b\log(a+b)$，余项是 $J(a+b)-J(a)$ 与 $a\log(1+b/a)$ 的凸组合，后者在 $a=0$ 时取零。两项都随 $a$ 增大而不减。把 $a$ 换成 $q$，再用
$$
 (q+8b/21)\log(1+b/q)
 \le\frac{501}{500}(q+3b/8)\log(1+b/q)
 \le\frac{501}{500}\frac{13}9 b\le\frac{29}{20}b.
$$
第一步用 $q\ge3b$。第二步用[短区间上的对数估计](minimum-zh.md)，即在 $0\le u\le1/3$ 上通过比较导数得到 $\ln(1+u)\le u/(1+3u/8)$。由 $n-\log m\ge4$ 及 $2+4(13/21)-29/20-142/47=97/19740>0$，得到 (9)。

若 $a\ge5$，把 (9) 与 $A$ 的归纳界相加即可。若 $a\le4$，改用
$$
 2w(A)\ge J(a)+4(a-1),\qquad 2(w(B)+b)\ge J(b)+(4+\log3)b .
$$
第一式逐一检查 $a=0,1,2,3,4$，用到非空行大小至少为三、至少有两个不同的非空行时最大行大小至少为四。第二式在 (6) 中取 $q=3b,\beta=2$ 即得。由二元熵的上界 $J(m)-J(a)-J(b)\le m$，相对于 (4) 的余量至少为
$$
 4(a-1)+(4+19/12)b-(1+142/47)(a+b)\ge0,
$$
最后一步用 $a\le4,a+b\ge7$。这就完成了归纳。另有[删除空集后的归纳证明](../formal/Frankl/CutInduction.lean)，适用于任意正数个非空行。

## 6. 回到 Frankl 猜想

严格反例至少有五行。否则每个元素只可能出现至多一次，而全体行的并本身就是一行，包含所有出现过的元素。这样就只能有最大行和可能存在的空集，必然有高频点。因此可以应用 (3) 和 (4)。若 (4) 取等，则
$$
 m^{47m}2^{142m}=2^{94w}.
$$
从而 $m=2^k$ 且 $47km+142m=94w$，推出 $47\mid m$，矛盾。故 (1) 允许等号。补入空集保持并封闭性、总大小和严格反例性质，因而也得到补入空集后的判据。

下表是不同原始行数的严格反例必须达到的总大小下界。最后一列先补入缺少的空集再检验。

| 原始行数 | $7/5$ 含空集 | $7/5$ 缺空集 | $71/47$ 含空集 | $71/47$ 缺空集 |
|---:|---:|---:|---:|---:|
| 64 | 277 | 282 | 289 | 294 |
| 128 | 622 | 628 | 642 | 648 |
| 731 | 4494 | 4501 | 4582 | 4589 |
| 1024 | 6547 | 6554 | 6667 | 6675 |

[Lean 证明](../formal/Frankl/FullCriterion.lean)所用的反例行数下界只有本节开头的五行观察。更强的反例行数下界见[独立研究](../rows/band-zh.md)。[趋近极限的例子](minimum-zh.md)仍表明，只凭 (3) 和并封闭，常数无法超过 $1+\tfrac12\log3$。
