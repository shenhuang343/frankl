# Frankl 完备性的四分之一界

**未经独立人工同行评审的 AI 研究稿。** [English](quarter.md) · [Lean 主定理](../formal/Frankl/FourthDensity.lean) · [取等结构](../formal/Frankl/FourthEquality.lean) · [端点](../formal/Frankl/FourthFree.lean) · [精确核验](check_quarter.py) · [核验范围](verification.md#quarter-threshold)

[英文预印本与引用](https://shenhuang343.github.io/frankl/fc-quarter.html) · [Hexagon 2612.12139v1](https://hexagonmath.org/2612.12139v1) · [PDF](../docs/fc-quarter-v1.pdf)

> [后续结果](endpoint-zh.md)已将等号的解析证明扩展到五列及以上，并将删除自由列后的余项降至至多四列。下文处理的七列及以上部分仍是合并证明的一环。

设 $V$ 是由 $n$ 个标记列组成的集合，$P$ 是任意有限集合的有限族。称集合为行，元素为列。记 $\langle P\rangle$ 为从 $P$ 的子族取并得到的所有行，包括空并。定义**内部密度** $\rho_V(B)=|B\cap 2^V|/2^n$。一行只要含外部列就不计入，不能把它投影到 $V$ 上再计数。

**定理 1。** 下列任一条件都足够。

* $n\ge2$ 且 $\rho_V(\langle P\rangle)>1/4$。
* $n\ge7$ 且 $\rho_V(\langle P\rangle)\ge1/4$。

此时每个包含 $P$ 的有限并封闭族 $H$ 都满足
$$
 \boxed{\quad \exists i\in V,\qquad 2|\{X\in H:i\in X\}|
         \ \ge\ |H\cup\{\varnothing\}|.\quad} \tag{1}
$$
因此 $P$ 在 $V$ 上是 Frankl 完备的。扩张可增添任意有限个新列。若 $H$ 不含空集，结论是严格过半。可以只统计给定行，也可以对标记列的任意子集应用判据。例如，九列时足够的内部并数从 [135](census-zh.md) 降至 **128**。

**定理 2。** 设 $n\ge2$，并封闭族 $H$ 的每个标记列都至多出现一半，则
$$
 \rho_V(H)\in [0,1/4]\cup\{1/2,1\}.
$$
当内部密度至少为 $1/4$ 时，空行必在 $H$ 中，且除至多六列外，其余标记列在每一行中都可以自由增删。密度严格超过 $1/4$ 时，例外至多两列，具体结构见第 8 节。因此开区间 $(1/4,1/2)$ 保证某个标记列严格过半。这里统计的是 $H$ 自身的内部行。只给出必含行时，仍可扩张至整个幂集，让每列恰好一半。

跨维数统一考虑时，定理 1 中的严格界最优。在二、三、四列上，以下[三个例子](../formal/Frankl/FourthSharp.lean)的密度都恰为 $1/4$。
$$
 \{\varnothing\},\qquad
 \{\varnothing,123\},\qquad
 \{\varnothing,123,124,1234\}.
$$
数字串表示一行所含的列。分别取势函数 $(1,1)$、$(1,1,1)$、$(4,4,3,3)$，所有[限制测试](../formal/Frankl/MorrisTests.lean)的得分均严格为负，从而均不完备。三列时还能直接给出扩张。增添三个标签。没有标签时保留空行和 $123$。仅含第 $j$ 个标签时，原三列部分取缺少 $j$ 的全部四种子集，再加 $123$。含至少两个标签时，原三列部分可任取。整个族并封闭，共 49 行，每个标记列出现 24 次。

五、六列时，另一项[有限枚举](verification.md#internal-density)给出不完备族的最大行数分别为 7 和 14。因此结合枚举可把等号扩展至这两个维数。本节所链接的 Lean 主定理在这两个维数使用严格界。一般的 Frankl 猜想仍未解决。

## 1. 缩小标记集并选取权重

先证明一个局部结论。设 $B\subseteq 2^V$，$n\ge7$，满足
$$
 |B|\ge 2^{n-2},\qquad |B\cap 2^W|\le 2^{|W|-2}
 \quad(W\subsetneq V,\ |W|\ge2). \tag{2}
$$
只用到删去一至五列的情形。$B$ 无须并封闭。

若内部密度严格超过 $1/4$，取满足这一条件且至少有两列的极小标记集，只保留落在其中的行。若其大小为 $2,3,4,5,6$，则行数分别至少为 $2,3,5,9,17$，可用 [39/148 定理](census-zh.md)。否则满足 (2)。当 $n\ge7$ 且恰取等号，若某个更小的标记集满足严格条件，直接用前面的结论。否则仍然满足 (2)。对 $\langle P\rangle$ 和扩张 $H\cup\{\varnothing\}$ 应用上述推理可得 (1)。

令 $M=2^{n-1}$，对每个 $i\in V$ 定义
$$
 B_i=\{X\in B:i\in X\},\quad
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},\quad
 x_i=|B_i|/M,\quad u_i=|\Gamma_i|/M.
$$
取权重 $q_i=\min(1,x_i+u_i)$。删去 $i$ 后的计数给出 $u_i\ge x_i\ge1/4$，故 $q_i\in[1/2,1]$。乘以 $M$ 即得整数权重。

固定 $i$，令 $U=V\setminus\{i\}$，用 $[C]=|C|/M$ 表示 $U$ 上行族的质量。在[单面判据](README.md#2-the-networks-and-their-cuts)中，任取向上封闭族 $\mathcal A\subseteq 2^U$，其每一行都与 $B_i$ 的每一行相交。定义
$$
 D=\{X\subseteq U:U\setminus X\notin\mathcal A\},\quad
 h=[D],\quad d_k=[D_k]-[D_{\bar k}],\quad
 s=\sum_{k\in U}d_k,\quad T=\sum_{k\in U}d_k^2 .
$$
下标 $k$、$\bar k$ 分别选出含 $k$、缺 $k$ 的行。$D$ 向上封闭，各 $d_k$ 非负，等于 $\mathcal A$ 上相应列的归一化差值，也等于沿第 $k$ 个方向进入 $D$ 的边数除以 $M$。只需证明
$$
 \sum_{k\in U}d_k q_k\ \ge\ q_i(1-h). \tag{3}
$$
[权重](../formal/Frankl/FourthHalf.lean) · [切面](../formal/Frankl/FourthFaces.lean) · [缩小标记集](../formal/Frankl/FourthDensity.lean)

## 2. 选出半个切面的行

记 $X+i=X\cup\{i\}$，$R_i=\{X\subseteq U:X+i\in\Gamma_i\}$。由相交条件 $R_i\subseteq D$。从 $B_i$ 抹去 $i$ 后的行中选出 $\xi$，从 $B$ 中缺 $i$ 的行里选出 $\eta$，使
$$
 x=[\xi]=\min(x_i,1/2),\qquad z=[\eta]=1/2-x .
$$
由 (2) 可知行数足够。此时 $\xi\subseteq R_i\subseteq D$。令
$$
 m=h-x,\quad l=h-u_i,\quad R=1/4-z,\quad
 N=\max(0,2h-1-m-l).
$$
于是 $0\le l\le m\le h-1/4$，$z=1/2-h+m$，$R=h-m-1/4$。即便 $x_i>1/2$，仍有 $q_i\le 2h-m-l-N=\min(1,x+u_i)$。

对 $k\in U$ 定义
$$
 Y_k=\{X\subseteq U:\exists Z\in\eta_k,\ Z\subseteq X\},\qquad
 G_k=\{X\in D:X+i\in\Gamma_k\}.
$$
两族都向上封闭，其中各行都含 $k$。再令
$$
 L_k=z-[\eta_k]-[Y_k],\quad
 B'_k=L_k-[Y_k\setminus D],\quad
 \mu_k=d_k+[\xi_{\bar k}]-[G_k].
$$
计入 $x_k$ 的行包括 $\eta_k$ 及 $\xi_k$ 补入 $i$ 后的行。计入 $u_k$ 的行包括 $Y_k$，以及把 $i$ 补入互不相交的 $Y_k\setminus D,G_k$ 后得到的行。因此
$$
 x_k+u_k\ge1/2+d_k-B'_k-\mu_k. \tag{4}
$$
还有一个删列性质。若 $X\in R_i\setminus G_k$，则证明 $X+i\in\Gamma_i$ 的每个 $B_i$ 中的见证行都缺 $k$，故 $X\setminus\{k\}\in R_i$。

[选行](../formal/Frankl/FourthHalf.lean) · [删列](../formal/Frankl/FourthLift.lean) · [互不重叠的计数](../formal/Frankl/FourthCount.lean)

## 3. 缺列切面的子集界

取 $S\subseteq U$，$1\le r=|S|\le4$。有
$$
 L_k\le z,\qquad (2^r-1)\sum_{k\in S} L_k\le rR . \tag{5}
$$
令 $a_b$ 为 $\eta$ 中与 $S$ 恰交于 $b$ 个点的行数。令 $c_b$ 为满足 $k\in S$、$X\in Y_k$、$|X\cap S|=b$ 的有序对 $(k,X)$ 的个数。则 $b a_b\le c_b$。当 $1\le b<r$，有 $(r-b)c_b\le b c_{b+1}$。这是因为可以补入 $S$ 中任一缺少的点，而逆向删除时不能删掉指定点 $k$。

由此可得
$$
 r2^r\sum_{b=1}^r a_b\le(2^r-1)\sum_{b=1}^r(b a_b+c_b).
$$
将右边含 $a_b$ 的项移到左边，其系数 $r2^r-(2^r-1)b$ 为正，所以可把 $a_b$ 换成 $c_b/b$。此时 $c_b/(b\binom rb)$ 随 $b$ 不减。只需验证
$\sum_{b=1}^r [r2^r-2(2^r-1)b]\binom rb\, c_b/(b\binom rb)\le0$。方括号内的量随 $b$ 递减，且在 $b=1,\ldots,r$ 上按二项式系数加权的和为零。Lean 直接处理四种 $r$。

注意 $\sum b a_b=\sum_{k\in S}|\eta_k|$，$\sum c_b=\sum_{k\in S}|Y_k|$。删去 $\{i\}\cup S$ 后有 $2^r a_0/M\le1/4$。整理即得 (5)。

固定 $j\in U$ 和任意 $t\le L_j$。若 $S\subseteq U\setminus\{j\}$ 且 $1\le r=|S|\le3$，还有
$$
 (2^r-1)\sum_{k\in S}\left(B'_k-\left((h-d_j)/2-t\right)\right)
 \le r(R-t). \tag{6}
$$
把 $\eta,Y_k$ 限制到缺 $j$ 的行，分母仍取 $M$。记限制后的质量为 $\alpha,y'_k$，且 $b'_k=[(\eta_{\bar j})_k]$，$L'_k=\alpha-b'_k-y'_k$。因 $[Y_j]\ge[\eta_j]$，有 $2\alpha\ge z+L_j$。在小一维的立方体上用相同的分层计数，得 $(2^r-1)\sum L'_k\le r(1/8-\alpha)$。

把 $j$ 补入限制后的行，得到 $[Y_k]\ge2y'_k$。至少有 $y'_k-(h-d_j)/2$ 的质量落在 $D$ 外。用 $b'_k\le y'_k$ 得
$$
 B'_k\le z-b'_k-3y'_k+(h-d_j)/2
 \le 2L'_k-t+(h-d_j)/2 .
$$
再由 $1/4-2\alpha\le R-t$，求和即得 (6)。

[分层计数](../formal/Frankl/FourthLayers.lean) · [小子集](../formal/Frankl/FourthSmallSets.lean) · [限制](../formal/Frankl/FourthRestriction.lean) · [归一化](../formal/Frankl/FourthLowerRows.lean)

## 4. 含列切面的联立界

对**任意** $S\subseteq U$，
$$
 \sum_{k\in S}(\mu_k-l)\le m-l. \tag{7}
$$
事实上 $\mu_k=[D_k\setminus G_k]-[(D\setminus\xi)_{\bar k}]$。第一项在 $R_i$ 外最多占 $l$。对剩下的行 $X\in (R_i)_k\setminus G_k$，删除 $k$ 可单射到 $R_i$。若结果不在 $\xi$，可由负项抵消。否则把 $X$ 本身计入 $R_i\setminus\xi$。最后这类行最多被计一次，因为若 $X\setminus\{k\}\in\xi$，则 $X$ 中每个其他点 $b$ 都有见证使 $X\in G_b$。可计的总质量为 $[R_i\setminus\xi]=m-l$。

特别地 $\mu_j\le m$。还有
$$
 -1/2\le\mu_j\le l+[\xi_{\bar j}]\le l+(h-d_j)/2. \tag{8}
$$
上界用到 $R_i$ 中不属于 $G_j$ 的行都在 $D_{\bar j}$ 或其补入 $j$ 的副本中，故 $u_i\le [G_j]+h-d_j$。下界由 (7) 证明中的两项质量之差得到。

对不同的 $j,k$，令 $b=[\xi_{\bar j}]$，$v=[D_{\bar j\bar k}]$。按两列的四种取值分组得
$$
 d_j+d_k=2([D_{jk}]-v)\le 1/2-2v .
$$
对 $\xi$ 中缺 $j$ 而含 $k$ 的行补入 $j$，得到 $[G_k]\ge2(b-v)$。互换两列得 $[\xi_{\bar k}]\le v+[G_j]/2$。故
$$
 \mu_k\le d_k+3v+d_j/2-3b/2-\mu_j/2 .
$$
代入 $b\ge\mu_j-l$ 和 $v$ 的上界得
$$
 2\mu_j+\mu_k\le 3/4-d_j-d_k/2+3l/2. \tag{9}
$$
[不重复计数](../formal/Frankl/FourthExcess.lean) · [单列与双列界](../formal/Frankl/FourthUpper.lean)

## 5. 补集反射给出的加强界

取 $j$ 使 $d=d_j=\max_k d_k$。令 $e=\min(d,1/2-d)$，$y=s-d$，$V_h=h(1-h)$ 以及
$$
 W=s/2+T-2V_h .
$$
每个其他方向 $d_k$ 至多为 $e$。记 $\phi$ 为给定二进有理密度时最小的归一化边界。由[二进制边界估计](density-zh.md)和[布尔导数界](prices-zh.md)有
$$
 s\ge\phi(h),\qquad s\ge d+\tfrac12(\phi(h-d)+\phi(h+d)),\qquad
 W\ge\max(0,\phi(2d)/8-d/2+d^2). \tag{10}
$$
第二式来自沿 $j$ 切开的两片，其密度分别为 $h-d,h+d$。另有 $d^2\le T\le ds$。这里还需要
$$
 \boxed{\quad 4W\ge s-3V_h+d^2.\quad} \tag{11}
$$

在均匀立方体上，把 $f=1_D$ 按符号 $2X_k-1$ 的乘积构成的标准正交基展开，系数记为 $\widehat f(S)$。Parseval 恒等式给出 $\sum_{S\ne\varnothing}\widehat f(S)^2=V_h$，一次项平方和为 $T$。逐边计算差的平方得 $s=2\sum |S|\widehat f(S)^2$。因此 $W$ 对 $b\ge3$ 次项平方和的权重为 $b-2$，且 $W\ge O-T$，其中
$$
 O=\sum_{|S|\ {\rm odd}}\widehat f(S)^2
   =\tfrac12\big(h-\mathbb E[f(X)f(U\setminus X)]\big).
$$
沿 $j$ 的两个相对切面上，一个因子递增，另一个经反射后递减。其乘积期望至多为期望之积 $(h-d)(h+d)$。这可对剩余列归纳。若两个原始递增函数在下、上两片的均值分别为 $a_0\le a_1$ 和 $b_0\le b_1$，归纳给出的上界为 $(a_0b_1+a_1b_0)/2$，比两均值之积小 $(a_1-a_0)(b_1-b_0)/4$。于是 $2O\ge V_h+d^2$，得到 (11)。Lean 中对能量的比较直接用切面归纳证明。

[补集反射](../formal/Frankl/FourthReflection.lean) · [相关性](../formal/Frankl/FourthHarris.lean) · [归一化](../formal/Frankl/FourthGeometry.lean)

## 6. 权重达到上限时的处理

反设 (3) 不成立。由 $q_k\ge1/2$ 和 $q_i\le\min(1,2h)$ 得 $s<2(1-h)$ 及 $s<4V_h$。边界函数满足 $\phi(v)=\phi(1-v)$，在 $[0,1/3]$ 上有 $\phi(v)\ge2v$，在 $[1/3,1/2]$ 上有 $\phi(v)\ge1-v$，在 $[1/6,5/6]$ 上有 $\phi(v)\ge1/2$。因此
$$
 1/4\le h\le2/3,\quad 1/2\le s,\quad 0\le N\le1/3,\quad y\ge e .
$$
若 $d\le1/3$，则 $s\ge2d$。在 $d\le1/4$ 时显然。否则 $h-d$ 和 $1-h-d$ 之和为 $1-2d\le1/2$。若二者都至多为 $1/3$，其边界函数值之和至少为 $2(1-2d)\ge2d$。若其中一个更大，仅它的边界函数值就至少为 $2d$。再用 (10) 即可。

若 $d\ge1/3$，两个自变量都至多为 $1/3$，从而 $s+d\ge1$。若 $q_j=1$，则 (3) 的左边至少为 $(s+d)/2\ge1/2\ge2h(1-h)$，故 $q_j<1$。

定义两种贡献 $A_k,U_k$。若 $q_k<1$，取
$$
 U_k=\mu_k,\qquad
 A_k=\begin{cases}
 \min(L_j,d-\mu_j)&k=j,\\
 \min(B'_k,d_k-\mu_k)&k\ne j .
 \end{cases}
$$
最大方向只需用 $L_j$。更强的 $B'_k$ 只在其余方向上使用。这样从 $[Y_j]\le1/2$ 和 $\mu_j\le m\le5/12$ 直接得到 $A_j\ge-1/2$。

若 $q_k=1$，取
$$
 (A_k,U_k)=
 \begin{cases}
 (d_k-1/2,0) & d<1/3,\\
 (d_k-3/8,-1/8) & d\ge1/3 .
 \end{cases}
$$
由 (4) 和权重下界，总有 $q_k\ge1/2+d_k-A_k-U_k$。记 $t=A_j$，$u=U_j$，$H_A=\sum d_k A_k$，$J=\sum d_k U_k$。得到
$$
 -1/2\le t\le\min(z,R),\quad -1/2\le u\le\min(m,l+(h-d)/2),\quad t+u\le d .
$$
(3) 的失败意味着
$$
 W+(1-h)(m+l+N)< H_A+J . \tag{12}
$$

逐项验证替换后仍成立的估计。

* (7) 对 $U_k$ 成立，因为达到上限时 $U_k-l\le0$。
* (5) 对 $A_k$ 成立。未达上限时用 $A_k\le L_k$，达到上限时 $A_k\le-1/6$。由 (5) 和 $z+R=1/4$，一至三个未达上限的项之和最多为 $1/6$。因此至多四项中只要有一项达到上限，总和就非正。
* 若 $d\ge1/3$，(9) 对 $U_j,U_k$ 成立。对达到上限的 $k\ne j$，只需验证 $3/4-d-d_k/2-2u+3l/2\ge-1/8$。用 $d_k\le1/2-d$，并把 $u\le h-1/4$ 与 $u\le l+(h-d)/2$ 分别乘 $1/2,3/2$ 后相加，左边至少为 $5/8+d/4-5h/4$。再用 $d,h$ 的界。
* 若 $d\ge1/3$，则 $t\le L_j$，且可在 (6) 中用 $A_k$ 替换 $B'_k$。当 $k$ 达到上限时，由 $R\le\min(1/4,h-1/4)$ 有 $A_k\le1/8-d\le(h-d)/2-R$。因此其在 (6) 括号中的贡献至多为 $-(R-t)$。未达上限的项至多有两个，由 (6) 知它们在括号中的贡献之和至多为 $R-t$。

[边界情况](../formal/Frankl/FourthBounds.lean) · [截断规则](../formal/Frankl/FourthCap.lean) · [截断后的子集界](../formal/Frankl/FourthCapSums.lean)

## 7. 十个变量的有限比较

设权重都在 $[0,e]$ 中，总和为 $b_0\in[ke,(k+1)e]$。若某个向量的任意 $k$ 项及 $k+1$ 项之和分别不超过 $C_k,C_{k+1}$，则其加权和至多为
$$
 ((k+1)e-b_0)C_k+(b_0-ke)C_{k+1}.
$$
取最大的 $k$ 项，记和为 $C$，第 $k+1$ 大的值为 $p$。所有项减去 $p$，丢掉非正项，对剩余项应用权重上界 $e$。加回常数后得到 $eC+(b_0-ke)p$。再用 $C\le C_k$、$C+p\le C_{k+1}$ 即可。若只知道 $b_0\ge ke$，用 $p\le C/k$ 可得上界 $b_0 C_k/k$。

先将 $d_j$ 降至 $e$，对超过 $l$ 的正差值使用 (7)，再把 $d_j$ 恢复。若 $d\ge1/3$，还可对其余方向用 (9) 求和。得到
$$
 J\le J_m=(d-e)u+yl+em,\qquad
 J\le J_q=du+y(3/4-d-2u+3l/2)-(T-d^2)/2\quad(d\ge1/3).
$$

当 $e\le y\le2e$、$2e\le y\le3e$、$3e\le y$ 时，分别取 $k=1,2,3$。重合的端点任取即可。令 $a=\min(z,R/(2^{k+1}-1))$。当 $k<3$ 时还令
$b=\min(z,R/(2^{k+2}-1))$，$f=(k+1)e-y$，$g=y-ke$。
将最大权重降至 $e$ 后，以总权重 $y+e$ 对 (5) 应用上述加权和估计。若 $d\ge1/3$，还可对剩下的方向以总权重 $y$ 对 (6) 应用该估计。得到
$$
 \begin{aligned}
 H_A&\le H_r=(d-e)t+
 \begin{cases}
 (k+1)fa+(k+2)gb&k<3,\\
 (y+e)a&k=3,
 \end{cases}\\
 H_A&\le H_c=dt+y((h-d)/2-t)+(R-t)
 \begin{cases}
 kf/(2^k-1)+(k+1)g/(2^{k+1}-1)&k<3,\\
 y/7&k=3
 \end{cases}
 \quad(d\ge1/3).
 \end{aligned}
$$

最后只剩下 $h,d,s,m,l,N,t,u,a,b$ 十个变量。由 (12)，每一个可用的余量
$$
 L+(1-h)(m+l+N)-H_\alpha-J_\beta
 \qquad(\alpha\in\{r,c\},\ \beta\in\{m,q\})
$$
都必须严格为负。这里 $L$ 可取
$$
 0,\quad (s-3V_h+d^2)/4,\quad s/2+d^2-2V_h,\quad
 \lambda(2d)/8-d/2+d^2 ,
$$
其中 $\lambda$ 是 $\phi$ 在相应区间上的仿射下界。在 $J_q$ 中以 $L+2V_h-s/2$ 代替 $T$。因 $L\le W$，这么做只会使 $J_q$ 增大或不变。另有 $4V_h-s$ 和 $s/2+ds-2V_h-L$ 非负。

[有理数证书](quarter.json)列出 **142 个恒等式**。先在 $d=1/4,1/3$ 处分区，再按 $k$ 的三个值分组。最后一组在 $s=3/4$ 处再分一次。每个内部节点取 $h,d,h-d,h+d$ 之一与某个有理数比较，两边均含等号。每个叶节点给出如下多项式恒等式，各项系数均为正整数。
$$
 \sum a_i\,\text{margin}_i-\sum b_j P_j P'_j-\sum c_k Q_k=C,\qquad C\ge0 .
$$
其中 $\text{margin}_i$ 是上述必须严格为负的余量，$P_j,P'_j$ 是前述各界以及 $h,h-d,h+d$ 处边界函数仿射下界给出的非负一次式，$Q_k$ 是前述非负二次式。每个恒等式要么有余量项，要么 $C>0$，因此都与反设矛盾。142 个常数中有 29 个为零，17 个没有余量项的叶节点常数全为正。

[核验程序](check_quarter.py)用边界直线的交点恢复每个闭多边形上的极值。每步先反射至 $v\le1/2$，再用 $\phi(v)=v+\phi(2v)/2$，共八步，最后用下界 $\min(2v,1-v)$。所得分段仿射函数的折点都落在步长 $1/1536$ 的网格上。对每条直线核查区间内的全部网格点和两个端点即可。程序精确比较多项式各项系数，无须优化器。

Lean 单独推导了各个不等式，验证分区及恒等式并证明 (3)，不读取任何外部算术表。

[排序](../formal/Frankl/FourthSorting.lean) · [常规界](../formal/Frankl/FourthRegular.lean) · [附加界](../formal/Frankl/FourthExtra.lean) · [不等式表](../formal/Frankl/FourthMargins.lean) · [十组区域](../formal/Frankl/FourthZones.lean) · [计数条件](../formal/Frankl/FourthFrame.lean)

## 8. 严格多数与自由列

设 $H$ 的标记列都至多出现一半。若 $\rho_V(H)\ge1/4$，则必含空行。否则补上空行后密度严格超过 $1/4$，各列出现次数不变，与 (1) 矛盾。

删去所有被内部单元素行和两元素行覆盖的列，记剩余列集为 $W$。由[短行删除引理](atoms-zh.md)，从任意行中删除这样的短行仍得族中的行，因此 $W$ 上的内部密度至少等于原密度。每个落在 $W$ 中的行至多对应 $2^{n-|W|}$ 个原始内部行。若原密度落在 $(1/4,1/2)$，则 $|W|\ge3$。事实上，若删完后没有非空行，原内部族恰由互不相交的单元素块和两元素块任意取并得到，大小为二的幂。若留下了非空行，其大小至少为三。

在 $W$ 上应用第 1 节的论证，得到一个有单面证书且内部非空行大小都至少为三的标记集。由[极小行的严格界](atoms-zh.md)，差值的加权和严格为正，产生矛盾。同理，在取等号且没有短行时，标记数也不能达到七。对于密度至少为 $1/2$ 的情形，已有的[分类定理](equality-zh.md)给出密度只能是 $1/2$ 或 $1$。

具体地，令 $F=\{i\in V:\{i\}\in H\}$。对每个 $X\in H$ 和 $Y\subseteq F$ 都有 $(X\setminus F)\cup Y\in H$。密度严格超过 $1/4$ 时，剩余标记集 $V\setminus F$ 或者为空，或者只有一个未在内部行中出现的标记，或者有两个组成一对的标记。内部行是 $F$ 的全部子集，最后一种情形还可任选是否同时补入这一对。

当密度恰为 $1/4$ 时，先只删去 $F$。若剩余列中有两元素行，再删去这一对。由于空行上方缺了两个单元素行，内部密度严格增加。按前述分类，至多再剩两个标记。若没有两元素行，由无短行的情形知至多剩六列。定理 2 得证。取两对互不相交的列及其全部并，即可使密度等于 $1/4$ 且所有列恰好一半。

[密度间隔](../formal/Frankl/FourthEquality.lean) · [删除一对](../formal/Frankl/FourthFree.lean) · [核验范围](verification.md#quarter-threshold)
