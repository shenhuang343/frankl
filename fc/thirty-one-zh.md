# 内部密度达到 31/128 时的完备性与四分之一以下的空档

**AI 研究稿，未经独立人工同行评审。** [English](thirty-one.md) · [完备性](../formal/Frankl/ThirtyOneDensity.lean) · [密度空档](../formal/Frankl/ThirtyOneGap.lean) · [精确检查](check_thirty_one.py) · [验证范围](verification.md#density-at-31128)

选定 $n$ 个标记列组成 $V$，每行是一个有限集合。对有限族 $B$ 记
$$
 \rho_V(B)=\frac{|B\cap 2^V|}{2^n},\qquad
 B_i=\{X\in B:i\in X\},\qquad B_{\bar i}=B\setminus B_i .
$$
记 $\langle P\rangle$ 为指定族 $P$ 各子族的并所组成的集合，含空并，重复的并只计一次。凡涉及外部列的行，均不计入 $\rho_V$ 的分子。

**定理 1。** 若 $n\ge5$ 且 $\rho_V(\langle P\rangle)\ge31/128$，则每个包含 $P$ 的有限并封闭族 $H$ 都满足
$$
 \boxed{\ \exists i\in V,\qquad 2|H_i|\ge |H\cup\{\varnothing\}| .\ } \tag{1}
$$
这说明 $P$ 在标记列上 Frankl 完备，允许任意多个外部列。若 $\varnothing\notin H$ 就有严格多数。九列的充分数量由[128](endpoint-zh.md)降到 **124**，十列由 256 降到 248。这些数字是充分上界。[七列枚举](seven-density-zh.md)在它所处理的维数上给出更小的数值。

**定理 2。** 设 $H$ 是有限并封闭族，$n\ge2$，每个标记列都至多出现在一半行中，则
$$
 \boxed{\ \rho_V(H)\in [0,31/128)\ \cup\ \{1/4,1/2,1\}. \ } \tag{2}
$$
因而半开区间 $[31/128,1/4)$ 会强制出现**严格多数**。在没有严格多数且密度至少为 $31/128$ 时，除至多四列外，其余标记列均可自由变化，余下的列只有[四类结构](endpoint-zh.md)。特别地，当 $n\ge5$ 且没有标记列的单元素行时，这个密度就能保证严格多数。式 (2) 用的是 $H$ 本身的密度。仅给定指定行时，扩张可以是每列恰占一半的整个立方体。

两个定理都没有解决一般的并封闭集猜想。本证明使用此前的[四分之一证明](quarter-zh.md)及其中的边界估计和[端点证明](endpoint-zh.md)，不依赖熵估计。

## 1. 选取行和权重

先在 $\rho_V(P)\ge31/128$ 下证完备性。若某个至少两列的子集上密度超过 $1/4$，可在其上用四分之一定理。否则在至少五列、密度至少 $31/128$ 的子集中选列数最少的一个，仍称 $V$。若 $n=5,6$，取整后分别至少有 $8,16$ 行，已由端点定理覆盖。若 $n\ge7$，任取 $B\subseteq P\cap 2^V$，使它恰有 $31\cdot 2^{n-7}$ 行。于是
$$
 \rho_V(B)=31/128,\quad
 \rho_{V\setminus\{i\}}(B)\le31/128,\quad
 \rho_W(B)\le1/4\quad(2\le |W|<n,\ W\subset V). \tag{3}
$$
只需在至多删除五列时用到 (3)。选出的子族无须并封闭。令 $M=2^{n-1}$，定义
$$
 \Gamma_i=\{Y\subseteq V:\exists X\in B_i,\ X\subseteq Y\},
 \quad x_i=|B_i|/M,\qquad u_i=|\Gamma_i|/M.
$$
删除一列的界给出 $u_i\ge x_i\ge31/128$。取权重
$$
 q_i=\min\left(\frac{23}{24},\ \frac{7x_i+17u_i}{12}+\frac1{48}\right).
$$
因而 $1/2\le q_i\le23/24$。向上闭包比原始出现次数得到更大的系数，从而产生第 4 节的两项额外收益。

固定 $i\in V$，令 $U=V\setminus\{i\}$。在 $B_i,\Gamma_i$ 的每行中去掉 $i$ 得到 $\xi,R_i$。记 $\eta=B_{\bar i}$，在 $U$ 上记 $[C]=|C|/M$。取任意包含 $R_i$ 的向上封闭族 $D\subseteq 2^U$，记
$$
 h=[D],\qquad d_k=[D_k]-[D_{\bar k}],\qquad
 s=\sum_{k\in U} d_k,\qquad T=\sum_{k\in U}d_k^2 .
$$
完备性可由[单截面测试](proof-zh.md)推出。与[四分之一证明第 1 节](quarter-zh.md)一样，将测试族逐行取补后再取族的补集，恰得到这样的 $D$，且各列不平衡度不变。所需证明的是
$$
 \sum_{k\in U} d_kq_k\ge q_i(1-h). \tag{4}
$$
证明后对 $H\cup\{\varnothing\}$ 中的 $\langle P\rangle$ 应用完备性即得 (1)。

[选取](../formal/Frankl/ThirtyOneSample.lean) · [截面](../formal/Frankl/ThirtyOneFaces.lean) · [测试](../formal/Frankl/ThirtyOneTest.lean)

## 2. 第二大方向与反射

取 $d=d_j=\max_{k\in U} d_k$，令 $e=\max_{k\ne j} d_k$，记
$$
 y=s-d,\quad v=h-d,\quad w=h+d,\quad V_h=h(1-h),\quad W=s/2+T-2V_h.
$$
两列联合计数给出 $d+d_k\le1/2$，其中 $k\ne j$。特别地
$$
 0\le e\le \min(d,1/2-d),\qquad e\le y,\qquad
 d^2+e^2\le T\le d^2+ey. \tag{5}
$$
此处下界和下一个估计都要用到**实际达到** $e$ 的列。$\phi$ 表示最小边界边数除以立方体大小，见[二进制边界函数](density-zh.md)。按 $j$ 分成两个截面，密度为 $v,w$，边界为 $s_0,s_1$，不平衡度平方和为 $T_0,T_1$。有 $0\le v\le w\le1$，$s_0\ge\phi(v)$，$s_1\ge\phi(w)$，且
$$
 s\ge\phi(h),\qquad s_0+s_1=2y,\qquad
 W\ge\phi(2d)/8-d/2+d^2,\qquad
 4W\ge s-3V_h+d^2 . \tag{6}
$$
这些是[四分之一证明](quarter-zh.md)的 (10) 和 (11)。这里加强最后一个估计。令 $r=\max(h,1-h)-d$，则
$$
 \boxed{4W\ge s-3V_h+d^2+e^2-(r-e)^2.} \tag{7}
$$
同时固定 $j$ 和达到 $e$ 的列。以独立均匀符号 $a,b\in\{-1,1\}$ 表示这两位，指示函数 $f=1_D$ 的四个条件均值写成 $h+ad+be+abc$。在 $(-1,-1)$ 和 $(1,1)$ 上分别得 $d+e-h\le c\le1-h-d-e$，故 $|c|\le r-e$。在每对相反截面上，原指示函数对剩余坐标递增，反射后的指示函数递减。由 Harris 不等式
$$
 \mathbb E f(X)f(U\setminus X)\le h^2-d^2-e^2+c^2.
$$
在由各位符号乘积构成的正交归一基中，记奇数层系数平方和为 $O$。则 $2O=h-\mathbb E f(X)f(U\setminus X)$。第一层的系数平方和为 $T$，第 $k\ge3$ 层在 $W$ 中的权重为 $k-2$，故 $W\ge O-T$。代入 $T=W-s/2+2V_h$ 即得 (7)。

还可得到
$$
 W\ge\frac{s+d}4-V_h,\qquad
 W\ge\frac s2-\frac54 V_h+\frac{d^2}4-\frac{3y}{20}-\frac{y^2}{30}. \tag{8}
$$
每个剩余方向的不平衡度是两个非负截面不平衡度的均值，因而 $T\ge d^2+(T_0+T_1)/4$。对方差为 $V'$、边界为 $s'$、平方和为 $T'$ 的截面，可用 $T'\ge2V'-s'/2$，也可用
$$
 T'\ge 3V'/2-3s'/10-(s')^2/30 .
$$
后式来自最大截面不平衡度 $\beta$ 处的反射不等式 $5V'+\beta^2\le s'+4T'$，再用 $T'\le\beta s'$ 配方。结合 $V_v+V_w=2(V_h-d^2)$ 和 $s_0^2+s_1^2\le4y^2$ 即得 (8)。

中心附近还有一条有用的加强。若 $11/24\le w\le13/24$，则
$$
 s_1\ge\min(5/8,3/2-4d). \tag{9}
$$
令 $\beta$ 为该上截面的最大不平衡度，则 $\beta\le2d$。若 $\beta\le1/4$，用 $4w(1-w)\le s_1+2T_1\le(1+2\beta)s_1$。若 $1/4\le\beta\le3/8$，再切一次并反射后用到的密度 $w-\beta$ 和 $1-w-\beta$ 都至多 $1/3$，由 $\phi(x)\ge2x$ 得 $s_1\ge1-\beta$。若 $\beta\ge3/8$，两者均至多 $1/6$，由 $\phi(x)\ge3x$ 得 $s_1\ge3/2-2\beta$。

[反射](../formal/Frankl/ThirtyOneHarris.lean) · [平方和](../formal/Frankl/ThirtyOneEnergy.lean) · [中心估计](../formal/Frankl/ThirtyOneCenter.lean) · [第二大方向](../formal/Frankl/ThirtyOneShape.lean)

## 3. 下截面的两次计数

沿用第 1 节的记号，令
$$
 m=h-x_i,\quad l=h-u_i,\quad z=[\eta]=31/64-h+m,\quad R=1/4-z,\quad
 N=\max(0,2h-15/16-(7m+17l)/12).
$$
则 $0\le l\le m\le h-31/128$，$0\le z\le31/128$ 且 $q_i=2h+1/48-(7m+17l)/12-N$。对 $k\in U$ 记
$$
 Y_k=\{X\subseteq U:\exists Z\in\eta_k,\ Z\subseteq X\},
 \qquad G_k=\{X\in D:X\cup\{i\}\in\Gamma_k\},
$$
$$
 L_k=z-[\eta_k]-[Y_k],\quad
 B'_k=z-\tfrac7{12}[\eta_k]-\tfrac{17}{12}([Y_k]+[Y_k\setminus D]),
 \quad \mu_k=d_k+[\xi_{\bar k}]-[G_k].
$$
因为 $\eta_k\subseteq Y_k$，下截面贡献满足 $B'_k\le L_k\le z$。对 $S\subseteq U$、$1\le p=|S|\le4$，[四分之一证明第 3 节](quarter-zh.md)的分层论证给出
$$
 (2^p-1)\sum_{k\in S} L_k\le pR. \tag{10}
$$
具体地，$a_b$ 为 $\eta$ 中恰命中 $S$ 内 $b$ 列的行数除以 $M$，$c_b$ 则把各 $Y_k$ 中相同行型的数量对 $k\in S$ 求和后除以 $M$。有 $ba_b\le c_b$。对 $1\le b<p$，插入一个遗漏列得 $(p-b)c_b\le b c_{b+1}$，因为逆操作不能删去 $k$，故至多有 $b$ 个原像。这些不等式给出
$$
 p2^p\sum_{b=1}^p a_b\le(2^p-1)\sum_{b=1}^p(ba_b+c_b).
$$
[四个大小均可直接验证](../formal/Frankl/FourthSmallSets.lean)。删除 $\{i\}\cup S$ 得 $2^pa_0\le1/4$，代入即得 (10)。

**两列联合估计。** 当 $S=\{j,k\}$ 时，每个仅命中一列的行至多属于 $Y_j,Y_k$ 中的一个。在 $D$ 中这些行的质量至多为 $[D_{\bar j}]+[D_{\bar k}]=h-(d+d_k)/2$。故
$$
 [Y_j\setminus D]+[Y_k\setminus D]\ge c_1-h+(d+d_k)/2 .
$$
由 $c_2\ge c_1\ge a_1$ 和 $c_2\ge2a_2$，按 $a_1\ge2a_2$ 是否成立分两种情形，得
$$
 7(a_1+2a_2)+17(2c_1+c_2)\ge\tfrac{130}3(a_1+a_2).
$$
由于 $a_1+a_2\ge z-1/16$，有
$$
 B'_j+B'_k\le P_2(d_k),\qquad
 P_2(b)=-29z/18+65/288+17(h-(d+b)/2)/12 . \tag{11}
$$

**删去最大方向。** 给定 $t\le L_j$，令
$$
 \alpha=[\eta_{\bar j}],\quad b'_k=[\eta_{\bar j k}],\quad
 y'_k=[(Y_k)_{\bar j}],\quad L'_k=\alpha-b'_k-y'_k \quad(k\ne j).
$$
于是 $2\alpha\ge z+t$，$b'_k\le y'_k$。由 $Y_j$ 向上封闭，$\eta_j$ 中不含 $k$ 的部分至多为 $[Y_j]/2$。因此
$$
 [\eta_k]\ge b'_k+z-\alpha-[Y_j]/2\ge b'_k+z-3\alpha/2+t/2.
$$
另有 $[Y_k]\ge2y'_k$ 及 $[Y_k\setminus D]\ge\max(0,y'_k-v/2)$。代入 $B'_k$ 得两组界
$$
 B'_k\le b+2cL'_k,\qquad
 (b,c)\in\left\{\left(-17t/24,41/48\right),
 \left(17(2v-z-3t)/48,29/24\right)\right\}. \tag{12}
$$
实际上，乘以 12 后，第一式左边减右边至多为 $5(z+t-2\alpha)+27(b'_k-y'_k)/2$，第二式至多为 $37(z+t-2\alpha)/4+22(b'_k-y'_k)$。在更小的立方体中重复分层论证，仍除以 $M$。对 $S\subseteq U\setminus\{j\}$、$1\le p=|S|\le3$，删除 $\{i,j\}\cup S$ 后，$L'$ 对应的 (10) 右端为 $p(1/8-\alpha)$。所以
$$
 (2^p-1)\sum_{k\in S}(B'_k-b)\le p c(R-t). \tag{13}
$$

[两列计数](../formal/Frankl/ThirtyOneLayers.lean) · [删列](../formal/Frankl/ThirtyOneRestrict.lean)

## 4. 上截面与额外收益

[四分之一论证第 4 节](quarter-zh.md)中，上截面的估计只用到 $\xi\subseteq R_i\subseteq D$、$G_k$ 的向上封闭性，以及 $X\in R_i\setminus G_k$ 蕴含 $X\setminus\{k\}\in R_i$。最后一点成立是因为见证这个 $X$ 的 $B_i$ 中的行一定不含 $k$。记 $\beta=[\xi_{\bar j}]$，则有
$$
 \sum_{k\in S}(\mu_k-l)\le m-l\quad(S\subseteq U),\qquad
 -1/2\le\mu_j\le l+\beta\le l+v/2 . \tag{14}
$$
求和时，写成 $\mu_k=[D_k\setminus G_k]-[(D\setminus\xi)_{\bar k}]$。在 $R_i$ 外的行至多花去 $l$。对余下正项的行删去 $k$，除非结果在 $\xi$ 中，否则可由负项抵消。例外时原行属于 $R_i\setminus\xi$，且另一方向不能再对其计费。该部分总量为 $m-l$。

对 $k\ne j$，记 $\lambda=[D_{\bar j\bar k}]$。有 $d+d_k\le1/2-2\lambda$。给 $\xi$ 中含 $k$ 不含 $j$ 的行加上 $j$ 得 $[G_k]\ge2(\beta-\lambda)$，交换两列得 $[\xi_{\bar k}]\le\lambda+[G_j]/2$。于是
$$
 \mu_k\le3/4-d-d_k/2-3\beta/2-\mu_j/2. \tag{15}
$$
令 $\Delta_k=[G_k]-[\xi_k]\ge0$。因 $\Delta_j=m-v-\mu_j+2\beta$，得
$$
 \beta\ge\max(\mu_j-l,(v-m+\mu_j)/2),\qquad
 \Delta_j\ge\max(0,m-v+\mu_j-2l,m-v-\mu_j). \tag{16}
$$
对 $u_k$，在下截面计入 $Y_k$，在上截面计入不相交的 $Y_k\setminus D,G_k$。计入 $x_k$ 的恰为 $\eta_k$ 和由 $\xi_k$ 抬起的行。因此当 $q_k<23/24$ 时
$$
 q_k\ge 1/2+1/192+d_k-B'_k-\mu_k+5\Delta_k/12. \tag{17}
$$
这里 $31/64+1/48=1/2+1/192$。最后一项可以舍去，在 $j$ 处也可保留 (16) 中任一额外收益。

[上截面](../formal/Frankl/ThirtyOneUpper.lean) · [计数推得权重](../formal/Frankl/ThirtyOneCounts.lean)

## 5. 权重达到上限的情形

设 (4) 失败。由 $q_k\ge1/2$ 得
$$
 s/2<q_i(1-h),\qquad y/2+dq_j<q_i(1-h).
$$
有 $31/128\le h\le2/3$，因为当 $h>2/3$ 时 $s\ge2(1-h)$，与第一式矛盾。边界函数因而给出 $s\ge1/2$，另有 $N\le19/48$。当 $d\le5/16$ 时，[原来对 $d\le1/3$ 的截面论证](../formal/Frankl/FourthBounds.lean)给出 $s\ge2d$。

若 $q_j=23/24$，则 $d<3/8$。否则令 $\lambda=1-w$，有 $v+\lambda\le1/4$。若 $\lambda\le1/12$，由 $\phi(\lambda)\ge4\lambda$ 得 $y/2+dq_j\ge\lambda+23d/24\ge q_i(1-h)$。否则倍增公式给出 $\phi(\lambda)\ge\lambda+1/4$，且 $v\le1/6$ 给出 $\phi(v)\ge3v$。此时有正差值
$$
 \frac{23d}{24}+\frac{3v+\lambda+1/4}{4}
   -(2h+1/48)(1-h)
 =\frac{(1-2h-23/96)^2}{2}+\frac{v}{24}+\frac{47}{18432}.
$$
两种情形均与 (4) 不成立的假设矛盾。

现在选取贡献 $A_k,U_k$。当 $q_k<23/24$ 时，先取 $(B'_k,\mu_k)$。当 $q_k=23/24$ 时，令
$$
 U_k=\begin{cases}
 0 & k=j\ \text{or}\ d<5/16,\\
 \min(0,1/2-d/2-3v/4-m/2)&\text{otherwise},
 \end{cases}\qquad A_k=d_k-29/64-U_k.
$$
最后将 $A_j$ 换成 $\max(A_j,-17/96)$，记 $t=A_j$，$u=U_j$。在 (17) 中换用 $A_k,U_k$ 并舍去额外收益后仍成立，因为 $1/2+1/192+29/64=23/24$。若 $t\ge-1/32$，则 $q_j<23/24$，$t=B'_j$，$u=\mu_j$，因而仍可在此使用 (16) 的收益。

对达到上限的 $k\ne j$，有
$$
 A_k\le-1/8,\qquad A_k\le-13/64\quad\text{or}\quad v\ge31/320. \tag{18}
$$
当 $U_k=0$ 时用 $d_k\le1/4$。若 $U_k<0$，则 $d\ge5/16$，$d_k\le1/2-d$，$U_k\ge1/2+d/4-5h/4+31/256$。结合 $h\le2/3$ 即得第一个界。将 $h=v+d$ 和 $d\le1/2$ 代入得到关于 $v$ 的界。

**保留 (10)。** 每个 $A_k$ 满足 $A_k\le L_k$ 或 $A_k\le-5/64$。这里的统一常数取决于最大方向，因为在 $d<3/8$ 时它可取 $d-29/64$。特别地 $A_k\le z$。若 $R\ge15/64$，则 $z\le R/15$ 已足够。否则 $-5/64\le-R/3$。一般地，对于 $C\ge0$，子集和估计
$$
 \sum_{k\in S} f_k\le \frac{pC}{2^p-1},\qquad p=|S|\in\{1,\ldots,p_0\},\qquad p_0\le4 \tag{19}
$$
在将各项减小或换成不超过 $-C/3$ 的数后仍成立。按大小归纳，删去被替换的一项即可。$p=1$ 时显然，而在 $p=2,3,4$ 处 $p/(2^p-1)$ 每步降幅均至多 $1/3$。故 $A_k$ 满足 (10)，且 $-17/96\le t\le\min(z,R)$。

**保留 (11)。** 对 $k\ne j$，仍有 $t+A_k\le P_2(d_k)$。注意右端等于
$$
 -17/96+29R/18+17(h-(d+d_k)/2)/12.
$$
若 $k$ 达到上限，由 (18) 得 $A_k\le-17/96+17v/12$，并且 $t\le R$。若 $k$ 未达上限且 $t=B'_j$，直接使用 (11)。若 $t=-17/96$，用 $A_k\le R$。余下情形 $t=d-29/64$，用 $A_k\le R$ 和 $h-(d+d_k)/2\ge\max(0,d-1/4)$。

**保留 (13)。** 若 $t\le L_j$，取 $C=c(R-t)$ 应用 (19)。对达到上限的 $k\ne j$，只要验证 $A_k\le b-c(R-t)/3$。在 (12) 的两组取值下，右端分别至少为
$$
 -17/192,\qquad -17/96+17v/24 .
$$
两个下界均可代入 $t=\min(z,R)$ 再用 $z+R=1/4$ 得到。由 (18) 即可。若 $t>L_j$，则 $t\le-5/64$。这时直接代入可得 $R\le c(R-t)+b$ 及 $R\le c(R-t)+7b$，因而 $A_k$ 的 (10) 已蕴含其 (13)。

**上截面。** 在 (14) 的求和中，达到上限的列贡献非正。对未达上限的列使用 (14)，即得 $U_k$ 的求和界。另外 $-1/2\le u\le\min(m,l+v/2)$。若 $d\ge5/16$ 且 $t\ge-1/32$，则由 (15) 和 (16) 得
$$
 U_k\le 3/4-d-d_k/2-u/2-3B/2,\qquad B\in\{u-l,(v-m+u)/2\},\qquad k\ne j. \tag{20}
$$
若 $k$ 达到上限，由 $d_k\le1/2-d$ 和 $u$ 的两个上界得上式两个右端都至少为 $1/2-d/2-3v/4-m/2$，这正是对 $A_k,U_k$ 进行上述分配的原因。

[排除大方向截断](../formal/Frankl/ThirtyOneRange.lean) · [分配](../formal/Frankl/ThirtyOneAssign.lean) · [替换](../formal/Frankl/ThirtyOneReplacement.lean) · [子集与两列估计](../formal/Frankl/ThirtyOneRegular.lean) · [平移后的界](../formal/Frankl/ThirtyOneShift.lean) · [上截面](../formal/Frankl/ThirtyOneCharges.lean)

## 6. 求和与证书

记 $H_0=\sum_{k\in U}d_k A_k$ 及 $J=\sum_{k\in U}d_k U_k$。可取 $g=0$，若 $t\ge-1/32$，还可取 $g=5(m-v+u-2l)/12$ 或 $g=5(m-v-u)/12$。假设 (4) 失败，仅在 $j$ 处使用 (17)，或在所有列处使用 (17)，分别得
$$
 \begin{aligned}
 s/2+d(d+1/192-t-u+g)&<q_i(1-h),\\
 W+(1-h)(2h-q_i)+s/192+dg&<H_0+J .
 \end{aligned} \tag{21}
$$
以下列出右端采用的上界。由 (14) 得
$$
 J\le (d-e)u+yl+em.
$$
先在 $j$ 上留出 $d-e$，剩余权重总量 $y+e$ 的基准取 $l$。各权重至多为 $e$，由 (14) 对正超额之和的界，额外部分至多为 $e(m-l)$。在 (20) 的条件下还有
$$
 J\le du+y(3/4-d-u/2-3B/2)-(T-d^2)/2 .
$$
下截面有 $H_0\le dt+y\min(z,R)$。当 $d\le5/16$ 时，由 (11) 得
$$
 H_0\le dt+e(P_2(e)-t)+(y-e)R,\qquad
 H_0\le dt+y(P_2(0)-t)-17(T-d^2)/24 .
$$
第一式对实际达到 $e$ 的一列用两列界，第二式对除 $j$ 外的所有列求和。凡是减去 $T-d^2$ 的正倍数时，可把 $T=W+2V_h-s/2$ 中的 $W$ 换成下界。

**子集界的加权形式。** 选 $p=1,2$ 使 $pe\le y\le(p+1)e$，或当 $y\ge3e$ 时选 $p=3$。这些情形也覆盖 $e=0$。令
$$
 a_p=\min\{z,R/(2^{p+1}-1)\},\qquad
 E_0(b)=(d-b)t+(y+b)a_p .
$$
有 $H_0\le E_0(y/p)$。当 $p=3$ 时还用 $H_0\le E_0(e)$，若另有 $d\le1/8$，还用 $H_0\le E_0(d)$。事实上，将 $j$ 的权重改为 $b\ge e$，其中 $pb\le y$。这时各权重至多为 $b$，总量 $y+b\ge(p+1)b$，而由 (10)，$A$ 的任意 $p+1$ 项均值至多 $a_p$，所以加权均值也至多 $a_p$。验证时减去第 $p+2$ 大项，对正差值统一乘权重上界 $b$ 即可。把原权重还原得到 $E_0(b)$，即使 $b>d$ 也成立。上述可取 $b=d$ 的情形中，$3d\le y$ 由 $s\ge1/2$ 得到。

若 $p<3$，令 $F=(p+1)e-y$ 及 $G=y-pe$。把 $j$ 的权重改成 $e$ 后，总权重介于 $(p+1)e$ 和 $(p+2)e$ 之间。先给最大的 $p+1$ 项分配满额权重，再给下一项分配余额，得
$$
 H_0\le (d-e)t+(p+1)Fa_p+(p+2)Ga_{p+1}.
$$
最后，对 (12) 的每组 $(b,c)$，在剩余方向上用 (13)，得
$$
 H_0\le dt+yb+c K(R-t),\quad
 K=\frac{y}{2^p-1}\quad\text{or, if } p<3,\quad
 K=\frac{pF}{2^p-1}+\frac{(p+1)G}{2^{p+1}-1}.
$$
这仍是以上两种排序论证，应用对象改为 $k\ne j$ 上的 $A_k-b$。

[加权](../formal/Frankl/ThirtyOneWeighted.lean) · [严格不等式](../formal/Frankl/ThirtyOneMargin.lean) · [两列界](../formal/Frankl/ThirtyOneHeads.lean) · [改变权重](../formal/Frankl/ThirtyOneSteps.lean) · [均值](../formal/Frankl/ThirtyOneAverage.lean)

**有限核验。** 对 (21) 的每个左端减右端，代入 $W$ 的下界和 $H_0,J$ 的上界，得到一个必须严格为负的多项式。将这些多项式记为 $M_i$，将可用的非负表达式记为 $S_j$，其中包括两个非负仿射式之积。在每个区域，[证书](thirty-one.json)给出一个恒等式
$$
 \sum_i \alpha_i M_i-\sum_j\beta_j S_j=c_0,\qquad
 \alpha_i,\beta_j,c_0\ge0,\qquad c_0+\sum_i\alpha_i>0. \tag{22}
$$
这与测试失败矛盾，即使 $c_0=0$ 也是如此。若某区域未使用 $M_i$，则恒等式直接排除该区域。Lean 中的[公共不等式](../formal/Frankl/ThirtyOneData.lean)和[分区合并](../formal/Frankl/ThirtyOneZones.lean)实现了上述论证。

按 $1/4,5/16$ 把 $d$ 分成三个区间。在各区间内取 $p$ 的三种情形，两者都在最后一档时再按 $s=3/4$ 分开。继续在 $h,d,v,w$ 上划分，部分区域还按 $t=-1/32$ 划分。每次划分均保留两边的端点。最终的区域数量为

| $d$ | $p=1$ | $p=2$ | $p=3$ |
|---|---|---|---|
| $[0,1/4]$ | 36 | 59 | 65 |
| $[1/4,5/16]$ | 12 | 16 | 9 |
| $[5/16,1/2]$ | 20 | 46 | $30+1$ |

[另写的 Python 检查程序](check_thirty_one.py)通过边界直线的两两交点恢复闭多边形上的全部极值。对 $x\le1/2$ 的递推式 $\phi(x)=x+\phi(2x)/2$ 做八次带反射的倍增，最后反射后用 $\min(2x,1-x)$ 作下界。所得分段仿射下界的折点均在步长 $1/1536$ 的网格上，故检查每个区间的端点和其间所有网格点即足够。多项式比较均为精确运算。[输出](check_thirty_one.txt)记录了 **62** 条直线、**294** 个恒等式和 **8,440** 个正系数，其中六个常数项为零，27 个区域被直接排除。至此 (4) 得证。

## 7. 严格多数与密度空档

设 $H$ 的每个标记列都至多出现在一半行中，且 $\rho_V(H)\ge31/128$。删除所有以单元素行出现的标记列。由[单元素乘积分解](../formal/Frankl/QuarterProduct.lean)，它们形成自由因子，密度不变。若余下的列至多有六个，取整即得密度至少为 $1/4$。

若余下至少七列，选列数最少的子集 $W$，使其至少五列且密度至少为 $31/128$。其中没有单元素行。由取整和[残余至多四列的结论](../formal/Frankl/SharpQuarter.lean)，五列和六列均不可能，故 $|W|\ge7$。若有大小为一或二的行 $X\subseteq W$，由[小行删除引理](../formal/Frankl/ShortRows.lean)，从 $H$ 每行中删掉 $X$ 后结果仍属于 $H$。每个像至多有 $2^{|X|}$ 个原像，从而在 $W\setminus X$ 上仍满足密度下界，与最小性矛盾。故 $W$ 上所有非空内部行的大小至少为三。

根据[无小行时的严格多数结论](../formal/Frankl/FourthEquality.lean)，这些标记列中任意至少两列的子集上，密度都不能超过 $1/4$。因此可以在 $W$ 上选取满足 (3) 的子族。它的正权重由 (4) 通过全部截面测试。空行必在族中，否则 (1) 已是严格不等式。此时[原子余量引理](../formal/Frankl/StrictAtoms.lean)给出，对每个 $i\in W$ 都有
$$
 \sum_{k\in W}q_k(2|H_k|-|H|)\ge 6q_i/7>0.
$$
但左边依假设非正。这个矛盾证明了密度必须跳至至少 $1/4$。接着由[四分之一处的分类](endpoint-zh.md)得到 (2) 和所述结构。

[删除和自由因子](../formal/Frankl/ThirtyOneClean.lean) · [严格性](../formal/Frankl/ThirtyOneConsequences.lean) · [最终结论](../formal/Frankl/ThirtyOneGap.lean)
