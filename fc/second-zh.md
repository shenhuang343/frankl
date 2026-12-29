# 线性集合族平均度阈值的第二次取整修正

**AI 研究稿，未经独立人工同行评审。** [English](second.md) · [第一次修正](integer-zh.md) · [Lean 充分界](../formal/Frankl/SecondBound.lean) · [核验范围](verification.md#second-correction)

[四、五、六、八元的新界](quad-zh.md)另有更紧的有理数区间和三组逐点核验的实例。

当 $k\ge7$ 且 $\binom{k}{2}\mid2^{k-1}-1$ 时，已有[精确阈值](central-zh.md)，包括 $k=7,19,43$。

有限非空集合族中，两条不同的边至多交于一点，称为线性族。若每个含有所有这些边的有限并封闭族中，总有一个原点至少出现一半，称指定的边是 Frankl 完备的，简记为 FC。扩张允许使用新点。记 $\tau_k$ 为所有不完备线性 $k$ 元族在其支撑上的平均度上确界。不完备的见证中仍可能有新点至少出现一半。

## 1. 结论

取 $k\ge5$。沿用[上一版的记号](integer-zh.md)，令
$$
 r=k-1,\quad D=2^r-1=ra+h,\quad 0<h<r,\quad b=r-h,\quad d=a+1.
$$
取 $kz^2+Dz=ad$ 的正根，记
$$
 x=a+z,\quad p_*=\frac{hx}{rx+b},\quad U=a+p_*,\qquad
 K=rx^2-h(h+1)/k+D+2bz .
$$
对 $s\in\{0,1\}$ 令
$$
 j_s=a+s,\quad \ell_0=hz,\quad \ell_1=d-bz,\quad f_s=\{\ell_s\},\quad
 v_s=f_s(1-f_s),\quad V=(1-p_*)v_0+p_*v_1 .
$$
花括号表示小数部分。有 $a<kz<d$ 和 $0<V\le1/4$。平均度达到 $U$ 足以保证完备。[第一次修正](integer-zh.md)给出 $U-\tau_k\sim V/(DK)$。

**定理 1。** 当 $k\to\infty$ 时一致地有
$$
 U-\tau_k=\frac{V}{D K}\left(\frac{k}{k+1}+O(2^{-k})\right). \tag{1}
$$
保留 $k/(k+1)$ 后的绝对误差为 $O(k/16^k)$。即使 $V$ 趋于零，(1) 中的相对误差仍然成立。

还可以给出更精确的充分界 $T(F)$。取 $F_0=D+D/k$ 和 $F_0\le F\le D+a$。定义
$$
 \beta_s=1-2f_s,\qquad \gamma=\beta_1-\beta_0,\qquad H_s=2F-D-j_s+\gamma,
$$
$$
 B_s=\frac{H_s\beta_s+\beta_0 j_s+\gamma\ell_s}{F^2},\qquad
 A_s=\frac{H_sv_s}{F^2}-B_s\ell_s,\qquad
 W=bB_0+(h+1)B_1+\frac{v_1-v_0}{F^2},
$$
$$
 C=A_1-A_0+(d-h/k)W+\frac{v_0}{kF^2},\qquad
 m_*=\frac{a+p_*}{k},\qquad q_*=dp_*-hm_* ,
$$
$$
 P=\frac{(1-p_*)H_0v_0+p_*H_1v_1+(m_*-q_*)v_0+q_*v_1}{F^2},
 \qquad T(F)=U-\frac{P}{K+C}. \tag{2}
$$
本稿的 $A_s,B_s,W,C$ 替代第一次修正中的相应系数。

**定理 2。** 对每个 $k\ge5$，线性 $k$ 元族的平均度达到 $T(F)$ 就一定完备。并且 $T(F_0)<U'_k$，其中 $U'_k$ 是[上一版的充分界](integer-zh.md)。还有逐项估计
$$
 \left|K\big(U-T(F_0)\big)-\frac{V}{F_0}\right|\le\frac{16V}{D^2}. \tag{3}
$$

**定理 3。** 使用 (2) 中的完整表达式，余项还可以缩小到
$$
 0\le T(F_0)-\tau_k=O\!\left(\frac{k}{D^3 K}\right)=O(k^2/32^k). \tag{4}
$$
构造中的点只有 $a,d$ 两种度数，集合族可以是 $k$ 部的，关联图的围长可以任意大。

思路分三步。边上各点的误差相加后有指定的小数部分，故二次型判据可再保留一项。然后构造使点和边上的两步取整同时达到等号。最后，在每个点上均分两种边和的出现次数，使二次型判据能准确估计最大特征值。充分性、(3) 和由构造数据推出不完备性的确定性部分有 Lean 证明。[核验范围](verification.md#second-correction)

### 小元数的比较

充分界均向上保留十五位小数。最后一栏取两个端点中的较小者。[精确运算](second_degree.py) · [两个端点](second_degree.txt) · [具体下界例子](integer-zh.md)

| $k$ | 不完备例的平均度 | 第一次修正 | 第二次修正 |
|---:|---:|---:|---:|
| 5 | $4805/1298$ | 3.701870471541433 | 3.701854981913794 |
| 6 | $19491/3154$ | 6.179772149406162 | 6.179772084546943 |
| 7 | $117901/11251$ | 10.479157557372056 | 10.479157477617155 |
| 8 | $552256/30449$ | 18.137081687429631 | 18.137081683939856 |

## 2. 保留每条边上的平方项

设点数为 $n$，边数为 $m$，$a+p=km/n$，第 $i$ 点的度数为 $J_i$。若 $J_i\ge d$ 令 $\sigma_i=1$，否则为零。用
$$
 \delta_i=J_i-j_{\sigma_i},\quad
 \Delta_s=\sum_{\sigma_i=s}\delta_i,\quad L=\sum_i|\delta_i|,
 \qquad H=\sum_i\sigma_i=np-\Delta_0-\Delta_1 .
$$
在边 $X$ 上令 $u_X=\sum_{i\in X}\sigma_i-h$。记
$$
 E=\sum_X u_X(u_X-1),\quad R=\sum_X u_X=dH+\Delta_1-hm,\quad
 t_i=\sum_{X\ni i}u_X .
$$
令 $N$ 为行标是点、列标是边的关联矩阵，$M=NN^\top-\operatorname{diag}(J_i)$ 为邻接矩阵，$\mathcal Q(y)=y^\top(M-DI)y$。取 $w_i=x+\sigma_i$。回顾[基本恒等式](integer-zh.md)
$$
 \begin{aligned}
 \sum_{\sigma_i=0}t_i&=bR-E,\qquad
 \sum_{\sigma_i=1}t_i=(h+1)R+E,\\
 \mathcal Q(w)&=nK(p-p_*)+E+(D+2bz)|\Delta_0|+(D+2hz)|\Delta_1|,\\
 ((M-DI)w)_i&=t_i-\ell_s+(rx+h-s)\delta_i\qquad (\sigma_i=s).
 \end{aligned} \tag{5}
$$
还有 $bq_*=(1-p_*)\ell_0$ 和 $(h+1)q_*=p_*\ell_1$。这些等式只需逐边统计两类点并利用 $z$ 的方程。

对第 $s$ 类点，若 $t_i\le\lfloor\ell_s\rfloor$ 则取 $g_i=-f_s$，否则取 $g_i=1-f_s$。因此 $g_i+\ell_s$ 是整数且 $g_i^2=v_s+\beta_s g_i$。令 $Y=Fw+g$，$R_X=\sum_{i\in X}g_i$。

**边上的小数部分。** 关键恒等式是
$$
 b\ell_0+h\ell_1=hd,\qquad
 \sum_{i\in X}\ell_{\sigma_i}=hd+(1-u_X)\ell_0+u_X\ell_1 .
$$
所以令 $f(u)=(1-u)f_0+uf_1$ 后，$R_X+f(u_X)$ 必为整数。对此整数用 $j(j-1)\ge0$，得到
$$
 R_X^2\ \ge\ v_0+(v_1-v_0)u_X-(f_1-f_0)^2u_X(u_X-1)
       +(\beta_0+\gamma u_X)R_X . \tag{6}
$$
即使 $u_X$ 不在 $\{0,1\}$ 中也成立。最后一项对所有边的和是 $\sum_i(\beta_0 J_i+\gamma t_i)g_i$。

**点上的贡献。** 若 $\sigma_i=s$ 则
$$
 2F g_i(t_i-\ell_s)-(D+j_s)g_i^2+(\beta_0 j_s+\gamma t_i)g_i
 \ge F^2(A_s+B_s t_i). \tag{7}
$$
令 $l_i=t_i-\ell_s-g_i$。两边之差为
$$
 (F+\gamma/2)|l_i|+
 \big[(D+j_s-F-\gamma/2)\beta_s-\beta_0 j_s-\gamma\ell_s\big]l_i .
$$
这里由 $t_i$ 是整数得 $(2g_i-\beta_s)l_i=|l_i|$。又 $0\le D+j_s-F\le j_s$、$|\gamma|\le2$、$0<\ell_s\le j_s$。最后一条对低点用 $h\le a$ 和 $h<r$。方括号中系数的绝对值至多为 $4j_s+1\le F-1$。事实上 $4d+2\le F_0\le D+a$。$k=5$ 时直接代入，$k\ge6$ 时用 $a\ge k$ 和 $D\ge5a$。

展开 $\mathcal Q(Y)$ 并用 (5) 至 (7) 得
$$
 \begin{aligned}
 \frac{\mathcal Q(Y)}{F^2}\ \ge
 &\mathcal Q(w)+\sum_i(A_{\sigma_i}+B_{\sigma_i}t_i)-5L\\
 &+\frac{v_0m+(v_1-v_0)R-(f_1-f_0)^2E}{F^2}.
 \end{aligned} \tag{8}
$$
除以 $F^2$ 之前，第 $i$ 点产生的度数误差为 $\delta_i(2F(rx+h-s)g_i-g_i^2+\beta_0g_i)$。因 $rx+h=D+rz<D+d\le3F/2$，其绝对值至多为 $5F^2|\delta_i|$。

特别地，若 $J_i=j_{\sigma_i}$，$u_X\in\{0,1\}$，且
$$
 t_i\in\{\lfloor\ell_s\rfloor,\lfloor\ell_s\rfloor+1\},\qquad
 R_X\in\{-f_{u_X},1-f_{u_X}\}, \tag{9}
$$
则 (8) 取等号。允许重复关联时只需在求和与关联矩阵中按重数计算。

## 3. 充分界及其精度

把 (5) 代入 (8)，整理两类点后得
$$
 \begin{aligned}
 \frac{\mathcal Q(Y)}{F^2}\ge{}&
 n[(K+C)(p-p_*)+P]\\
 &+\big[1+B_1-B_0-(f_1-f_0)^2/F^2\big]E\\
 &+(D+2bz)|\Delta_0|+(D+2hz)|\Delta_1|-5L\\
 &+(A_0-A_1-dW)\Delta_0+(A_0-A_1-aW)\Delta_1 .
 \end{aligned} \tag{10}
$$
具体地，$R$ 的系数为 $W$，且 $R/n=dp-h(a+p)/k-(d\Delta_0+a\Delta_1)/n$。去掉误差项，在 $p_*$ 处由关于 $q_*$ 的两个恒等式得 $P$。在 (9) 及上文度数、边类型限制下，(10) 取等号，只有第一行可能非零。

因 $|H_s|\le F+2$ 且 $3j_s+2\le F$，故 $|B_s|\le2/F$，进而 $|A_s|\le1$，$|W|\le(2k+1)/F$。由 $dk\le2D$ 和 $d\le D$ 得 $d|W|\le5$。故 $|C|\le8$，(10) 最后一行的两个系数的绝对值至多为七。因 $L=|\Delta_0|+|\Delta_1|$、$D\ge15$ 且 $F\ge18$，后三行之和非负。

由 $rx^2\ge ra^2\ge D+h$ 和 $h(h+1)\le kh$ 得 $K\ge2D$。当 $a+p\ge T(F)$ 时第一行非负。$Y/F$ 的分量介于 $x-1/18$ 与 $x+1+1/18$ 之间，且 $x\ge18/5$，故均为正且比值不超过 $4/3$。由[二次型判据](threshold-zh.md)，$\mathcal Q(Y)\ge0$ 即得完备性。这证明了定理 2 的充分性。[Lean 证明](../formal/Frankl/SecondBound.lean)

证明 (3) 时取 $F=F_0$，记
$$
 d'_0=\frac{a-\ell_0}{b+1},\qquad d'_1=\frac{\ell_1}{h+1}.
$$
两类边数与点数之比为 $m_*-q_*=(1-p_*)d'_0$、$q_*=p_*d'_1$。又因 $a<kz<d$，$|d'_s-a/k|\le1$。故
$$
 |H_s+d'_s-F|=|h/k-s+\gamma+d'_s-a/k|\le4,\qquad
 |F^2P-FV|\le4V. \tag{11}
$$
由 $K+C\ge D$ 和 $K/(K+C)\le2$，代入 (2) 即得 (3)。[精确恒等式](../formal/Frankl/SecondSaving.lean) · [Lean 误差估计](../formal/Frankl/RateControl.lean)

由 $K\ge2D$ 和[上次修正](integer-zh.md)的斜率误差至多为四，得 $K(U-U'_k)\le V/(D+a)+3V/D^2$。对 $k\ge14$，归纳证明 $2^{k-1}-1\ge32k(k-1)$ 可得 $a\ge32k$。因此 $D+a-F_0=(a-h)/k>31$，再用 $F_0\le D+a\le5D/4$ 得 $1/F_0-1/(D+a)>19/D^2$。这证明了该范围内 $T(F_0)<U'_k$。对 $5\le k\le13$，由[精确计算](second_degree.py)在 $z$ 生成的二次域中比较这两个公式。[小数表](second_degree.txt)只用于展示。

## 4. 使两次取整同时达到等号

以下证明定理 3。隐含常数均为绝对常数，估计对充分大的 $k$ 成立。令 $F=F_0$。先对满足下式的任意有理数 $p$ 一致地估计，最后在第 8 节选取 $p$。
$$
 0<p_*-p\le 2V/(DK). \tag{12}
$$
和[第一次修正的构造](integer-zh.md)一样，度数 $a,d$ 两类点的比例为 $\pi_0=1-p,\pi_1=p$。在 $m=(a+p)n/k$ 条边中，取 $m_1=n(dp-h(a+p)/k)$ 条类型 1 的边，$m_0=m-m_1$ 条类型 0 的边。记
$$
 c_0=b,\quad c_1=h,\qquad c_{sj}=c_s+\mathbf1_{s=j},\qquad s,j\in\{0,1\}.
$$
类型 $j$ 的边在第 $s$ 类上有 $c_{sj}$ 个位置，因而 $u_X=j$。第 $s$ 类点所参加的类型 1 的边数平均值为
$$
 \mu_0=\frac{b m_1}{n(1-p)},\qquad \mu_1=\frac{(h+1)m_1}{np} .
$$
由 (12) 及[第一次修正的 (10)](integer-zh.md)，$\pi_s=c_s/r+O(1/a)$，$\mu_s=\ell_s+O(V/a^2)$。两种边数均为正。下面所有指定比例均为有理数，取 $n$ 为所有所需分母的公倍数。

**理想次数能离整数多近？** 令 $\theta=kz-a$ 和
$$
 \bar z=\frac{a}{k}+\frac{b+1}{k(k+1)} .
$$
由 $z$ 的方程得
$$
 0<\theta<1,\quad
 \theta=\frac{b+1}{k+1+(h+\theta)/a},\qquad
 \bar z-z=\frac{\theta(h+\theta)}{a k(k+1)}. \tag{13}
$$
末项介于 $c/(a k^3)$ 和 $2/(ak)$ 之间，其中 $c$ 为某个正常数。若 $h\bar z$ 为整数，称第 0 类例外。若 $b\bar z$ 为整数，称第 1 类例外。

至多有一类例外。否则 $\bar z$ 的既约分母同时整除 $h,b$ 和 $k(k+1)$，故整除 $\gcd(r,k(k+1))\le2$。分母为二时 $h,b$ 都是偶数，与 $D=ra+h$ 为奇数矛盾。分母为一则与 $a<k\bar z<d$ 矛盾。

在非例外的类中，由有理数分母和 (13)，$f_s,1-f_s$ 均至少为 $1/(2k(k+1))$。第 0 类例外时 $1-f_0=h(\bar z-z)$，第 1 类例外时 $f_1=b(\bar z-z)$。特别地
$$
 V\ge\frac1{8k(k+1)},\qquad \min(f_s,1-f_s)\gg 1/(a k^3). \tag{14}
$$

下面补证 (14) 中对 $V$ 的较强估计。取离 $\ell_s$ 最近的整数 $N_s$，记 $\epsilon_s=\ell_s-N_s$。因 $V$ 中两个权重分别至少为 $b/(2r),h/(2r)$，且 $v_s\ge|\epsilon_s|/2$，
$$
 V\ge\frac{b|\epsilon_0|+h|\epsilon_1|}{4r}.
$$
若整数 $b\epsilon_0+h\epsilon_1$ 非零就已足够。否则 $q=N_0/h=(d-N_1)/b$ 的既约分母整除 $g=\gcd(h,b)$。两类不可能同时例外，故 $\bar z\ne q$。于是 $|\bar z-q|\ge1/(g k(k+1))$。对 $k\ge12$，归纳得 $2^{k-1}-1\ge k(k-1)^2$，故 $a\ge k(k-1)\ge2kg$。由 (13) 中 $\bar z-z\le 1/(a(k+1))$ 得 $|z-q|\ge1/(2g k(k+1))$。代入 $b|\epsilon_0|+h|\epsilon_1|=2bh|z-q|$ 并用 $2bh\ge rg$ 即得 $k\ge12$ 时的下界。对 $5\le k\le11$，[精确比较](second_degree.py)给出同一个下界。

**点的次数。** 记 $L_s=\lfloor\ell_s\rfloor$，$\omega_s=\mu_s-L_s=f_s+O(V/a^2)$。由 (14)，$0<\omega_s<1$。在第 $s$ 类中，比例 $\omega_s$ 的点取 $t_i=L_s+1$，其余取 $t_i=L_s$。分别称为 $z'=1,0$ 组。此时
$$
 e_i=t_i-\ell_s=z'-f_s=g_i,\qquad e=(M-DI)w.
$$
设 $J_{ij}$ 是第 $i$ 点上类型 $j$ 的位置数，则 $J_{i1}=t_i$、$J_{i0}=j_s-t_i$。令 $\mu_{sj}$ 为第 $s$ 类中 $J_{ij}$ 的均值。有
$$
 J_{ij}=\frac{a}{k}(c_j+\mathbf1_{s=j})+O(1),
 \quad \mu_{sj}\asymp a c_j/k,\qquad
 \frac{m_j}{m}=\frac{c_j}{r}+O(1/a). \tag{15}
$$
第一式用到 $a<kz<d$。最后一式对第 $j$ 类点和类型 $j$ 的关联计数得 $m_j(c_j+1)=n\pi_j\mu_{jj}$，再用 $\pi_j=c_j/r+O(1/a)$ 即得。

在第 $s$ 类点和类型 $j$ 的位置中，来自第 1 组的比例为
$$
 \xi_{sj}=\omega_s+(2j-1)\frac{\omega_s(1-\omega_s)}{\mu_{sj}}. \tag{16}
$$
这是用 $J_{ij}$ 加权的结果。比例都是有理数。令 $v_{sj}=\xi_{sj}(1-\xi_{sj})$。由 (14) 至 (16)，$\xi_{sj}/f_s$ 和 $(1-\xi_{sj})/(1-f_s)$ 均一致地趋于一，所以 $v_{sj}\sim v_s$。

**边上的次数。** 以下构造部分用 $L$ 表示整数 $bf_0+hf_1=hd-bL_0-hL_1$。为使 (9) 中边上的估计取等号，类型 $j$ 的每条边需要有 $L+o$ 个来自第 1 组的位置，其中 $o\in\{0,1\}$。因此这类边中 $o=1$ 的比例必须为
$$
 y_j=\sum_s c_{sj}\xi_{sj}-L=f_j+\delta_j,\qquad
 \delta_j=\sum_s c_{sj}(\xi_{sj}-f_s).
$$
这里的 $\delta_j$ 改指这一差值。由 (15)、(16) 和 $\sum_s c_s v_s\asymp kV$，
$$
 |\delta_j|=O\left(\frac{k^2 V}{a c_j}\right),\qquad
 |y_j(1-y_j)-v_{jj}|=O\left(\frac{k^2 V}{a c_j}\right). \tag{17}
$$
并且 $y_j-\xi_{jj}=\sum_s c_s(\xi_{sj}-f_s)$ 的符号为 $2j-1$。这是因为 (16) 中方差项对这个和的贡献的绝对值为 $\asymp k^2V/(a c_j)$，第一项将 $\omega_s$ 换为 $f_s$ 只产生 $O(kV/a^2)$ 的误差。故所有情形中 $0<y_j<1$。第 0 类例外时 $1/2<y_0<\xi_{00}$，第 1 类例外时 $\xi_{11}<y_1<1/2$。

## 5. 每条边上两组位置的分配

以下 $s$ 始终指点类，$j$ 指边类型。取 $I$ 使 $c_s v_s$ 最大，并列时选零。于是 $c_I v_I\gg kV$，且由 (13) 和 (14)，第 $I$ 类不例外。对每个 $j$ 按下式选取两个和为一的有理数 $d_{sj}$，
$$
 y_j(1-y_j)d_{sj}=\mathbf1_{s=j}v_{sj}
      +\mathbf1_{s=I}\big(y_j(1-y_j)-v_{jj}\big). \tag{18}
$$
在类型 $j$、取值 $o$ 的边上，规定第 $s$ 类中第 1 组的**平均位置数**为
$$
 M_{sjo}=c_{sj}\xi_{sj}+(o-y_j)d_{sj}. \tag{19}
$$
两类的均值之和是 $L+o$。对 $o$ 取平均得到 $c_{sj}\xi_{sj}$。式 (18) 控制边的取值 $o$ 与位置所属组别的相关性，第 6 节还会用到。

下面检查 $0\le M_{sjo}\le c_{sj}$ 和 $|d_{sj}|\le2$。

* 若第 $j$ 类不例外，由 (14)、(17) 和 (18)，$d_{jj}=1+O(k^4/a)$，$s\ne j$ 时 $d_{sj}=O(k^4/a)$。当 $s=j$ 时，由 $|y_j-\xi_{jj}|=O(k^2/a)$，(19) 等于 $(c_{jj}-1)\xi_{jj}+o+O(k^4/a)$。因 $c_{jj}\ge2$ 且 $\xi_{jj},1-\xi_{jj}\gg k^{-2}$，误差小于两端的余量。当 $s\ne j$ 时，要么 $d_{sj}=0$，要么 $s=I$ 不例外，余量仍然足够。
* 若第 $j$ 类例外，记 $w=y_j$、$u=\xi_{jj}$。则 $0<d_{jj}=u(1-u)/(w(1-w))<1$。因为 $u,w$ 趋于同一个端点且 $w$ 更靠近 $1/2$，有 $wd_{jj}\le2u$ 和 $(1-w)d_{jj}\le2(1-u)$。这就给出了 $s=j$ 时所需的界。
* 剩下的情形是第 $j$ 类例外且 $s=I\ne j$，此时 $d_{Ij}=1-d_{jj}$。由 (13)、(14) 和 (17)，$u(1-u)\gg1/(ak^3)$ 且 $w(1-w)=O(k^2/a)$，所以 $d_{jj}\gg k^{-5}$。因为 $c_I f_I+c_j f_j=L$ 且 $f_j$ 到端点的距离为 $O(1/a)$，$c_I f_I$ 到某整数的距离为 $O(k/a)$。由第 $I$ 类到端点的距离下界，该整数介于 1 和 $c_I-1$ 之间。于是用 (16)，$c_I\xi_{Ij}$ 和 $c_I(1-\xi_{Ij})$ 均至少为 $1-O(k^2/a)$。再用 $1-d_{Ij}=d_{jj}\gg k^{-5}$ 即可。

在每组 $(j,o)$ 内，第 0 类的位置数取 $M_{0jo}$ 的下取整或上取整，实现指定均值。第 1 类取到 $L+o$ 的补数，因容量是整数，也会按相邻整数实现正确均值并保持在范围内。以上都是 $n$ 的有理比例。匹配后即有 (9) 且 $R_X=o-f_j$。

## 6. 每个点上如何选择边的取值

对于第 $s$ 类、第 $z'$ 组、类型 $j$ 的位置，用 $p_{sjz'}$ 表示在边侧这些位置中 $o=1$ 的比例。由 (19)，
$$
 p_{sjz'}=y_j+
    \frac{y_j(1-y_j)d_{sj}}{c_{sj}v_{sj}}\,(z'-\xi_{sj}). \tag{20}
$$
这是因为对第 1 组该比例为 $y_j M_{sj1}/(c_{sj}\xi_{sj})$，第 0 组则用第 $s$ 类内的补数。对固定的点类、组别和类型，将 $o=1$ 的位置均分到组内各点，取与 $J_{ij}p_{sjz'}$ 相邻的两个整数。要求的总数已是整数，因此能使每个 $(s,z',j,o)$ 的位置数在两侧相符。

改用 $R=N^\top e$ 表示以边为下标的向量，所以 $R_X=o-f_j$。服从上述计数的**每种匹配**都满足
$$
 \left\|NR-\frac ak e\right\|^2=O(nk). \tag{21}
$$
若把每个点都按最坏误差计算会损失一个 $k$ 因子，故给出细节。

$NR$ 的第 $i$ 个分量为 $\sum_j J_{ij}(p_{sjz'}-f_j)+O(1)$，每种类型至多损失一。把 (18) 代入 (20)。由 (15) 和 (16)，含有 $s=j$ 指示函数的一项贡献
$$
 \frac{J_{is}}{c_s+1}(z'-\xi_{ss})=\frac ak e_i+O(1).
$$
这里用到 $J_{is}/(c_s+1)=a/k+O(1)$ 和 $|\xi_{ss}-f_s|=O(k/a)$。(18) 右边第二项只贡献 $O(1)$，因为 $c_{Ij}v_{Ij}\gg kV$、$J_{ij}=O(a c_j/k)$ 且有 (17)。

剩下的是 $J_{ij}\delta_j$ 的和。令 $\lambda_j=m_j/m$。先对边再对点求和，利用 $\mu_s-\ell_s=O(V/a^2)$ 和 $m\asymp na/k$ 得
$$
 \sum_j\lambda_j\delta_j=\frac1m\sum_i J_i e_i=O(kV/a^2).
$$
由 (15) 有
$$
 J_{ij}-J_i\lambda_j=\frac ak\left(\mathbf1_{s=j}-\frac{c_j}{r}\right)+O(1).
$$
再用 (17) 即得
$$
 \left|\sum_j J_{ij}\delta_j\right|=O(1+kV/c_s).
$$
平方后按 $\pi_s=O(c_s/k)$ 加权，得平方均值 $O(1+k V^2\sum_s 1/c_s)=O(k)$。这就证明了 (21)。

## 7. 增加取整条件后仍有足够多的跨割关联

在每个非空 $(s,z',j,o)$ 内独立地选取均匀随机双射。我们证明以正概率有
$$
 \sum_{i\in S,\ i'\notin S} M_{ii'}\ge ka|S|/2000
       \qquad(1\le |S|\le n/2). \tag{22}
$$
重复位置可能使 $M$ 的对角元非零。需要检查增加分组后[上一版的概率估计](integer-zh.md)仍然适用。

固定 $j$，设取值为某个 $o$ 的边在类型 $j$ 中的比例为 $\rho$。估计概率时先忽略 $\rho<1/1000$ 的各类 $(j,o)$。在任意一点上，这个 $o$ 在该点的类型 $j$ 位置中最多占
$$
 \rho+\frac{\mathbf1_{s=j}}{c_s+1}
       +O\left(\frac{k}{a c_j}\right).
$$
这由 (18) 和 (20) 得到，只需用 $|z'-\xi_{sj}|\le1$ 和 $c_{Ij}v_{Ij}\gg kV$。把位置数取整至多影响 $1/J_{ij}=O(k/(a c_j))$。由 (15)，在每点上至多忽略 $J_i/1000+O(a/k)$ 个位置，$k$ 充分大时至多为 $0.002a$。

在留下的各边类中，在第 $s$ 类里对第 1 组记 $q=\xi_{sj}$，对第 0 组记 $q=1-\xi_{sj}$。每条边上每组在概率估计中只保留
$$
 \max(0,\lfloor c_{sj}q\rfloor-3)
$$
个位置。由 (19)、$|d_{sj}|\le2$ 和 (19) 之后的取整可知这是可行的。每条边上至多略去十六个位置。在选择双射前固定所保留的位置。

若有保留位置，则 $c_{sj}q\ge4$。这一组在给定边类上的位置数均值至少为 $c_{sj}q-2$，因而至少为 $c_{sj}q$ 的一半。故在这一组的类型 $j$ 位置中，取这个 $o$ 的比例至少为 $\rho/2$。这些位置在组内各点均分，次数相差至多一，每点的均值至少为 $J_{ij}/2000\gg a/k$。

固定大小为 $s'$ 的 $S$，记 $\alpha=s'/n$。对每个有保留位置的组别，在这一类别内来自 $S$ 的位置比例至多为组内点属于 $S$ 的比例的 $1+O(k/a)$ 倍。乘以保留位置数的上界 $c_{sj}q$，对组别求和。由于 $J_{ij}$ 与对应点类的均值相差至多一，按类型 $j$ 的位置数给两组加权，相比按点数加权至多再引入一个 $1+O(k/a)$ 的因子。于是对一条边，被占据的保留位置数的期望除以全部 $k$ 个位置，至多为
$$
 (1+O(k/a))\big[(1-\rho')\alpha_0+\rho'\alpha_1\big],
 \quad \rho'=(h+j)/k ,
$$
其中 $\alpha_0,\alpha_1$ 为两类点中属于 $S$ 的比例。由[第一次修正中的同一估计](integer-zh.md)，这不超过 $\min(3\alpha,\alpha+1/50)\le\alpha^{2/3}$。

若 (22) 不成立，按全部位置计数会得到超过 $0.99as'$ 个被占位置集中在至多 $1.06as'/k$ 条被占比例至少为 $19/20$ 的边上。被忽略的边类至多占其中 $0.002as'$ 个，另有至多 $16\cdot1.06as'/k$ 个被略去。故 $k$ 充分大时至少还剩 $0.98as'$ 个。其余[联合界的推导](integer-zh.md)保持不变。对每个固定的至多 $1.06as'/k$ 条边的选择，由每个双射内是不放回抽样，这么多个保留位置被占的概率至多为 $\exp(0.29as')\alpha^{0.65as'}$。对 $S$ 和边的选择求和，每个 $s'$ 的上界至多为 $\alpha^{0.2as'}$。再对 $s'$ 求和小于一，得到 (22)。

## 8. 谱估计与证明的完成

固定一个满足 (22) 的匹配。由 (9) 和 (10) 得精确等式
$$
 \mathcal Q(Y)=F^2 n(K+C)(a+p-T(F)).
 \tag{23}
$$
这里 $Y=Fw+e$。因 $M=NN^\top-\operatorname{diag}(J_i)$，$(M-DI)w=e$，故
$$
 (M-DI)Y=NR-\frac ak e+
   \operatorname{diag}(h/k-\sigma_i)e .
$$
由 (21)，$\|(M-DI)Y\|^2=O(nk)$。

$M$ 的行和为 $rJ_i$。由 $rd-D=b=O(k)$ 和 $Y_i/(Fx)=1+O(1/a)$，将[中位数和割的论证](integer-zh.md)应用于 (22)，有绝对常数 $c>0$ 使
$$
 \mathcal Q(y)\le-cD\|y\|^2\qquad(y\perp Y).
$$
[Lean 中稍弱的常数](../formal/Frankl/ExpansionGap.lean)也足够。事实上，$c$ 充分小、$k$ 充分大时 $2|Fx-Y_i|\le Fx$ 且 $4rd(cD+rd-D)\le(ka/2000)^2$。

取充分大的绝对常数 $C_0$，再选一个有理数 $p$ 使
$$
 C_0<\frac{D F^2(K+C)}{k}\big(T(F)-a-p\big)<C_0+1 .
$$
当 $k$ 充分大时这是可行的且满足 (12)。由 (3) 有 $U-T(F)\sim V/(DK)$，由 (14) 有 $k/(D^2 V)\to0$。上述各项估计对 (12) 中的 $p$ 一致成立。对 $y\perp Y$ 配方，得到
$$
 \mathcal Q(tY+y)\le t^2\left[\mathcal Q(Y)+\frac{\|(M-DI)Y\|^2}{cD}\right].
$$
由 (23) 和对 $C_0$ 的选择，方括号严格为负。$t=0$ 时直接用谱隙。于是 $M-DI$ 负定。

应用[关联图覆盖与权重投影](integer-zh.md)，保留所有分量。这样得到平均度相同、关联图围长任意大的线性 $k$ 部族。若某个覆盖有满足完备性判据的公共权重，投影后会得到非负非零向量 $q$ 满足 $Mq\ge Dq$，与负定性矛盾。因此 $\tau_k\ge a+p$。由 $K\sim D^2/k$ 得 (4)。最后结合 (3)、(4) 和 (14) 得 (1)，其中用到 $k/(D^3 K)=O(V/(D^2 K))$。

[English proof](second.md) · [Lean 充分界](../formal/Frankl/SecondBound.lean) · [精确等式和条件判据](../formal/Frankl/BalancedEnergy.lean) · [核验范围与局限](verification.md#second-correction)
