# 二元熵乘积不等式的定量余项

**AI 研究稿，未经人工同行评审。** [English](golden.md) · [Lean 主定理](../formal/Frankl/GoldenPair.lean) · [行数证明](range-zh.md)

在仓库根目录运行 `python3 rows/check_golden.py` 可复算系数区间。[复算脚本](check_golden.py) 只用 Python 3.10 及以上版本的标准库，核对切线证书的数值部分。完整证明见下文和 Lean 文件。

设 $h(x)=-x\log x-(1-x)\log(1-x)$，用自然对数，约定 $0\log 0=0$。写
$$
 r=\frac{\sqrt5-1}2,\qquad \phi=1+r,\qquad
 C(x)=x(1-x)(x-r)^2,\qquad c=0.891549285189268902.
$$

**定理。** 对任意 $x,y\in[0,1]$，
$$
\begin{aligned}
 h(xy)\ \ge\ {}&\frac{\phi}2(xh(y)+yh(x))\\
 &+\frac c2\big(yC(x)+xC(y)\big)+\frac{xy}4(x-y)^2. \tag{1}
\end{aligned}
$$
把右边最后一项固定，令 $c_*$ 为对所有 $x,y$ 同时成立的系数 $c$ 的上确界。则
$$
 0.891549285189268902\ \le c_*<\ 0.891549285189268903 .
$$
去掉两项余量即为 [Chase–Lovett 推论 3.2](https://arxiv.org/abs/2211.11689)。原不等式在[较早的碰撞概率稿](../collision/README.md#2-an-event-on-which-many-points-are-rare)中还有另一种微积分证明。原不等式的等号成立当且仅当 $xy=0$、$x=y=r$ 或 $x=y=1$。常数区间只针对上述余项形式和自然对数单位。

## 1. 对角线

令
$$
 F(x)=h(x^2)-\phi x h(x),\qquad m(x)=x^2(1-x)(x-r)^2.
$$
证明 $F(x)\ge c\,m(x)$。记 $\delta=1-r$，利用 $1-x^2=(1-x)(1+x)$ 可写成
$$
 F(x)=\delta xh(x)-(1-x)\big[(1+x)\log(1+x)+(1-x)\log(1-x)\big].
$$
因此 $F(0)=F(1)=0$。在开区间内
$$
 F'(x)=\delta\big[h(x)+x\log((1-x)/x)\big]+
 2\big[x\log(1+x)+(1-x)\log(1-x)\big].
$$
该导数在 $0$ 处连续延拓为零。由 $r^2=1-r$ 及 $r(1+r)=1$，有 $F(r)=F'(r)=0$。

对开区间逐次求导，得到
$$
 F^{(7)}(x)=-\frac{48\delta}{x^5}-\frac{120\delta}{(1-x)^6}
 +\frac{48r}{(1-x)^5}+\frac{48}{(1+x)^5}+\frac{240}{(1+x)^6}<0 .
$$
其中 $48r(1-x)<120\delta$。另外 $1+x\ge2x$，$32\delta>6$，故最后两项之和至多 $288/(1+x)^5$，严格小于 $48\delta/x^5$。详见 [GoldenCurve](../formal/Frankl/GoldenCurve.lean)。

## 2. 切线给出全区间下界

取任意 $0<t<r$，置
$$
 q=F(t)/m(t),\quad
 B=(F'(t)-m'(t)q)/m(t),\qquad A=q-Bt .
$$
则在整个 $[0,1]$ 都有
$$
 F(x)\ge m(x)(A+Bx). \tag{2}
$$

事实上，在 $0,t,r,1$ 处取等号。若在其他某个 $x$ 有 $F(x)\le m(x)(A+Bx)$，令
$$
 D=\frac{m(x)(A+Bx)-F(x)}{m(x)(x-t)^2}\ge0,\quad
 U(s)=F(s)-m(s)\big[A+Bs-D(s-t)^2\big].
$$
$U$ 在 $0,t,r,1,x$ 五个不同点为零，而且 $U'$ 在 $t,r$ 处和延拓到 $0$ 后也为零。由 Rolle 定理，$U'$ 在五点依次形成的四个开区间各有一个零点，所以连同上述三点共有至少七个零点，全部位于 $[0,1)$。再用六次 Rolle 定理得某个 $s\in(0,1)$ 满足 $U^{(7)}(s)=0$。但
$$
 U^{(7)}(s)=F^{(7)}(s)-5040D<0.
$$
故 (2) 成立，且在四个给定点以外严格。这里仅在第一次用到右端点 $1$，无需 $F'$ 在该点有限。参见 [SevenRolle](../formal/Frankl/SevenRolle.lean)。

## 3. 系数的有理包围

只需一个切点 $t=0.440962734457241552$，它是有理数。计算结果为
$$
\begin{aligned}
 0.89154928518926890284&\le q\le0.89154928518926890285,\\
 0&\le B\le0.0000000000000000016.
\end{aligned}
$$
故 $A=q-Bt\ge c$，且 $A+Bx\ge A$。由 (2) 得到对角线下界。反过来，任何一致成立的系数在 $x=y=t$ 处必至多为 $q$。这给出所述严格上界，无须假定 $t$ 恰为最小点。

这里的数均按有理数处理。对 $0\le z<1$ 使用
$$
 0\le\frac12\log\frac{1+z}{1-z}
     -\sum_{j=0}^{N-1}\frac{z^{2j+1}}{2j+1}
 \le\frac{z^{2N+1}}{1-z^2}.
$$
对 $1/t,1/(1-t),1+t$ 依次用 $z=(1-t)/(1+t),\,t/(2-t),\,t/(2+t)$ 和 $N=35,27,19$。$r$ 的上下界用平方验证。代入 $F(t),F'(t),m(t),m'(t)$ 后作有向比较即可。见 [GoldenLogs](../formal/Frankl/GoldenLogs.lean) 与 [GoldenRemainder](../formal/Frankl/GoldenRemainder.lean)。

## 4. 从对角线到两列

令 $K(x,y)=xh(y)+yh(x)-h(xy)$，$w_n=1/((n+1)(n+2))$。用已证明的 [Gram 展开](../formal/Frankl/SignalGram.lean)
$$
 K(x,y)=\sum_{n=0}^{\infty}w_n(x-x^{n+2})(y-y^{n+2}).
$$
也可直接把 $x+(1-x)\log(1-x)=\sum_{n\ge0}w_n x^{n+2}$ 代入，端点由绝对收敛得到。于是
$$
 y^2K(x,x)-2xyK(x,y)+x^2K(y,y)
 =(xy)^2\sum_{n=0}^\infty w_n(x^{n+1}-y^{n+1})^2 .
$$
若 $xy>0$，将两条对角线下界代入左边的对角项后除以 $2xy$。只取右边 $n=0$ 一项，得到 (1)。一般地，可将 (1) 中末项换成
$$
 \frac{xy}2\sum_{n\in S}w_n(x^{n+1}-y^{n+1})^2
$$
其中 $S$ 是任意有限非负整数集。$xy=0$ 的情形直接成立。原不等式的等号条件现在由两个非负余项立即得到。

## 5. 条件概率的应用

设 $X,Y$ 是同一有限分布的两份独立抽样，在 $[0,1]$ 取值。记 $u=\mathbb E X$，$m_j=\mathbb E X^j$。对 (1) 取期望得
$$
 \mathbb E h(XY)\ge\phi u\,\mathbb E h(X)
  +c u\,\mathbb E C(X)+\tfrac12(u m_3-m_2^2). \tag{3}
$$
最后一项非负，因为它等于 $\mathbb E[XY(X-Y)^2]/4$。这也是 [Lean 中的平均式](../formal/Frankl/GoldenPair.lean)。

在并封闭族的熵链中，令 $X,Y$ 是给定两份输入各自历史后当前位缺席的条件概率。它们独立同分布，给定两份历史的输出位熵正是 $\mathbb E h(XY)$。只给定两份历史的并时，条件熵还可能更大。因此 (3) 可直接用于[行数证明第 2 节](proof-zh.md#2-熵与行上的余量)，特别是用来推出每步增量非负。这一推论和[相同历史合并](advance-zh.md#2-同一非零历史的两种来源)可以同时使用，因为后者估计的是丢弃部分条件时额外增加的熵。若还使用另一条对 $\mathbb E h(XY)$ 的下界，应取大值，不能直接相加。

上述系数、双变量不等式、等号条件与平均式均有 Lean 证明。行数计算在这里只需未加强的部分。其余项的大小没有被直接换算成新的反例行数下界。
