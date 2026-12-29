# 接近取等时的密度分类及一系列区间的最优界

**未经独立人工同行评审的 AI 研究稿。** [English](spectrum.md) · [Lean 分类定理](../formal/Frankl/FourLimits.lean) · [Lean 下确界](../formal/Frankl/PlateauValues.lean) · [核验范围](verification.md#limiting-densities)

设 $P\subseteq 2^S$ 是满足[内部条件](profile-zh.md)的并封闭族。记 $s=|S|$，$m=|P|$，$w=\sum_{X\in P}|X|$，$p=m/2^s$，并设
$$
 R_L(P)=((s+L)m-2w)/2^s,\qquad G(P)=w/m-\tfrac12\log_2m .
$$
仅在 $m>0$ 时使用 $G$。令 $p_k=(1-4^{-k-2})/3$，$k=0,1,\ldots$，$g(p)=2-1/(3p)+\tfrac12\log_2(1/p)$。[先前的结果](profile-zh.md)给出当 $s\ge5$ 时 $R_4<2/3$。

**定理一。** 若沿一列这样的族有 $m\to\infty$ 且 $R_4\to2/3$，则 $p$ 的所有可能极限恰为
$$
 \left\{\frac5{16},\frac{21}{64},\frac{85}{256},\ldots\right\}\cup\{1/3\}
 =\{p_k:k\ge0\}\cup\{1/3\}.
$$
具体而言，当 $s\ge6$ 时，对每个 $k\ge0$ 都有
$$
 \begin{aligned}
  R_4+\min(1/30,5/16-p)&<2/3,\\
  R_4+\min(2(p-p_k),p_{k+1}-p)&<2/3 .
 \end{aligned}\tag{1}
$$

**定理二。** 固定任意整数 $m_0\ge10$。令 $F(x)$ 为所有满足 $m\ge m_0$ 且 $p\ge x$ 的此类族的 $G$ 的下确界。则
$$
 \boxed{\begin{aligned}
 F(x)&=g(p_0) &&(10/37\le x\le p_0),\\
 F(x)&=g(p_{k+1}) &&\big((3p_k+p_{k+1})/4\le x\le p_{k+1}\big).
 \end{aligned}} \tag{2}
$$
在这些区间内下确界均不能取到。这里 $x$ 指最低密度。若要求密度恰好等于 $x$，所得优化问题不同。

两个定理的 Lean 证明都不依赖外部局部估计。由此，[先前证明](endpoint-zh.md)中密度倒数至多为 $37/10$ 的一段可去掉局部假设。逼近下确界的例子中有元素出现超过一半。一般 Frankl 猜想仍未解决。

## 1. 立方体的最小边界

记 $\lambda_j=(1-4^{-j})/3$，故 $\lambda_0=0$，$\lambda_{j+1}=(1+\lambda_j)/4$，$p_k=\lambda_{k+2}$。对二进有理数 $z=l/2^n$ 定义
$$
 \phi(z)=\frac{nl-2f(l)}{2^n},\qquad
 f(l)=\sum_{r=0}^{l-1}\operatorname{popcount}(r).
$$
其中 $\operatorname{popcount}$ 计二进制中 1 的个数。$\phi(z)$ 是取 $l$ 个点时最少的边界边数除以 $2^n$。

**引理。** 对上述形式的 $0\le z\le1/3$ 和每个 $j\ge0$，以下两式至少有一式成立
$$
 \phi(z)\ge4z-2\lambda_j,\qquad \phi(z)\ge z+\lambda_{j+1}. \tag{3}
$$

当 $j=0$ 时，若 $z\le1/4$，用[两段估计](../formal/Frankl/HalfProfile.lean)，否则用 $\phi(z)\ge2z$。当 $j\ge1$ 且 $z\le1/4$ 时，$\phi(z)\ge2z$ 给出第一式。其余情形设 $t=4z-1\in[0,1/3]$。此时
$$
 \phi(z)=\tfrac12+\tfrac14\phi(t).
$$
事实上写 $n=r+2$ 和 $l=2^r+u$，将位数之和在 $2^r$ 处分成两部分，分别得到 $r2^r/2$ 和 $u+f(u)$。代入 $j-1,t$ 处的 (3) 即得 $j,z$ 处的 (3)。见 [Lean 证明](../formal/Frankl/ThirdCorners.lean)。

## 2. 从单元素等价类推回原族

按照[平均大小判据](quarter-zh.md)在上影最小的位拆分。记去掉该位后的两个面为 $V$ 上的 $A,B$，令 $N=2^{s-1}$。记 $a=|A|/N$，$b=|B|/N$，$h=|\uparrow B|/N$，$y=|I_V(B)|/N$，$x_A=|I_V(A)|/N$，其中 $I_V$ 取最大递增子族。令 $T=(2w(B)-(s-1)|B|)/N$，$S_B(u)=ub-T$。有
$$
 2R_L(P)=R_{L+1}(A)+S_B(L-1),\quad
 2p=a+b,\quad 2b\le h+y,\quad y\ge hx_A .
$$
这里 $a,h\le1/3$，且由[递增子族估计](inside-zh.md)得 $x_A\ge2a-7/15$。

沿用[分层法](endpoint-zh.md)，先舍去层间转移带来的增益。高度至多为 $1/2$ 时，用边界至少为密度两倍的估计。高度大于 $1/2$ 时，层中恰好是单元素等价类，密度为 $y$。在此使用完整的 $\phi(y)$ 下界。全体层的密度积分为 $b$，归一化后遗漏位的代价至多为 $(h-y)/2$。于是
$$
 T\ge 2b-y+\tfrac12\phi(y)-\tfrac12(h-y).
$$
由 (3) 知以下两式至少有一式成立
$$
 S_B(3)\le h-y+\lambda_j,\qquad S_B(2)\le(h-\lambda_{j+1})/2. \tag{4}
$$
在第一种情形中 $S_B(5)\le2h+\lambda_j$。利用 $R_4(A)<2/3$，在两种情形分别得到
$$
 \begin{aligned}
 2R_6(P)&<2/3+3a+2h+\lambda_j\le7/3+\lambda_j,\\
 2R_3(P)&<2/3+(h-\lambda_{j+1})/2\le5/6-\lambda_{j+1}/2 .
 \end{aligned}
$$
代入 $R_6=R_4+2p$ 和 $R_3=R_4-p$ 即有
$$
 R_4+\min\{2(p-\lambda_{j+1}),\lambda_{j+2}-p\}<2/3 .
$$
取 $j=k+1$ 得 (1) 第二式。见[上层估计](../formal/Frankl/TopInterval.lean)和[原族估计](../formal/Frankl/GapSpectrum.lean)。

当 $j=0$ 时可以加强第一种情形。由 $y\ge h(2a-7/15)$ 和 $(1-3h)(4/5-2a)\ge0$ 得 $3y\ge2a+h-4/5$。因此 $a+h-y\le3/5$。此时
$$
 2R_4(P)<2/3+a+h-y\le2/3+3/5 .
$$
另一种情形仍给出 $R_4+5/16-p<2/3$。这证明了 (1) 第一式。见 [Lean 证明](../formal/Frankl/FirstCorner.lean)。

由 $p\le1/3$ 和 (1)，极限不可能低于 $5/16$，也不可能严格落在相邻的两个 $p_k$ 之间。反过来，使用[密度恰为 $p_k$ 的构造](profile-zh.md)，有 $G\to g(p_k)$。由恒等式
$$
 2(G-g(p))=(2/3-R_4)/p \tag{5}
$$
可知 $R_4\to2/3$。再沿对角线选取一列就能得到 $1/3$。定理一得证。

## 3. 对数项的比较

设 $0<p\le q$ 且 $R_4+\rho(q-p)<2/3$。由 (5) 得
$$
 2(G-g(q))>
 \log_2(q/p)-\frac{(2/3-\rho q)(q-p)}{pq}.
$$
若 $0\le2/3-\rho q$ 且 $p\ge(7/10)(2/3-\rho q)$，则由 $\ln(q/p)\ge1-p/q$ 和 $\ln2<7/10$ 可知右端非负。

先取 $q=p_0$，$p\in[10/37,q]$。用 $j=0$ 时第一种情形加强前的估计，$2(p-1/4)$ 和 $q-p$ 都至少为 $(9/10)(q-p)$。取 $\rho=9/10$，因 $(7/10)(2/3-9q/10)=259/960<10/37$，可用上述比较。

再取 $q=p_{k+1}$ 和 $(3p_k+q)/4\le p\le q$。(1) 第二式中取最小值的两项都至少为 $2(q-p)/3$。由 $q=(1+p_k)/4$ 和 $p_k\ge5/16$，可取 $\rho=2/3$。两种情形均得 $G>g(q)$。若 $p\ge q$，由[原始下界](profile-zh.md)也有相同的严格不等式。十行即可保证 $s\ge6$。密度为 $q$ 的例子可以满足任意固定的最低行数要求，从而证明 (2)。见[形式化计算](../formal/Frankl/GapPlateau.lean)。
