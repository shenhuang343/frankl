# 截断二元熵的两个界

[English](clipped.md) · [在无标记抽样中的应用](returns-zh.md) · [主证明](proof-zh.md) · [复算](verification.md)

## 1. 命题

令 $Z$ 取值于 $[0,1]$，有有限支撑，$Z'$ 是独立副本，$q=\mathbb E Z\ge q_0=.595699$。用自然对数的二元熵 $h$，置

$$
 d=.206,\quad \beta=.62,\quad \kappa=1.00001,\quad
 e=\mathbb E h(Z),\quad f=\mathbb E h(ZZ'),\quad
 m_c=\mathbb E\min(h(Z),d).
$$

我们证明

$$
 \begin{array}{ll}
 m_c\le\beta d &\Longrightarrow f\ge\kappa e,\\
 m_c\ge\beta d &\Longrightarrow f-e+(1-q)m_c\ge(1-q)\beta d .
 \end{array} \tag{C1}
$$

两式各有用途。继续给出已知信息时，截断熵的平均值不增，因为 $\min(h,d)$ 凹。第一式因而可以连续用于有许多位的投影。第二式给出了预测误差需要支付的熵。

## 2. 只保留两个预测值

写 $G(x)=h(x)/x$，$g(t)=G(e^{-t})$。在 $Z>0$ 上把各点的概率乘 $Z/q$，新分布下置 $T=-\ln Z$，以 $\mathbb E_*$ 记期望。直接展开得

$$
 e=q\mathbb E_*g(T),\qquad
 f=q^2\mathbb E_*g(T+T'),\qquad
 m_c=q\mathbb E_*\min(g(T),d e^T).
$$

这里 $T'$ 是新分布下独立副本。$g$ 从 $0$ 严格增至无穷，且 $t>0$ 时

$$
 g'(t)=-e^t\ln(1-e^{-t})=\sum_{j\ge0}e^{-jt}/(j+1).
$$

该和对数凸，可由 Hölder 不等式得到。因此 $g'(t+a)/g'(t)$ 在 $a\ge0$ 固定时随 $t$ 不减，$g(g^{-1}(s)+a)$ 关于 $s$ 凸，端点用连续性。这是[固定熵比较](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/tensor/amplification/descent/orders/counts/covariance/verification.md)中的变量替换。

按 $h(Z)\ge d$ 和 $h(Z)<d$ 分两类。令第一类在新分布中的质量为 $u$。各类分别把 $g(T)$ 取为本类均值，所得 $Z$ 值记为 $x,y$。空类可给任意合法代表。两份输入分别作条件 Jensen 估计，故 $f$ 不会增加。$e$ 不变。由于 $g$ 凹且递增，$\exp(g^{-1}(s))$ 凸，故第一类中 $d e^T$ 的期望也不会增加。第二类使用 $g(T)$ 的均值。即使其代表不再属于第二类，也保留这一线性项。由此得到

$$
 \begin{aligned}
 E&=uG(x)+(1-u)G(y)=e/q,\\
 B&=u^2G(x^2)+2u(1-u)G(xy)+(1-u)^2G(y^2)\le f/q^2,\\
 z&=u\,d/x+(1-u)G(y)\le m_c/q .
 \end{aligned} \tag{C2}
$$

第一类是一个闭区间，故 $h(x)\ge d$。于是 $B\ge E\ge z\ge0$。我们不再要求两个代表在乘回权重后给出某个原分布，故这个放宽也是安全的。另由 $g$ 凹，有 $2G(xy)\ge G(x^2)+G(y^2)$，所以 $B$ 是 $u$ 的凹二次函数。

置 $p_0=1-q_0,\ v=\beta d/q_0$。只需证

$$
 z\le v\ \Longrightarrow\ q_0B\ge\kappa E,\qquad
 z\ge v\ \Longrightarrow\ q_0B-E+p_0(z-v)\ge0. \tag{C3}
$$

确实，若 $m_c\le\beta d$，必有 $z\le v$。若 $m_c\ge\beta d$ 而 $z\le v$，则 $f\ge e$ 即够。其余情形利用 $B\ge z$ 得

$$
 qB-E+(1-q)(z-v)
 \ge q_0B-E+p_0(z-v).
$$

再乘 $q$ 并用 $m_c-\beta d\ge q(z-v)$。此步及二次插值见 [Clipped.lean](../formal/Frankl/Clipped.lean)。

## 3. 端点与分界点

计算用 $a=.052,\ b=.948$。直接有 $h(b)<d,\ d/b>v,\ G(b)>v$。故 $a\le x\le b$，$d/x>v$。由凹性，(C3) 只需在 $u=0,1$ 及存在的分界点 $z=v$ 检查。

**在 $u=0$。** 若 $G(y)\le v$ 则 $y\ge b$。由[主证明第 2 节](proof-zh.md)的导数判断，$G(y^2)/G(y)$ 在 $[b,1)$ 递增，且 $q_0G(b^2)>\kappa G(b)$。$y=1$ 时两边为零。若 $G(y)\ge v$，需 $q_0(G(y^2)-G(y))\ge p_0v$。等号分界 $G(y)=v$ 已满足，而 $g(2t)-g(t)$ 随 $t$ 增加。确实 $2g'(2t)>g'(t)$ 等价于 $2A(y^2)>yA(y)$，其中 $A(y)=-\ln(1-y)$。由 $A(y^2)=A(y)-\ln(1+y)$，只需 $(2-y)A(y)>2\ln(1+y)$。由 $A(y)<y/(1-y)$，将左侧减去右侧并求导得

$$
 -A(y)+\frac{2-y}{1-y}-\frac2{1+y}
 > -\frac y{1-y}+\frac{2-y}{1-y}-\frac2{1+y}>0 .
$$

两边在零处相等。

**在 $u=1$。** 验证

$$
 q_0G(x^2)-G(x)+p_0(d/x-v)>0\qquad (a\le x\le b).
$$

**在 $z=v$。** 只需考虑 $G(y)\le v$，故 $b\le y\le1$。检验

$$
 q_0B-\kappa E>0,\qquad u=\frac{v-G(y)}{d/x-G(y)}. \tag{C4}
$$

这个 $u$ 分别随 $x,y$ 不减。以矩形上的两端界夹住 $u$，对真实凹二次式在这两端求下界即可。两套程序都包含边界。

## 4. 两种区间实现

[直接整数程序](direct.cpp)只用 $G$ 递减。对 $x\in[l,r],y\in[s,t]$，在 $B$ 中用 $G(r^2),G(rt),G(t^2)$ 的下界，在 $E$ 中用 $G(l),G(s)$ 的上界。对数用二倍缩放与反双曲正切级数，每步向外取整。程序检查了 [3,289 个区间和 4,652,360 个矩形](direct.txt)。

[有理数程序](clipped.py)将同一个式子写成核

$$
 K(x,y)=q_0G(xy)-\kappa(G(x)+G(y))/2
$$

的加权和。关于 $G(x)$ 的偏导为

$$
 q_0\frac{-\ln(1-xy)}{y[-\ln(1-x)]}-\frac{\kappa}{2}.
$$

由第 2 节的对数凸性，它随 $x$ 不增，随 $y$ 不减。比值在 $[0,1]$ 中，故在端点也可用此范围。对两变量先后用偏导数区间，从选定角点减去可能的最大降幅。单变量检查也使用该核，再加回 $(\kappa-1)G(x)$。此实现检查了 [183 个区间和 24,500 个矩形](clipped.txt)。代码对 $z=v$ 的检查只使用原二次式的凹性，无需假设取整后的系数仍给出凹函数。
