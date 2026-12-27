# 无界区间

[证明正文](proof-zh.md) · [English](tail.md) · [常数检查](edges.py)

设 $L\ge10^5$，$J=\ln L$，取 $\tau=1$。沿用正文记号。令

$$
 u=\mathbb E_U Y=1/Q,\qquad q=v/u,\qquad
 T=(S-P)/v=1-Y/v,\qquad R_0=P/v,\qquad \sigma=\mathbb E_\mu T^2 .
$$

改用 $\nu'=q U$，于是 $\mu=(1-T)\nu'$。因 $v=\mathbb E_U Y^2/u\ge u$，有 $1\le q\le 2v$。从而

$$
 \int T\,d\nu'=\int T^2\,d\nu'=q-1,\qquad
 \int (T^2-T^3)\,d\nu'=\sigma . \tag{11}
$$

## 1. 输入均值的范围

有 $P>\alpha-1/L$。事实上设 $P<\alpha$，在 (4) 中用 $D\le\ln Q\le\ln2$，$J_I\le\ln Q-D$，$z<.235$，$w<.34$ 和两种输出熵亏损均非负，得

$$
 (\alpha-P)L\le\frac{(1-\alpha)(1+B+.34)\ln2}{K}\frac L{L-\ln2}<1.
$$

由 (3) 并令 $s=L(p-P)$，有

$$
 \begin{gathered}
 -5L\epsilon\le s\le .262J+1,\quad
 .40428<P<.40434,\quad v>.595,\quad R_0<.68,\quad q\theta<.2,\\
 z(P)<.1401,\quad w(P)=0 .
 \end{gathered}
$$

这里使用 $\epsilon=e^{-L}\le24/L^4$，$d(L)\le .262(J-\ln 2)$ 和 $J/L$ 在此处递减。在 (4) 中代入 $\ln Q=\ln q-\ln v$ 和 $\mathbb E_\mu\ln F=\ln v+\mathbb E_\mu\ln(1-T)$。因 $\mathbb E_\mu T=0$ 且 $\beta>0$，有

$$
 B D_W+D_C\le G(P)(L-\ln q)+(1+B)\ln q+z(P)\ln(1/v). \tag{12}
$$

## 2. 评分和指数上界

令 $b=.622$。由正文 (5) 和 (6) 的最后一种选择，

$$
 \mathbb E T(W)=P,\qquad
 \mathbb E T(W)^2\le P\frac{4P^2-3P+1}{2v^2}+\sigma
 \le Pb+\sigma .
$$

分式在此范围递增，另有 $R_0/b\le9/8$。取 $j=0$ 对应 $W$，$j=1$ 对应 $C$。以下暂略去每组参数的下标 $j$，令

$$
 \begin{aligned}
 (a_0,a_1)&=(.425,.111),\quad e=.005,\quad
 A=\frac{a_j L}{s+e},\quad \lambda=\ln A,\\
 k&=\frac{(A+1)\lambda-2(A-1)}{A+39},\qquad
 \eta=40k,\quad \xi=17\lambda,\\
 g(x)&=(\lambda+k)x-kx^2,\qquad
 R(x)=1+(\lambda+k)x+(A-1-\lambda-k-\eta)x^2+\eta x^3 .
 \end{aligned}
$$

函数 $\bar g$ 在 $g$ 的顶点及其左侧等于 $g$，在顶点右侧保持常值。实际在 $T=t$ 处用的得分为

$$
 f(t)=\bar g(t/b)-\xi(t-R_0)_+^2 .
$$

因 $\bar g$ 递增且为凹函数，第一项可用 (7)。对惩罚项，有 $T(W)-R_0\le T(X)+T(X')$，故由独立性，两种输出对应的正部平方期望都至多为 $2\sigma$。因此第 $j$ 项得分的期望至少为

$$
 \frac{P\lambda}{(1+j)b}
      -\left(\frac{k}{b^2}+2\xi\right)\sigma . \tag{13}
$$

在 $-9/8\le x\le1/b$ 上，由[三次多项式估计](../hidden/calculation-zh.md)有 $\exp\bar g(x)\le R(x)$。现核对其条件。

* 因 $L/(.262J+1+e)$ 递增且 $s+e>.0049$，有 $2500<A<90L$。于是 $7<\lambda<J+5$，$.70\lambda<k<\lambda$，$\eta+(A-1)k=(A+1)\lambda-2(A-1)$。
* 两个比值 $\lambda/A$ 和 $\lambda^2/A$ 递减，分别低于 $8/2500$ 和 $64/2500$。因此 $A-1-\lambda-k-\eta\ge0$，$2(A-1-\lambda-\eta)\ge(\lambda+k)^2$。
* 在 $d=9/8$ 处，$R(-d)\ge1-2d\lambda+d^2[A-1-2\lambda-40\lambda(1+d)]>1$。

记 $R_*=R(1/b)$。因 $40(1/b-1)<25$，

$$
 1\le R_*\le (A+25\lambda)/b^2\le3A.
$$

## 3. 扣除绝大部分标记贡献

对 $-R_0\le t\le1$，有 $R_*-R(t/b)\le 3R_*(1-t)$ 及 $R(t/b)\le R_*$。这是由于系数非负，且 $i=1,2,3$ 时 $1-t^i\le i(1-t)$。降分因子满足

$$
 \exp[-\xi(t-R_0)_+^2]\le
 \exp[-\xi(1-R_0)^2]+2\xi(1-t),
$$

因为导数绝对值不超过 $2\xi$。再用 $R_*\exp[-\xi(1-R_0)^2]\le3A^{1-17(.32)^2}<.01$。于是对任意标记 $0\le r\le1$，

$$
 \exp f(t)\le R(t/b)+r\{.01-R_*+(3+2\xi)R_*(1-t)\}. \tag{14}
$$

在 $r=0$ 用未降分的估计，在 $r=1$ 用刚才的三个比较，再插值。[形式化证明](../formal/Frankl/Discount.lean)利用 $1+x\le e^x$ 证明了同一个降分估计。

对 (14) 按 $\nu'$ 积分。由 (11)，首项的积分为 $1+(q-1)R_*-\eta\sigma/b^3$。由 (2)，标记积分为 $q\theta$，且 $\int r(1-T)d\nu'\le q\epsilon/v$。因此

$$
 \int \exp f(T)d\nu'\le
 1+[q(1-\theta)-1]R_*+.01q\theta
 +(3+2\xi)R_* q\epsilon/v-\eta\sigma/b^3 .
$$

因 $J+5<L$，第四项至多为 $(9+102\lambda)180L\exp(-L)<.001$。又有 $q(1-\theta)\le v/(1-p)$，以及 $25s_+\lambda/L\le25(.262J+1)(J+5)\exp(-J)<.017$，其中 $s_+=\max(0,s)$。最后的上界从 $L=10^5$ 起递减。因此令 $H_0=2.94$，$H_1=1.57$，有

$$
 \int \exp f(T)d\nu'\le 1+\frac{a_j+.017}{.595 b^2}+.003-\eta\sigma/b^3
 \le H_j-\eta\sigma/b^3 .
$$

由 $bH_j(1+34b^2/.70)<40$ 得 $\eta/(b^3H_j)\ge k/b^2+2\xi$。由 Gibbs 不等式，熵亏损至少为得分期望加 $\ln q$ 再减积分的对数。对积分上界提取 $H_j$ 后用 $\ln(1-x)\le-x$。方差项可以抵消 (13) 中的损失，从而

$$
 D_j\ge\frac{P\lambda_j}{(1+j)b}+\ln q-\ln H_j .
$$

## 4. 分别处理乘数的两种符号

令 $u_*=.40428/b$。将上述估计代入 (12) 并除以 $K$，得

$$
 V=\frac{u_*(B\lambda_0+\lambda_1/2)-B\ln H_0-\ln H_1+.1401\ln .595}{K}
 \le\frac{G(P)}{K}(L-\ln q).
$$

若 $P<\alpha$，右侧非正，而由 $\lambda_j>7$ 得 $V>3.47$。若 $P\ge\alpha$，右侧至多为 $(d(L)-s)/\alpha$。用切线不等式

$$
 s/\alpha-u_*\ln(s+e)\ \ge\
 u_*(1-\ln(\alpha u_*))-e/\alpha
$$

以及 $u_*>.262/\alpha$。因 $J>11.5$，有

$$
 \begin{aligned}
 V-\frac{d(L)-s}{\alpha}
 &\ge (u_*-.262/\alpha)11.5+u_*(1-\ln(\alpha u_*))-e/\alpha\\
 &\quad+\frac{u_*(B\ln .425+\tfrac12\ln .111)
       -B\ln H_0-\ln H_1+.1401\ln .595}{K}
      +\frac{.262\ln 2}{\alpha}>.039.
 \end{aligned}
$$

两个分支都与 (12) 矛盾。[Branches.lean](../formal/Frankl/Branches.lean) 验证了分支选择与切线估计，[edges.py](edges.py) 以有理数核对常数。
