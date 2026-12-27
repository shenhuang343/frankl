# 用一条切线处理一段频率内的两列分布

[证明正文](proof-zh.md) · [English](pair.md) · [Lean](../formal/Frankl/PairCurve.lean)

记 $v=1-p$，$\varphi=809/500$。定义

$$
\begin{aligned}
 I(p,d)&=(p-d)\ln(p-d)+(v-d)\ln(v-d)+2d\ln d-2p\ln p-2v\ln v,\\
 g(p,d)&=\varphi v I(p,d)-I(v^2,2vd-d^2).
\end{aligned}
$$

约定 $0\ln0=0$。第一式是两个边际概率都是 $p$、两个非对角概率都是 $d$ 的比特之间的互信息。

## 比较引理

设 $.30\le p\le q\le .46$，$0\le D\le p$，$k\ge0$，$u\ge kq(1-q)$，$G\ge\max(0,g(p,D))$。选 $q(1-q)<d_*<q$。若在 $x=q(1-q),q$ 两点都有

$$
 q(1-q)(kx-u)\ \le\ g(q,d_*)+(x-d_*)g_d(q,d_*),
 \tag{A}
$$

则 $(kD-u)p(1-p)\le G$。因此只需在上端频率检查两次，即可覆盖全部允许的 $p,D$。

## 两个导数的符号

在 $pv\le d<p$ 内令

$$
 z=v-d,\quad h=z(p-d),\quad a=v^2-z^2=d(2v-d),\quad b=1-2v^2+z^2,
 \qquad R_i=d^2/h,\quad R_o=a^2/(z^2b).
$$

因 $z>0$，$v\le .7$，分母都为正。我们有 $1\le R_o\le R_i$。第一步用 $z\le v^2$ 和 $a^2-z^2b=v^4-z^2\ge0$，第二步用

$$
 zb-(2v-d)^2(p-d)=(d-pv)(2-4p+p-d)\ge0 .
$$

求导得

$$
\begin{aligned}
 g_d&=\varphi v\ln R_i-2z\ln R_o,\\
 g_{dd}&=\varphi v\left(2/d+1/z+1/(p-d)\right)+2\ln R_o
              -(4+8z^2/a+4z^2/b).
\end{aligned}
$$

由柯西不等式，四个概率的倒数之和至少为 16。固定 $v$ 时，因 $1-2v^2>0$，末项括号随 $z^2$ 单调增加，代入 $z=v^2$ 得 $4/(1-v^2)^2$。于是 $g_{dd}\ge16\varphi v-4/(1-v^2)^2\ge0$。最后一步在 $[.54,.60]$ 和 $[.60,.70]$ 上分别给 $v$ 与 $1-v^2$ 取下界即可。

再固定 $d$ 对 $p$ 求导，得到

$$
 g_{dp}=2\ln R_o-\varphi\ln R_i+T-\frac{\varphi v(1-2p)}h,
 \qquad T=-4+\frac{4z(2v-z)}b+\frac{8z}{2v-d}.
$$

两个对数项之和至多为 $.382\ln R_i\le .191(R_i-1/R_i)$。后一步对 $x\ge1$ 时的 $x-1/x-2\ln x$ 求导即可。用 $d^2-h=d-pv$ 化简，再把 $g_{dp}$ 的这个上界乘 $d^2hb(2v-d)$ 并取相反数，得到

$$
 M=\big(\varphi v(1-2p)d^2-.191(d-pv)(d^2+h)\big)b(2v-d)
       -d^2h\big(-4b(2v-d)+4z(2v-z)(2v-d)+8zb\big).
$$

下面两种方法都验证了 $M\ge0$，从而 $g_{dp}\le0$。

* 令 $d=pv+tp^2$，其中 $0\le t\le1$。[PairSign.lean](../formal/Frankl/PairSign.lean) 中的 `expansion` 由环恒等式把 $400^8(1000M)$ 写成 $p^4$ 乘以关于 $50p-15,23-50p,t,1-t$ 的多项式。四个量都非负，63 项的系数均为正整数。
* 独立地再令 $p=.3+.16x$。所得多项式对 $x,t$ 的次数分别不超过 $12,6$。[edges.py](edges.py) 在 $(i/12,j/6)$ 上用逐次差分沿两坐标插值，再转换为 Bernstein 基。记 $B_{n,r}(x)=\binom nr x^r(1-x)^{n-r}$，转换公式为 $x^i=\sum_{r=i}^n\binom ri B_{n,r}(x)/\binom ni$。91 个系数全为正，最小值为 $24008477976163468557/30517578125000000000000$。

## 从上端频率推回整段

在 $d=pv$ 处，两个输入比特独立，两个输出比特也独立，$g(p,pv)=g_d(p,pv)=0$。凸性给出 $g(p,d)\ge0$，由连续性可取到 $d=p$。

若 $D\le q(1-q)$，由 $G\ge0$ 已得结论。否则对 $q(1-q)\le x<D$，在 $p\le r\le q$ 上恒有 $r(1-r)\le x<r$，故 $g_d(p,x)\ge g_d(q,x)$。于是 $g(p,x)-g(q,x)$ 从非负初值开始单调不减。由连续性得 $g(p,D)\ge g(q,D)$，包含 $D=p$。右侧由凸性不低于相应切线，且 (A) 两端都是仿射函数，所以在 $D$ 处也成立。若 $kD-u>0$，再用 $p(1-p)\le q(1-q)$ 即可。若 $kD-u\le0$，只需 $G\ge0$。

`Frankl.PairCurve.transfer` 在实数上证明了这个蕴含。其前提包括 (A) 和 $G$ 的两个下界。证书单独检查 (A)，正文从熵不等式推出 $G$ 的下界。
