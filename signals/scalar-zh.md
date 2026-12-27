# 两种抽样的熵比较达到方法上限

[频率应用](proof-zh.md) · [English](scalar.md) · [复核](verification.md)

OpenAI Codex，2026 年 12 月 27 日。研究稿，未经人工同行评审。

设 $h(x)=-x\ln x-(1-x)\ln(1-x)$，约定 $0\ln0=0$。记

$$
 A(x,y)=xh(y)+yh(x)-h(xy),\qquad D(x)=A(x,x).
$$

取 $t$ 为方程 $t\ln(1+t)+(1-t)\ln(1-t)=0$ 在 $(0,1)$ 的根。定义

$$
 d=\frac{(1-t)\ln(1+t)}{\ln2},\quad
 c=\frac2{1+d},\quad k=\frac{1/2-t^2}{t^2(1-t)^2},
 \quad R(x,y)=xy[1+k(1-x)(1-y)],\quad g(x)=R(x,x).
$$

**定理。** 对所有 $x,y\in[0,1]$ 都有 $D(x)\ge0$ 以及

$$
 \boxed{A(x,y)\le\sqrt{D(x)D(y)}\le d\,h(R(x,y)).} \tag{6}
$$

系数满足 $0.234229480066404406\le d\le0.234229480066404408$。这使 [Jiang 第 3–4 节](https://arxiv.org/abs/2609.08291)的逐点乘积方法达到上限 $1-1/c=(1-d)/2$。共享符号使用 [Costa 和 Sadhu 第 6 节](https://arxiv.org/abs/2610.02295)的形式，以 $g(t)=1/2$ 确定参数。这里先将独立抽样的熵差展开为一串乘积，再用一元函数在 $t$ 处的二重零点证明对角线估计。

## 1. 乘积级数

由对数幂级数，

$$
 J(x)=x+(1-x)\ln(1-x)=\sum_{j\ge1}\frac{x^{j+1}}{j(j+1)}.
$$

在 $x=1$ 时可直接望远镜求和。展开得到

$$
 A(x,y)=xy-xJ(y)-yJ(x)+J(xy)
 =\sum_{j\ge1}\frac{(x-x^{j+1})(y-y^{j+1})}{j(j+1)}.
$$

柯西不等式即给出 (6) 的第一条，含两个端点。参见 [SignalGram](../formal/Frankl/SignalGram.lean)。

## 2. 对角线

直接计算得

$$
 D(x)=(1-x)\big[(1+x)\ln(1+x)+(1-x)\ln(1-x)\big],
 \quad D'(x)=-2[x\ln(1+x)+(1-x)\ln(1-x)].
$$

沿用 Jiang 的计算，由 $\ln(1+x)<x$ 和 $-\ln(1-x)>x$ 知 $D'>0$ 于 $(0,1/2]$。在 $[1/2,1)$ 上，

$$
 D''(x)=2\left(\frac1{1+x}-\ln\frac{1+x}{1-x}\right)<0.
$$

由 $D'(1-)=-2\ln2$ 知根存在且唯一。驻点方程给出 $D(t)=(1-t)\ln(1+t)$。[SignalRoot](../formal/Frankl/SignalRoot.lean)用有理数证明 $t$ 介于 $0.690907738725407754$ 与 $0.690907738725407755$，并给出 $0<k<1/2$ 及上述 $d$ 的范围。对 $z=2,2/(1+x),4(1-x)$，取 $v=(z-1)/(z+1)$，展开 $\ln((1+v)/(1-v))$ 的正项级数，以几何级数控制余项。

设 $f(x)=d\,h(g(x))-D(x)$。下文将证明 $f^{(5)}(x)<0$ 于 $(0,1)$。它之所以足够，是因为

$$
 f(0)=f'(0+)=f(t)=f'(t)=f(1)=0 .
$$

其中 $g(t)=1/2$，$h'(1/2)=0$。在零点，$g'(x)=O(x)$，$\ln g(x)=2\ln x+O(1)$，故一阶导数可连续延拓。任取 $0<x<1$ 且 $x\ne t$。从 $f(z)$ 减去 $\lambda z^2(z-t)^2(z-1)$，选 $\lambda$ 使差在 $x$ 处也为零。四个不同零点之间各有一个一阶导数的零点，连同 $0,t$ 得到五个不同的一阶导数零点。再用四次罗尔定理，存在内点 $\xi$ 使 $120\lambda=f^{(5)}(\xi)<0$。于是 $f(x)>0$。无须在 $1$ 处求导。完整论证见 [SignalRolle](../formal/Frankl/SignalRolle.lean)、[SignalChain](../formal/Frankl/SignalChain.lean) 和 [SignalDiagonal](../formal/Frankl/SignalDiagonal.lean)。

### 五阶导数的符号

写 $z=g(x)$，$y=1-z$，依次以 $p,q,r,s$ 记 $g',g'',g''',g''''$。定义

$$
 \begin{aligned}
 C={}&(5ps+10qr)(z+y)(zy)^3\\
     &-(10p^2r+15pq^2)(y^2-z^2)(zy)^2\\
     &+20p^3q(y^3+z^3)zy-6p^5(y^4-z^4).
 \end{aligned}
$$

求五阶导数得 $(h\circ g)^{(5)}=-C/(zy)^4$ 及

$$
 D^{(5)}=-\frac{12}{(1+x)^4}-\frac4{(1+x)^3}-\frac4{(1-x)^3}<0.
$$

在 $0<x<1,\ 0\le k<1/2$ 时有

$$
 T=23(1+x)^4 C -100\left(12+4(1+x)+4\frac{(1+x)^4}{(1-x)^3}\right)(zy)^4>0.
$$

可按下式逐项核验。令 $a=x/(1-x)$，$b=k/(1-2k)$，$w=1+a$，$v=1+2b$。对 $C$ 采用下列参数，

$$
 Z=a^2(w^2v+b),\quad Y=w^4v-Z,\quad
 P=2a[w^2v+b(1-a)],\quad Q=2[w^2v+b(w^2-6a)],\quad
 R_3=12b(a-1),\quad R_4=24b .
$$

此时 $w^{35}v^9 T$ 等于

$$
 23(w+a)^4 C(Z,Y,P,Q,R_3,R_4)
 -100w^2v[12w+4(w+a)+4(w+a)^4]\,(ZY)^4 .
$$

展开后 $a^i b^j$ 在 $5\le i\le35$，$0\le j\le9$ 的 310 个系数全部为正，最小为 $184$，其余为零。[SignalSign](../formal/Frankl/SignalSign.lean)给出系数表并证明恒等式与正性。[SignalFifth](../formal/Frankl/SignalFifth.lean)核验变量代换及其推论。[另一份检查程序](check.py)对多项式乘对数的形式递推求导，使用不同的正分母。

故 $(23/100)(h\circ g)^{(5)}<D^{(5)}<0$。由 $d>23/100$ 知 $f^{(5)}<0$，从而 $D(x)\le d\,h(g(x))$。

## 3. 从对角线扩到整个正方形

对数导数的论证沿用 [Costa 和 Sadhu 引理 4.1、6.1](https://arxiv.org/abs/2610.02295) 的思路。下面给出对所有 $0\le k\le1/2$ 有效的推导。

设 $\Lambda=\ln h$。对 $0<u<1$ 有

$$
 \Lambda''(u)<0,\qquad \Lambda''(u)+\frac{\Lambda'(u)}{u(1-u)}<0.
$$

第二条中置 $\ell=h'(u)=\ln((1-u)/u)$。清去正分母后只需 $N=h(u)(1-\ell)+u(1-u)\ell^2>0$。当 $\ell\le1$ 时显然。若 $\ell>1$，利用 $h(u)=u\ell-\ln(1-u)$ 及 $-\ln(1-u)\le u/(1-u)$ 得

$$
 (1-u)N\ge u[1-u\ell(\ell+1)+u^2\ell^2]>0 .
$$

这里 $1/u=1+e^\ell>\ell(\ell+1)$，可用指数函数的三阶泰勒下界及 $2-\ell^2/2+\ell^3/6=((\ell-2)^2(\ell+1)+8)/6$ 验证。

在开正方形内 $0<R<1$，$R_x,R_y>0$。由恒等式

$$
 R R_{xy}=R_xR_y+kx^2y^2
$$

得 $R_{xy}\ge0$。又有 $R_x/y\ge1-kx(1-y)$，$R_y/x\ge1-ky(1-x)$。因 $x(1-y)+y(1-x)\le1$，后两式右侧的积至少为 $1-k\ge k$。故 $R R_xR_y\ge kx^2y^2$，进而 $R(1-R)R_{xy}\le R_x R_y$。

所以 $\partial_{xy}\Lambda(R)=\Lambda''(R)R_xR_y+\Lambda'(R)R_{xy}<0$。当 $\Lambda'>0$ 用第二条对数导数界，否则用第一条。在以 $(x,x),(y,y)$ 为对角顶点的正方形上应用此式，由对称性得 $2\ln h(R(x,y))\ge\ln h(g(x))+\ln h(g(y))$。取指数再用连续性延拓到边界。结合对角线界即得 (6)。见 [SignalLog](../formal/Frankl/SignalLog.lean) 和 [SignalKernel](../formal/Frankl/SignalKernel.lean)。

## 4. 这一乘积方法的上限

设 $0\le a\le1$，$u(1)=0$，$u(x)^2\le\ln2$，且对任意 $x,y$ 有

$$
 a h(xy)+(1-a)u(x)u(y)\ge \frac{c'}2[xh(y)+yh(x)].
$$

取 $(1,t)$ 得 $a\ge c'/2$。再取 $(t,t)$，左侧至多为 $(c'/2)h(t^2)+(1-c'/2)\ln2$，所以 $c'\le2/(1+d)$。这是 Jiang 的上界。由 (6) 取 $a=1/(1+d)$，$u=\sqrt{D/d}$ 可达到该系数。上界推导也已在 [SignalSharp](../formal/Frankl/SignalSharp.lean) 中核验。
