# 同一个支撑位的不确定性怎样用两次

[中文主证明](proof-zh.md) · [English](forecast.md) · [核验范围](verification.md)

这里证明主文的 (2)。沿用 $L=\log_2 m$、选定的 $r$ 个位、$K=H(S)$、$D=H(S\cup T)$ 和原支撑分布 $p$。对称矩阵 $R=L-W$ 满足

$$
 0\le R\le L,\qquad R(s,s)=L,\qquad
 \mathbb E_{p,p}R\le r,\qquad
 \mathbb E_{p,p}R^2\le L(K-D+1)+r^2. \tag{9}
$$

对角线来自权重所在的支撑，其余界见 (3)、(6)。下文只用到 $W$ 的线性表示、上述估计及主文第 4 节的熵比较。

## 1. 去掉条件均值过大的支撑

让 $r\to\infty$。有限规模结论给出 $L=O(r^2)$。只需考虑存在某个固定 $c_0>0$ 使 $L\ge c_0 r^2$ 的子序列。对充分大的 $r$，取

$$
 \epsilon=\eta=1/\ln r,\qquad \tau=r^{-1/8}.
$$

保留所有满足 $\mathbb E_{t\sim p}R(s,t)\le r/\epsilon$ 的支撑 $s$。由 Markov 不等式，保留的概率 $a$ 至少为 $1-\epsilon$。令 $\nu$ 为 $p$ 在这些支撑上的条件分布。在以 $\nu$ 定义内积的实函数空间中，令 $M f(s)=\sum_t \nu_t R(s,t)f(t)$。这是自伴算子，用 Hilbert–Schmidt 范数有

$$
 \operatorname{tr}M=L,\qquad
 \|M\|_{\rm HS}^2=\mathbb E_{\nu,\nu} R^2
   \le a^{-2}\mathbb E_{p,p}R^2,\qquad
 m_s:=M1(s)\le r/(\epsilon a). \tag{10}
$$

只须写出矩阵元 $\sqrt{\nu_s\nu_t}R(s,t)$。用 $V$ 表示常数函数 $1$ 和选定的 $r$ 个位在新空间中张成的子空间，维数至多为 $r+1$。即便新增了线性相关关系，原先所有缺席指示函数仍然属于 $V$。由于 $W$ 中的每个乘积都在某一边含有一个缺席指示函数，所以

$$
 \langle y,Mz\rangle=0\qquad(y,z\in V^\perp). \tag{11}
$$

因此只对 $V$ 的一组标准正交基求对角元之和，结果就是 $L$。这里无须假定 $M$ 把 $V$ 映入自身。

## 2. 留下哪些难预测的位

按原来的次序读取选定的 $r$ 个缺席指示函数 $B_i$。在 $\nu$ 下设

$$
 f_i=\mathbb E_\nu[B_i\mid B_{<i}],\qquad
 v_i=\mathbb E_\nu(B_i-f_i)^2,\qquad
 J=\{i:v_i\ge\eta\},\qquad k=|J|.
$$

在新分布中看不到的历史上，把预测器任意延拓到 $[0,1]$ 中。在原分布 $p$ 下，该预测器的均方误差至多为 $a v_i+1-a\le v_i+\epsilon$，最优预测器的误差只会更小。按原条件分布猜较可能的值，猜错概率至多为最优均方误差的两倍，因为 $\min(x,1-x)\le 2x(1-x)$。当 $i\notin J$ 且 $r$ 充分大时，由 $h(x)=h(\min(x,1-x))$ 和凹性可知，此位在**原分布**下的条件熵至多为 $h(2(\eta+\epsilon))$。当 $i\in J$ 时，原分布中的熵损失由 (7) 至多为 $\kappa$。故

$$
 K-D\le \kappa k + r h(2(\eta+\epsilon))=\kappa k+o(r). \tag{12}
$$

这里没有假定新分布 $\nu$ 的各块频率仍不超过一半。下文说明，同一个 $k$ 在迹的估计中还能省去 $k-o(r)$ 项。

## 3. 预测误差张成的空间

对 $i\in J$ 令 $d_i=(B_i-f_i)/\sqrt{v_i}$。给定前面各位时，其条件均值为零，故这些函数构成标准正交系。令其张成空间为 $E$。对任意单位向量 $z=\sum_{i\in J}c_i d_i$ 和实数 $t$ 有

$$
 \ln\mathbb E_\nu \exp(tz)\le t^2/(2\eta).
$$

确实，$|d_i|\le1/\sqrt\eta$。给定历史后，用指数函数在这个对称区间上的弦作上界，当前因子至多为 $\cosh(tc_i/\sqrt\eta)\le\exp(t^2c_i^2/(2\eta))$。逐项使用该界，再用 $\sum_i c_i^2=1$ 即得。

固定满足 $m_s>0$ 的 $s$，按密度 $R(s,\cdot)/m_s$ 改变 $\nu$。新分布相对于 $\nu$ 以自然对数计算的相对熵至多为 $\ln(L/m_s)$。由 Jensen 不等式或 Gibbs 不等式，对 $t>0$ 有

$$
 \frac{(Mz)(s)}{m_s}\le \frac{\ln(L/m_s)}{t}+\frac{t}{2\eta}.
$$

再用于 $-z$，并对 $t$ 取下确界。$m_s=L$ 时令 $t\downarrow0$，$m_s=0$ 时用 $R$ 非负。对**每个 $s$ 分别**在所有单位向量 $z$ 上取上确界。由欧氏范数的对偶性，

$$
 \sum_{i\in J}(Md_i)(s)^2\le
   \frac{2}{\eta} m_s^2\ln(L/m_s).
$$

当 $m_s=0$ 时右边置零，$k=0$ 时左边为空和。平均上述估计，在 $(0,1]$ 上用 $x^2\ln(1/x)\le1$，得到

$$
 B^2:=\sum_{i\in J}\|M d_i\|^2
 \le \frac{2}{\eta}\left[\frac{r^2\ln L}{\epsilon^2 a^2}+1\right],
 \qquad B=O(r(\ln r)^2). \tag{13}
$$

在 $E$ 中换用任意一组标准正交基，这个和不变。

## 4. 从预测误差回到支撑位

把到 $V$ 的正交投影限制在 $E$ 上。取一组标准正交的右奇异向量 $z_j$，$1\le j\le k$，对应奇异值记为 $\sigma_j\in[0,1]$。则

$$
 \prod_{j=1}^k \sigma_j\ge(2\sqrt\eta)^k. \tag{14}
$$

按顺序把 $i,l\in J$ 对应的 $d_i$ 与 $2B_l-1$ 的内积排成 $k$ 阶矩阵。由于 $d_i$ 给定历史后的均值为零，该矩阵为上三角形，对角元为 $2\sqrt{v_i}$。把第一组向量换为 $z_j$ 保持行列式的绝对值。由于 $2B_l-1\in V$，新矩阵的各行只用到 $z_j$ 在 $V$ 上的投影。这些投影均非零，否则矩阵有零行。把投影写为 $\sigma_j u_j$，其中 $u_j$ 构成标准正交系。每行提取 $\sigma_j$ 后，由 Bessel 不等式，每列范数至多为一。由 Hadamard 不等式得 (14)。

小于 $\tau$ 的奇异值个数至多是 $k\ln(1/(2\sqrt\eta))/\ln(1/\tau)=o(r)$。对其余每个 $j$，向量 $z_j/\sigma_j-u_j$ 属于 $V^\perp$，由 (11) 有

$$
 \langle u_j,M u_j\rangle
 =\frac{2}{\sigma_j}\langle u_j,Mz_j\rangle
   -\frac{1}{\sigma_j^2}\langle z_j,Mz_j\rangle.
$$

对这些 $j$ 求绝对值之和，由 (13) 和 Cauchy–Schwarz 不等式，上界为

$$
 (2/\tau+1/\tau^2)\sqrt k\,B
 = O(r^{7/4}(\ln r)^2)=o(r^2). \tag{15}
$$

式 (13) 控制预测误差经过 $M$ 后的范数，式 (14) 保证这一估计能用于迹中需要的大部分方向。

## 5. 极限

把刚才已控制的 $u_j$ 补成 $V$ 的标准正交基。新添的向量至多有 $r+1-k+o(r)$ 个。对应的对角元平方和至多为 $\|M\|_{\rm HS}^2$。用 Cauchy–Schwarz 不等式，再代入 (9)–(12)、(15)，就有

$$
 L\le o(r^2)+a^{-1}
 \sqrt{(r+1-k+o(r))\big[L(\kappa k+o(r))+r^2\big]} .
$$

因为 $a\to1$，且 $L$ 在 $r^2$ 的两个正常数倍之间，移项平方后除以 $L$，得到

$$
 L\le \kappa k(r-k)+o(r^2)\le \kappa r^2/4+o(r^2).
$$

这证明了 (2)。当 $k=0$ 时取空行列式为一，证明仍成立。这里没有给出用小数替换 (2) 中极限的具体起算点，固定维数可用 (1)。

[核验说明](verification.md)列出了已经形式化的部分。
