# 并封闭族上的多项式与横截集投影

**AI 研究稿，未经独立人工同行评审。** [English proof](polynomial.md) · [Lean 证明](../formal/Frankl/TracePolynomial.lean) · [五点穷举](polynomial.txt) · [行数应用](residues-zh.md)

令 $\mathcal P\subseteq2^V$ 是含空集的有限并封闭族。**横截集**是一个与所有非空成员都相交的集合。最小横截集大小记为 $t$。把 $X$ 与其零一向量等同。

**投影定理。** 设 $f$ 是任意域上次数至多 $d$ 的多项式，$f(\varnothing)\ne0$。任取横截集 $T$，有

$$
 \left|\left\{X\cap T:X\in\mathcal P,\ f(X)\ne0\right\}\right|
 \ \ge\ 2^{\max(t-d,0)} . \tag{1}
$$

特别地，至少这么多行使 $f$ 非零。这个保证可达。在 $t$ 点幂集上取 $d\le t$ 个缺位指示量的乘积，恰有 $2^{t-d}$ 个非零值。定理不假设列频率或反例极小性。

当 $T$ 是最小横截集时，还有一个保持次数的构造。可以在 $T$ 上得到次数不超过 $d$ 的多项式 $G$，使 $G(\varnothing)=f(\varnothing)$，并且每个 $G(Y)\ne0$ 的模式 $Y$ 都是某个 $f(X)\ne0$ 的行留下的投影。行大小的情形可写出 $G$ 的全部一次项。

## 1. 交错求和

写 $m_S(X)=\mathbf1_{\{X\cap S=\varnothing\}}$。在零一立方体上，次数至多 $d$ 的函数可以写成 $|S|\le d$ 的 $m_S$ 的线性组合。只需把每个坐标 $x_i$ 写成 $1-(1-x_i)$，展开并利用零一变量的幂等性。

记 $\mathcal P^*=\mathcal P\setminus\{\varnothing\}$，定义

$$
 \Lambda(f)=\sum_{\mathcal B\subseteq\mathcal P^*}
 (-1)^{|\mathcal B|} f\left(\bigcup\mathcal B\right).
$$

空子族的并取空集。并封闭性保证所有被求值的集合都属于 $\mathcal P$。关键等式是

$$
 \Lambda(m_S)=\mathbf1_{\{S\text{ 是横截集}\}} . \tag{2}
$$

若 $S$ 是横截集，只有空子族有贡献。否则固定一个与 $S$ 不交的非空行，将含它和不含它的子族配对，两个函数值相同，符号相反。于是 $\Lambda$ 在次数严格小于 $t$ 的函数上为零。这也说明只在空行处取 1 的指示函数在 $\mathcal P$ 上的最小表示次数恰为 $t$。

## 2. 只计互异投影

按并集在 $T$ 上的投影分组，令

$$
 a(Y)=\sum_{\substack{\mathcal B\subseteq\mathcal P^*\\
  (\bigcup\mathcal B)\cap T=Y}}
 (-1)^{|\mathcal B|} f\left(\bigcup\mathcal B\right).
$$

因为 $T$ 是横截集，$a(\varnothing)=f(\varnothing)$。每个非零的 $a(Y)$ 都有至少一项非零。对 $S\subseteq T$ 且 $|S|<t-d$，有

$$
 \sum_{Y\cap S=\varnothing}a(Y)=\Lambda(fm_S)=0 . \tag{3}
$$

下面证明一个立方体上的计数事实。若非零函数 $a$ 对所有 $|S|<k$ 都满足左边为零，则它至少有 $2^k$ 个非零值。对 $k$ 归纳。$k=0$ 显然。$k>0$ 时取 $S=\varnothing$，总和为零，非零值至少有两个。在两个相应模式不同的一列上分成取零和取一两部分。对 $|S|<k-1$，给 $S$ 加上这列可知取零部分仍满足消去条件，再用原式相减可知取一部分也满足。两部分各至少有 $2^{k-1}$ 项非零。应用于 (3) 即得 (1)。

[SignedSupport.lean](../formal/Frankl/SignedSupport.lean)证明计数事实。[TracePolynomial.lean](../formal/Frankl/TracePolynomial.lean)用缺位单项式定义次数，证明其加法、乘法规则、交错求和与 (1)。其中 `patterns` 允许 $T$ 大于最小横截集。

## 3. 最小横截集上的多项式

现在令 $|T|=t$。设 $G(Y)=(-1)^{|Y|}a(Y)$。在 $T$ 点立方体上用通常的正位单项式写 $G$。对 $U\subseteq T$，单项式 $\prod_{i\in U} x_i$ 的系数为

$$
 \begin{aligned}
 c_U
 &=\sum_{Y\subseteq U}(-1)^{|U|-|Y|}G(Y)\\
 &=(-1)^{|U|}\Lambda\left(fm_{T\setminus U}\right).
 \end{aligned} \tag{4}
$$

第一式是子集格上的反演。把这些系数对 $U\subseteq Y$ 求和时，除 $G(Y)$ 外的各项均因正负配对抵消。若 $|U|>d$，则 $d+|T\setminus U|<t$，所以 $c_U=0$。这就给出了所述多项式。见[反演及次数截断](../formal/Frankl/TraceTransform.lean)与[次数的形式化结论](../formal/Frankl/RankPolynomial.lean)。

对 $i\in T$ 定义

$$
 C_i=\{x\in V:(T\setminus\{i\})\cup\{x\}\text{ 是横截集}\}.
$$

这恰是所有满足 $X\cap T=\{i\}$ 的行的交集。删掉 $i$ 后，只有这些行需要由新点 $x$ 击中。

对缺位函数 $m_{\{x\}}$ 用 (2)、(4)，常数项为 1，$i$ 的系数是 $-\mathbf1_{\{x\in C_i\}}$。取补函数再对 $x\in V$ 求和可知，若 $f(X)=|X|$，则

$$
 G(Y)=\sum_{i\in Y}|C_i|. \tag{5}
$$

由此对**每个** $Y\subseteq T$ 都有一行 $X$ 满足

$$
 X\cap T=Y,\qquad |X|\equiv\sum_{i\in Y}|C_i|\pmod2 .
$$

事实上，在二元域上取 $b$ 为右边的余数，对函数 $1+b-|X|$ 应用构造。在 $Y$ 上输出为 1，故有一个相应的输入非零，即有要求的奇偶性。见[交换公式](../formal/Frankl/TraceAffine.lean)和 [`parity_trace`](../formal/Frankl/RankPolynomial.lean)。

例如 $T=\{1,2\}$，族由 $13,24,25$ 生成并含空集，数字串表示点集。$C_1=13,C_2=2$。模式 $Y=2$ 需要奇数行，两个二元生成行都不行，它们的并 $245$ 恰好给出所需见证。

## 4. 余数与行数

对任意素数 $p$ 和不含零的余数集 $D\subset\mathbb F_p$，取

$$
 f(X)=\prod_{a\in D}(|X|-a).
$$

空行处非零，次数至多 $|D|$。至少 $2^{\max(t-|D|,0)}$ 个行大小在模 $p$ 后避开 $D$。特别地，至少 $2^{\max(t-1,0)}$ 个行大小为偶数，计入空行。[形式化证明](../formal/Frankl/RankPolynomial.lean)中的 `avoid_values` 适用于整环，`even_rows` 取二元域。将这个计数用于行的扩充族可得[新的内部行数证书](residues-zh.md)。

## 5. 有限核对的范围

[穷举程序](polynomial.cpp)按位掩码从大到小加入非空行，所有更大的并已经决定，最后总是保留空行。独立的权重递推取 $\mu(\varnothing)=1$，在每个非空行 $X$ 上取 $\mu(X)=-\sum_{Z\in\mathcal P,Z\subsetneq X}\mu(Z)$。这个递推等于把第一节中并恰为 $X$ 的符号项合并，因为并包含在 $X$ 中的全部项符号和对非空行 $X$ 为零。

五点的 [1,385,552 个带标号族](polynomial.txt) 共有 3,112,197 个最小横截集选择。程序逐一比较各缺位单项式的系数、交换集与交集、(5)、奇偶投影，以及 $p=2,3,5$ 且 $0<|D|<t$ 的余数计数。复算命令见[核验说明](verification.md#trace-polynomials-and-residues)。这些有限测试也核对公式的实现。一般证明不依赖这些例子。
