# The unbounded interval

[Main proof](README.md) · [中文](tail-zh.md) · [Constant checks](edges.py)

Let $L\ge10^5$, $J=\ln L$, and take $\tau=1$. Keep the notation of the main proof. Write

$$
 u=\mathbb E_U Y=1/Q,\qquad q=v/u,\qquad
 T=(S-P)/v=1-Y/v,\qquad R_0=P/v,\qquad \sigma=\mathbb E_\mu T^2 .
$$

Use $\nu'=q U$ so $\mu=(1-T)\nu'$. Since $v=\mathbb E_U Y^2/u\ge u$, $1\le q\le 2v$. Then

$$
 \int T\,d\nu'=\int T^2\,d\nu'=q-1,\qquad
 \int (T^2-T^3)\,d\nu'=\sigma . \tag{11}
$$

## 1. The range of input means

We have $P>\alpha-1/L$. Indeed, suppose $P<\alpha$. In (4) use $D\le\ln Q\le\ln2$, $J_I\le\ln Q-D$, $z<.235$, $w<.34$ and nonnegativity of both output deficits. This gives

$$
 (\alpha-P)L\le\frac{(1-\alpha)(1+B+.34)\ln2}{K}\frac L{L-\ln2}<1.
$$

By (3), with $s=L(p-P)$,

$$
 \begin{gathered}
 -5L\epsilon\le s\le .262J+1,\quad
 .40428<P<.40434,\quad v>.595,\quad R_0<.68,\quad q\theta<.2,\\
 z(P)<.1401,\quad w(P)=0 .
 \end{gathered}
$$

Use $\epsilon=e^{-L}\le24/L^4$, $d(L)\le .262(J-\ln 2)$ and that $J/L$ decreases here. Replace $\ln Q=\ln q-\ln v$ and $\mathbb E_\mu\ln F=\ln v+\mathbb E_\mu\ln(1-T)$ in (4). Since $\mathbb E_\mu T=0$ and $\beta>0$,

$$
 B D_W+D_C\le G(P)(L-\ln q)+(1+B)\ln q+z(P)\ln(1/v). \tag{12}
$$

## 2. Scores and a majorant

Let $b=.622$. From (5) and the last choice in (6) in the main proof,

$$
 \mathbb E T(W)=P,\qquad
 \mathbb E T(W)^2\le P\frac{4P^2-3P+1}{2v^2}+\sigma
 \le Pb+\sigma .
$$

The fraction is increasing in this range, and $R_0/b\le9/8$. Use $j=0$ for $W$ and $j=1$ for $C$. For each set of parameters suppress $j$ on the right and put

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

Let $\bar g$ agree with $g$ up to its vertex and be constant beyond it. Our actual test at $T=t$ is

$$
 f(t)=\bar g(t/b)-\xi(t-R_0)_+^2 .
$$

Because $\bar g$ is concave increasing, (7) applies to the first term. For the penalty, $T(W)-R_0\le T(X)+T(X')$, hence the expected squared positive part for either output is at most $2\sigma$ by independence. Consequently the expected test for output $j$ is at least

$$
 \frac{P\lambda}{(1+j)b}
      -\left(\frac{k}{b^2}+2\xi\right)\sigma . \tag{13}
$$

The [cubic estimate](../hidden/calculation.md#1-polynomial-bound-for-the-exponential) gives $\exp\bar g(x)\le R(x)$ for $-9/8\le x\le1/b$. Here are the checks of its hypotheses.

* $2500<A<90L$, since $L/(.262J+1+e)$ increases and $s+e>.0049$. Hence $7<\lambda<J+5$, $.70\lambda<k<\lambda$ and $\eta+(A-1)k=(A+1)\lambda-2(A-1)$.
* The ratios $\lambda/A$ and $\lambda^2/A$ decrease and are below $8/2500$ and $64/2500$. Thus $A-1-\lambda-k-\eta\ge0$ and $2(A-1-\lambda-\eta)\ge(\lambda+k)^2$.
* At $d=9/8$, $R(-d)\ge1-2d\lambda+d^2[A-1-2\lambda-40\lambda(1+d)]>1$.

Write $R_*=R(1/b)$. Using $40(1/b-1)<25$,

$$
 1\le R_*\le (A+25\lambda)/b^2\le3A.
$$

## 3. Removing almost all of the marked contribution

For $-R_0\le t\le1$ we have $R_*-R(t/b)\le 3R_*(1-t)$ and $R(t/b)\le R_*$ by nonnegativity of the coefficients and $1-t^i\le i(1-t)$ for $i=1,2,3$. The damping factor satisfies

$$
 \exp[-\xi(t-R_0)_+^2]\le
 \exp[-\xi(1-R_0)^2]+2\xi(1-t)
$$

by the derivative bound $2\xi$ on this interval. Also $R_*\exp[-\xi(1-R_0)^2]\le3A^{1-17(.32)^2}<.01$. Thus for any mark $0\le r\le1$,

$$
 \exp f(t)\le R(t/b)+r\{.01-R_*+(3+2\xi)R_*(1-t)\}. \tag{14}
$$

Use the undiscounted estimate at $r=0$ and the last three comparisons at $r=1$, then interpolate. The [formal proof](../formal/Frankl/Discount.lean) uses $1+x\le e^x$ in place of the derivative bound.

Integrate (14) against $\nu'$. By (11), the integral of the first term is $1+(q-1)R_*-\eta\sigma/b^3$. By (2), the mark integral is $q\theta$ and $\int r(1-T)d\nu'\le q\epsilon/v$. Hence

$$
 \int e^{f(T)}d\nu'\le
 1+[q(1-\theta)-1]R_*+.01q\theta
 +(3+2\xi)R_* q\epsilon/v-\eta\sigma/b^3 .
$$

The fourth term is at most $(9+102\lambda)180L e^{-L}<.001$ using $J+5<L$. Also $q(1-\theta)\le v/(1-p)$ and $25s_+\lambda/L\le25(.262J+1)(J+5)e^{-J}<.017$, where $s_+=\max(0,s)$. The last bound decreases from $L=10^5$. Therefore, with $H_0=2.94$, $H_1=1.57$,

$$
 \int e^{f(T)}d\nu'\le 1+\frac{a_j+.017}{.595 b^2}+.003-\eta\sigma/b^3
 \le H_j-\eta\sigma/b^3.
$$

We have $bH_j(1+34b^2/.70)<40$, so $\eta/(b^3H_j)\ge k/b^2+2\xi$. The Gibbs lower bound on the deficit is the expected score plus $\ln q$ minus the log integral. Use $\ln(1-x)\le-x$ after extracting $H_j$. The variance term covers the loss in (13), giving

$$
 D_j\ge\frac{P\lambda_j}{(1+j)b}+\ln q-\ln H_j .
$$

## 4. Both signs of the multiplier

Set $u_*=.40428/b$. Inserting the last estimates in (12) and dividing by $K$, we obtain

$$
 V=\frac{u_*(B\lambda_0+\lambda_1/2)-B\ln H_0-\ln H_1+.1401\ln .595}{K}
 \le\frac{G(P)}{K}(L-\ln q).
$$

For $P<\alpha$ the right side is nonpositive, while $\lambda_j>7$ gives $V>3.47$. For $P\ge\alpha$ the right side is at most $(d(L)-s)/\alpha$. Use the tangent inequality

$$
 s/\alpha-u_*\ln(s+e)\ \ge\
 u_*(1-\ln(\alpha u_*))-e/\alpha
$$

and $u_*>.262/\alpha$. Since $J>11.5$, it follows that

$$
 \begin{aligned}
 V-\frac{d(L)-s}{\alpha}
 &\ge (u_*-.262/\alpha)11.5+u_*(1-\ln(\alpha u_*))-e/\alpha\\
 &\quad+\frac{u_*(B\ln .425+\tfrac12\ln .111)
       -B\ln H_0-\ln H_1+.1401\ln .595}{K}
      +\frac{.262\ln 2}{\alpha}>.039.
 \end{aligned}
$$

Both cases contradict (12). See [Branches.lean](../formal/Frankl/Branches.lean) for the split and tangent, and [edges.py](edges.py) for the rational checks of the constants.
