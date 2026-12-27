# Using the uncertainty in a support bit twice

[Main proof](README.md) · [中文](forecast-zh.md) · [Checks](verification.md)

We prove (2) of the main proof. Recall $L=\log_2 m$, the $r$ selected bits, $K=H(S)$ and $D=H(S\cup T)$. The original support law is $p$. Its symmetric matrix $R=L-W$ satisfies

$$
 0\le R\le L,\qquad R(s,s)=L,\qquad
 \mathbb E_{p,p}R\le r,\qquad
 \mathbb E_{p,p}R^2\le L(K-D+1)+r^2. \tag{9}
$$

The diagonal follows from the support of the charges. The bounds are (3) and (6). The argument below uses only the linear form of $W$, these bounds and the entropy estimate of Section 4 of the main proof.

## 1. Discarding rows of large conditional mean

Work as $r\to\infty$. The finite bound gives $L=O(r^2)$. It suffices to consider a subsequence on which $L\ge c_0 r^2$ for some fixed $c_0>0$. For large $r$ set

$$
 \epsilon=\eta=1/\ln r,\qquad \tau=r^{-1/8}.
$$

Keep supports $s$ satisfying $\mathbb E_{t\sim p}R(s,t)\le r/\epsilon$. Their original mass $a$ is at least $1-\epsilon$ by Markov. Let $\nu$ denote $p$ conditioned on them. Use the real Hilbert space of functions on the retained supports with inner product under $\nu$, and write $M f(s)=\sum_t \nu_t R(s,t)f(t)$. It is self-adjoint. With the Hilbert–Schmidt norm,

$$
 \operatorname{tr}M=L,\qquad
 \|M\|_{\rm HS}^2=\mathbb E_{\nu,\nu} R^2
   \le a^{-2}\mathbb E_{p,p}R^2,\qquad
 m_s:=M1(s)\le r/(\epsilon a). \tag{10}
$$

These identities follow by using the matrix with entries $\sqrt{\nu_s\nu_t}R(s,t)$. Let $V$ be spanned by $1$ and the selected bits, now restricted to this probability space. Its dimension is at most $r+1$. Every old absence indicator is still in $V$, even if there are new linear dependences. Since $W$ is a sum of products with an absence indicator on one side,

$$
 \langle y,Mz\rangle=0\qquad(y,z\in V^\perp). \tag{11}
$$

In particular the trace on a basis of $V$ is $L$. This statement does not require that $M$ map $V$ into itself.

## 2. Which bits remain uncertain?

Use the original order on the $r$ selected absence indicators $B_i$. Under $\nu$ put

$$
 f_i=\mathbb E_\nu[B_i\mid B_{<i}],\qquad
 v_i=\mathbb E_\nu(B_i-f_i)^2,\qquad
 J=\{i:v_i\ge\eta\},\qquad k=|J|.
$$

Extend the predictors to unseen histories with values in $[0,1]$. Under $p$ each still has squared error at most $a v_i+1-a\le v_i+\epsilon$. The optimal predictor under $p$ has no greater error. Its probability of a wrong majority guess is at most twice its squared error, by $\min(x,1-x)\le 2x(1-x)$. For $i\notin J$, concavity of $h$ bounds the **original** conditional entropy by $h(2(\eta+\epsilon))$ for large $r$, since $h(x)=h(\min(x,1-x))$. At each $i\in J$ the original entropy loss is at most $\kappa$ by (7). Thus

$$
 K-D\le \kappa k + r h(2(\eta+\epsilon))=\kappa k+o(r). \tag{12}
$$

No marginal cap on $\nu$ was assumed. The rest of the proof shows why the same $k$ also removes $k-o(r)$ terms from the trace estimate.

## 3. Orthogonal functions with small images

For $i\in J$ put $d_i=(B_i-f_i)/\sqrt{v_i}$. They have conditional mean zero given the previous bits. In particular they are orthonormal. Write $E$ for their span. For every unit $z=\sum_{i\in J}c_i d_i$ and real $t$,

$$
 \ln\mathbb E_\nu \exp(tz)\le t^2/(2\eta).
$$

Indeed $|d_i|\le1/\sqrt\eta$. Conditional on earlier bits, bounding the exponential by its chord on this symmetric interval gives a factor at most $\cosh(tc_i/\sqrt\eta)\le\exp(t^2c_i^2/(2\eta))$. Iterate and use $\sum_i c_i^2=1$.

For fixed $s$ with $m_s>0$, tilt $\nu$ by $R(s,\cdot)/m_s$. Its relative entropy in nats is at most $\ln(L/m_s)$. Jensen for the exponential, or the Gibbs inequality, shows for $t>0$ that

$$
 \frac{(Mz)(s)}{m_s}\le \frac{\ln(L/m_s)}{t}+\frac{t}{2\eta}.
$$

Apply this also to $-z$ and minimize in $t$. At $m_s=L$ take the limit $t\downarrow0$, and at $m_s=0$ use nonnegativity of $R$. The supremum over all unit $z$ is taken **separately at each $s$**. By Euclidean duality,

$$
 \sum_{i\in J}(Md_i)(s)^2\le
   \frac{2}{\eta} m_s^2\ln(L/m_s).
$$

The right side is zero when $m_s=0$. The sum is zero when $k=0$. Averaging this estimate and using $x^2\ln(1/x)\le1$ on $(0,1]$ gives

$$
 B^2:=\sum_{i\in J}\|M d_i\|^2
 \le \frac{2}{\eta}\left[\frac{r^2\ln L}{\epsilon^2 a^2}+1\right],
 \qquad B=O(r(\ln r)^2). \tag{13}
$$

This sum is unchanged under any orthonormal change of basis of $E$.

## 4. Passing from forecasts to actual support bits

Consider the orthogonal projection onto $V$ restricted to $E$. Let $z_j$, $1\le j\le k$, be an orthonormal basis of right singular vectors, with singular values $\sigma_j\in[0,1]$. Then

$$
 \prod_{j=1}^k \sigma_j\ge(2\sqrt\eta)^k. \tag{14}
$$

Indeed the $k$ by $k$ matrix of inner products of $d_i$ with $2B_l-1$, $i,l\in J$ in order, is upper triangular with diagonal $2\sqrt{v_i}$. Changing the first basis to $z_j$ preserves the absolute determinant. The new rows use only the projections of $z_j$ onto $V$, since $2B_l-1\in V$. A zero projection would give a zero row. Writing these projections as $\sigma_j u_j$ with $u_j$ orthonormal, factor out the $\sigma_j$. Each remaining column has norm at most one by Bessel's inequality. Hadamard's inequality proves (14).

At most $k\ln(1/(2\sqrt\eta))/\ln(1/\tau)=o(r)$ singular values are below $\tau$. For every other $j$ the vector $z_j/\sigma_j-u_j$ belongs to $V^\perp$. By (11),

$$
 \langle u_j,M u_j\rangle
 =\frac{2}{\sigma_j}\langle u_j,Mz_j\rangle
   -\frac{1}{\sigma_j^2}\langle z_j,Mz_j\rangle.
$$

Summing absolute values for these $j$ gives at most

$$
 (2/\tau+1/\tau^2)\sqrt k\,B
 = O(r^{7/4}(\ln r)^2)=o(r^2) \tag{15}
$$

by (13) and Cauchy–Schwarz. Equations (13) and (14) have different functions. The first controls the images of forecasts, whereas the second lets us transfer that control to most directions needed in the trace.

## 5. Taking the limit

Complete the controlled $u_j$ to an orthonormal basis of $V$. There are at most $r+1-k+o(r)$ remaining vectors. The sum of the squares of their diagonal entries is at most $\|M\|_{\rm HS}^2$. Apply Cauchy–Schwarz, then (9)–(12) and (15), to get

$$
 L\le o(r^2)+a^{-1}
 \sqrt{(r+1-k+o(r))\big[L(\kappa k+o(r))+r^2\big]} .
$$

As $a\to1$ and $L$ is between two positive multiples of $r^2$, squaring and dividing by $L$ gives

$$
 L\le \kappa k(r-k)+o(r^2)\le \kappa r^2/4+o(r^2).
$$

This proves (2). The argument also covers $k=0$ with an empty determinant of one. The proof supplies no numerical starting rank for an approximation to (2). For fixed rank use (1).

See the [verification notes](verification.md) for the parts of the argument formalized in Lean.
