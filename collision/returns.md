# How much of a return can be recovered from the union?

[中文](returns-zh.md) · [Main proof](README.md) · [Labels](labels.md) · [Clipped entropy](clipped.md)

Use the laws $\nu,\mu$, label $I$, score $S$ and distance $d_w$ in [`3 of the main proof](README.md). Consider the **unmarked experiment with both switches on**. Given

$$
 B=(I,I',W),\qquad W=X\cup Y,
$$

independently draw two returns $(X,Y),(X',Y')$. We reuse letters since each return has the original input law after forgetting the record. There are no coordinate marks or reports in $B$. Put $\varepsilon=12/J$. For $A=X,Y$, define

$$
 D_A=\{\min(d_w(A,X'),d_w(A,Y'))>\varepsilon\},
 \qquad C_A=D_A^{\,c}.
$$

We will show

$$
 \frac{\Pr(D_X)+\Pr(D_Y)}2\ge .62-o(1). \tag{R1}
$$

This is the probability that a uniformly selected first row is **far from both** rows of the other return. Then both cross unions using that row will usually be in the rare region of the main proof. We use (R1) only for the unmarked experiment.

## 1. An arbitrary short projection

Put $k=\lfloor J^{3/2}\rfloor$. Read a fixed list $T$ of $k$ columns, allowing repetitions. Repetitions leave the entropy of the projection unchanged. Write

$$
 a=H(X_T),\quad a_0=H(X_T\mid I),\quad
 w_T=H(W_T),\quad A_0=H(X_T,Y_T\mid B).
$$

Take a common $\eta=O(J)$ dominating $L-M$ and $(P-\alpha)_+M/\alpha$. We have $a-a_0\le I(X;I)\le L-M$ by data processing. Use the fine labels in [`4 of the label argument](labels.md), and write $H'=M-a_0$ and $U',V'$ for the two output entropies there. By (3),

$$
 b_0(H'-U')+(H'-V')\le K\eta,\qquad
 U'\le L-w_T,\quad V'\le(H'+L-w_T)/2.
$$

The ordinary union depends only on the original inputs, regardless of the marking scheme. Thus $U'=H(W\mid I,I',X_T,Y_T)$. The chain rule gives

$$
 A_0=2a_0+U'-U\ \ge\ w_T-5\eta. \tag{R2}
$$

Indeed, substitute the bound on $V'$ to obtain
$b_0(H'-U')\le K\eta+(L-H'-w_T)/2$. Then use $U'\le L-w_T$ to get $w_T\le L-H'+\eta$. Now

$$
 \begin{aligned}
 w_T-A_0
 &\le (w_T-a_0)+(L-M)
   +\frac{K\eta+((L-M)-(w_T-a_0))/2}{b_0}\\
 &\le 2\eta+\eta+\frac{(K-1/2)\eta}{b_0}=4\eta .
 \end{aligned}
$$

The first expression is increasing in $w_T-a_0\le2\eta$. The looser $5\eta$ in (R2) suffices. See [Lean](../formal/Frankl/Collision.lean) for the linear combination.

At step $j$ with column $i$, let $Z_j$ be the forecast probability of $X_i=0$ given only the previously read bits of $X$. Put

$$
 e_j=\mathbb E h(Z_j),\quad f_j=\mathbb E h(Z_j\widetilde Z_j),\quad
 m_j=\mathbb E\min(h(Z_j),d),\qquad
 R=\sum_{j=1}^k(f_j-e_j).
$$

Here $\widetilde Z_j$ is the independent copy from $Y$ in the same return and $d=.206$. The two pasts determine the past of the union. Hence $a=\sum e_j$ and $w_T\ge\sum f_j=a+R$. In particular $A_0\ge a+R-5\eta$.

## 2. Small weight on columns with low clipped entropy

For any preceding list of length at most $k$, let $Q$ be the corresponding bit string of $X$. For every column compute the mean clipped entropy given $Q$, and let $T_0$ be the set of those with value below $\beta d$, where $\beta=.62$. By $P\le\alpha+O(J/L)$, all omission probabilities eventually exceed $.595699$. Read $T_0$ with $Q$ also given. Mean clipped entropy does not increase under further conditioning, so the first part of the [clipped entropy lemma](clipped.md) applies at each step. This gives

$$
 H(W_{T_0})\ge\kappa H(X_{T_0}\mid Q)
 \ge\kappa(H(X_{T_0})-k\ln2),\qquad \kappa=1.00001 .
$$

The second row uses its own side information. The two rows remain independent. By (4) in the main proof, $H_\mu(X_{T_0})=O(k+J)$. The proof of (7) gives $H_\nu(X_{T_0})\le12H_\mu(X_{T_0})+O(J)$. By (8),

$$
 w(T_0)=O((k+J)/J^2)=o(1)
$$

uniformly in the preceding list. Now draw the whole list independently of the rows, each position independently from $w$. The expected number of positions where the second part of the [clipped entropy lemma](clipped.md) might fail is $o(k)$. Let $\mathbb E_T$ denote averaging over the list, and $p_j=\Pr_\mu(X_i=1)$ the marginal at its $j$-th position. We obtain

$$
 \mathbb E_T\left[R+\sum_j p_jm_j\right]\ge
 \beta d\,k\alpha-o(k). \tag{R3}
$$

All per-position quantities are bounded and $\mathbb E_Tp_j=\mathbb E_\mu S=\alpha+o(1)$ by (9).

## 3. A near match in the other return

Let $F=(\mathbf1_{C_X},\mathbf1_{C_Y})$. We first show that

$$
 \mathbb E_T[\Pr(C_X) H(X_T\mid B,F,C_X)]=o(k). \tag{R4}
$$

A zero-probability event contributes zero. The two returns are independent given $B$, so the conditional mutual information between their traces given $B,F$ is at most $H(F)\le\ln4$. Indeed, appending $F$ to one side increases mutual information by at most $H(F)$. This bound is averaged over the flags. Thus giving both second traces in (R4) costs at most $\ln4$. On $C_X$ spend another $\ln2$ to specify a near match. Use its trace to predict $X_T$. Given the rows and the selected match, the independent list has at most $k\varepsilon$ errors in expectation. By subadditivity and concavity the average entropy of the error vector is at most $k h(\varepsilon)=o(k)$. The same holds for $Y$.

## 4. Deducting predictable information from both rows

For a fixed list, abbreviate the two current bits and their union at position $j$ by $x=X_i,y=Y_i,z=x\vee y$, and their combined pasts by $H_j$. Before giving $F$, independence of the rows gives

$$
 H(x,y\mid z,H_j)=2e_j-f_j .
$$

After giving $F$, work separately at each value and then average. On $C_X$, the joint entropy given $B,H_j,F$ is at most $H(x\mid B,H_j,F)$ plus $H(y\mid x,z,H_j,F)$. Thus compared to $H(x,y\mid z,H_j,F)$ we can deduct at least $H(x\mid y,z,H_j,F)$ up to the first error term. Likewise on $C_Y$. When both events hold we can deduct both terms since

$$
 H(x\mid y,z,H_j,F)+H(y\mid x,z,H_j,F)
 \le H(x,y\mid z,H_j,F).
$$

In that case we keep only the two individual prediction errors. If neither holds use that $B$ includes $z$. After summation the chain rule and (R4) bound the error terms.

Write $c_{Xj}$ for the first-row deduction averaged over flags. When $y=0$ the union bit determines $x$, and when $y=1$ it gives no additional information. Therefore

$$
 c_{Xj}=\mathbb E[\mathbf1_{C_X}y\,h(\Pr(x=0\mid y,H_j,F))].
$$

Dropping $F$ from the forecast would give $Z_j$. This replacement costs $o(k)$ in total. Indeed

$$
 \sum_j I(x;F\mid y,H_j)\le\sum_j I((x,y);F\mid H_j)\le\ln4.
$$

Pinsker's inequality and Cauchy–Schwarz give mean absolute change $O(k^{-1/2})$ in the forecasts, and $h$ is uniformly continuous. Hence

$$
 \sum_j c_{Xj}
 \ge \sum_j p_jm_j
       -d\sum_j\Pr(D_X,\ Y_i=1)-o(k).
$$

Here we clip $h$ down to $\min(h,d)$ and use independence of $Z_j$ and $y$. The other deduction $c_{Yj}$ uses $D_Y,\ X_i=1$ in the same way.

Finally average over the list. By (9),

$$
 \mathbb E_T\sum_j\Pr(D_X,\ Y_i=1)
 =k\mathbb E[\mathbf1_{D_X} S(Y)]
 =k\alpha\Pr(D_X)+o(k),
$$

which needs no independence between $D_X$ and $Y$. Likewise for the other row. Introducing the flags costs at most $\ln4$. Sum the conditional entropies over positions and drop $F$ from the baseline to get

$$
 \mathbb E_T A_0
 \le\mathbb E_T\left[a-R-2\sum_j p_jm_j\right]
   +d k\alpha(\Pr(D_X)+\Pr(D_Y))+o(k).
$$

Together with `1 and $J=o(k)$ this yields

$$
 2\mathbb E_T\left[R+\sum_j p_jm_j\right]
 \le d k\alpha(\Pr(D_X)+\Pr(D_Y))+o(k).
$$

Insert (R3) and divide by $2dk\alpha$ to obtain (R1).
