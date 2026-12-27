# A conditional 641-member lower bound

**AI research draft without independent human peer review.** [完整中文证明](advance-zh.md) · [Earlier step](README.md) · [Program](advance.cjs) · [Output](advanced.txt)

Let $\mathcal F$ be a finite union-closed family of distinct sets with nonempty union. Under the starting results below, if every point is in strictly fewer than half the rows, then **$|\mathcal F|\ge641$** and **at least three distinct nonzero columns have degree at least 320**.

This extends the [conditional 619-member argument](proof-zh.md) by excluding all eleven odd minimal sizes from 619 through 639. It retains the 601-member and sixteen-column starting bounds from [Long, version 10](https://hexagonmath.org/pdf/2612.01184v10), Theorems 1 and 2, and the binary entropy inequality from [Chase and Lovett](https://arxiv.org/abs/2211.11689), Corollary 3.2. For additional detail see the [directional proof](directions-zh.md), [recomputed comparisons](triples-zh.md), [free-set theorem](../free/README.md) and [verification scope](verification.md). The unrestricted conjecture remains open.

Keep the tilted law, reference function, row slack and master inequality of the earlier step, changing the size interval to $[619,639]$. Write $M=639$. Place the free seven last, following any initial list of up to three active columns and the intervening columns. Here are the changes in the proof.

## Pair estimate

For half-disagreement distance $T$ between two independently sampled active columns with weights $w$, let $\mu=\mathbb ET$ and $D$ be the diameter. Distances exceeding $1/3$ form a triangle-free graph, since each row separates at most two of the three pairs. Let $u_i$ be the weight of the neighborhood of column $i$ and $\rho=\sum_i w_i u_i$. On an edge $ij$, $u_i+u_j\le1$. Summing with ordered weights $w_iw_j$ gives $2\rho^2\le2\sum_i w_i u_i^2\le\rho$. Hence $\rho\le1/2$. Use $T^2\le T/3+1_{T>1/3}D(D-1/3)$ for $D>1/3$ and also $T^2\le DT$. Together these give
$$
 \mathbb E T^2\le D\mu-(D-1/3)_+(\mu-D/2)_+.
$$
For mode 1, the improvement at a distance knot $d$ is rounded down on both incident mesh cells by using $(d-.001-1/3)_+(p_--W_+-(d+.001)/2)_+$. This preserves the earlier interpolation argument.

## Conditional output entropy

All entropies use natural logs. For the bit being read, let $a$ be an input history, $\alpha_a$ its probability and $x_a$ the probability of absence given $a$. Put $b=\sum\alpha_a h_2(x_a)$. The output bit given two independent input histories $a,a'$ has absence probability $x_ax_{a'}$. Let $J$ be the increase in its conditional entropy on retaining only the union of the two histories. Thus $J$ can be added to the earlier scalar estimate for $\Delta$ because that estimate only used the entropy given both histories.

The zero history comes only from the empty row, with mass $z=1/(mh)$, and forces absence. The histories $(0,a),(a,0),(a,a)$ give the same union $a$ for each $a\ne0$. Combining the first two terms gives mass $2z\alpha_a$ with absence probability $x_a$. The third has mass $\alpha_a^2$ with absence probability $x_a^2$. The groups are disjoint. Additional pooling cannot decrease the entropy. Since $h_2(x)+2x^2$ is concave on $[0,1]$, the entropy increase on pooling masses $r,s$ with probabilities $u,v$ is at least $2rs(u-v)^2/(r+s)$. Consequently, with $v_a=x_a(1-x_a)$,
$$
 mJ\ge 2\sum_a\frac{\alpha_a v_a^2}{1/(m\alpha_a)+h/2}.
$$
At most $m/2$ histories have $v_a>0$. Cauchy and $h_2(x)\le\log2-1/2+2x(1-x)$ give $MJ\ge (b-.194)_+^2/(1+h)$.

There is also a simultaneous bound. Number any chosen subsequence of the high-entropy bits backwards. At the history preceding bit $j$, write $t_a$ for the number of input rows and $u_a$ for the joint entropy of the last $j$ chosen bits given that history. Then $u_a\le\log\min(t_a,2^j)$ and $\sum\alpha_a u_a\ge\sum_{i=1}^j b_i$ by the chain rule and dropping intervening conditions.

Take nonnegative $\kappa,\lambda,\gamma$ and $s_1=0$, $0\le s_t\le\min(\kappa\sqrt t,\lambda/2)$ for $2\le t\le2^j$, constant thereafter. By $2v^2/D\ge4sv-2s^2D$ and $\sum_a t_a=m$, the last displayed lower bound is at least $\sum_a\alpha_a(4s_{t_a}v_a-h s_{t_a}^2)-2\kappa^2$. For $t_a>1$, $4s_{t_a}v_a\ge\lambda h_2(x_a)+s_{t_a}-\lambda\log2$. Both relevant entropies vanish for $t_a=1$. Thus
$$
 MJ_j\ge\lambda b_j+\gamma\sum_{i\le j} b_i-C_j,\qquad
 C_j=2\kappa^2+\max\left(0,\max_{2\le t\le2^j}
    \{\lambda\log2+h_+s_t^2-s_t+\gamma\log t\}\right).
$$

## Combining the bits

Use decreasing thresholds $.026,.025,.024,.022,.020,.019,.017$ when choosing the low bits backwards. Eligibility is still lost monotonically. If $r$ are selected, the others have entropy at least the next threshold in any order. For a low bit replace the old past entropy allowance by the sum of the preceding thresholds.

Let $B(b)$ be the scaled scalar gain before adding $MJ$, $H$ the uniform high-bit estimate with the single-bit improvement, and $H_*$ the minimum scalar estimate below $.450$ but above the threshold. For $l$ bits all with entropy at least $.450$, use the simultaneous estimate just proved and minimize
$$
 A_l=\sum_{i=1}^l\inf_{.450\le b\le\log2}
 \left[B(b)+(\lambda_i+\sum_{j=i}^l\gamma_j)b\right]-\sum_{i=1}^l C_i.
$$
For any $l$ high bits either this applies or at least one of them is below $.450$. Hence $T_0=0$ and $T_l=\max(lH,\min(A_l,T_{l-1}+H_*))$ give valid lower bounds. See the [dual coefficients](advance-zh.md#3-排序和高熵位合计) and `tails`.

For the low bits use $\eta=1/9$ and the earlier separation of input and output entropy. In the output norm calculation, pad the directions actually charged with dummy operations to reach $r$. Average over random orders. When there are $K$ original complete parallel edges between two blocks at the time of merging, each block norm is at least $K^{-\eta}$ times the sum on those endpoints. Monotonicity, homogeneity and superadditivity of the norm drop permit every such edge to receive this discount.

Conditional on $j$ preceding operations, put $P_t=(j)_t/(r-1)_t$ with falling factorials, taking zero if $j<t$. Another parallel edge at base distance at least $t$ lies between the same blocks with probability at most $P_t$. For $e=6,7$ complete edges, $\mathbb E K\le\min(2^j,1+(e-1)P_1)$. For five use $2P_1+P_2+P_3$ in place of $4P_1$ at the mark and $3P_1+P_2$ elsewhere by the [five-base order](directions-zh.md). The piecewise linear interpolation of the integer values of $K^{-\eta}$ is decreasing and convex. Evaluate it at the upper bound on $\mathbb E K$ and average over $j$. From eight edges on use the previous $2^{-j\eta}$ bound.

When $e=6$, retain the fifth ordinary edge after applying the four-base constraint. For $r\ge4$ add $.9w_i$ to every mark allowance. The $n-r$ marks outside the selected directions then contribute at least $16-r$ times the common nonnegative minimum of the adjusted allowance. Subtract $.9$ once, since the weights sum to one. This bookkeeping is disjoint from the improvement for high bits.

## Arithmetic and conclusion

Six [modified comparisons](advance-zh.md#5-修改后的六组比较) are checked on their full domains, keeping the original quadratic coefficients. The newer Gram tests on comparisons 88 and 89 cover narrower mean intervals. Any use is tested against the whole enclosing box. There are 1,801 final boxes after one five-way subdivision. On each box either the target is negative or each of the eight possible low-bit counts gives a gain strictly larger than the target. This excludes every odd minimum in the stated interval. The earlier parity and degree reductions then give the claimed bounds.

Run from the repository root with Node.js 18 or newer.

~~~sh
node rows/advance.cjs --exact
~~~

This includes all six revised comparisons. Reproducing the earlier steps and the external provenance is described in [verification.md](verification.md). The scalar, interval and combination checks in this step remain separate from the [Lean reductions](../formal/Frankl/TriangleBits.lean).
