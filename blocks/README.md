# How many rows can a partition into deficient blocks support?

[中文证明](proof-zh.md) · [Asymptotic proof](forecast.md) · [Tests and formal scope](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

Let $\mathcal F$ be a union-closed family of $m$ distinct finite sets with nonempty union. Partition the union into $b$ nonempty blocks. For a uniformly sampled row $X$ write $S$ for the set of blocks that it meets. Let $r$ be the affine dimension over $\mathbb R$ of the possible indicator vectors of $S$. Use **bits** throughout, with $h$ denoting binary entropy. Put

$$
 L=\log_2 m,\qquad \kappa=1-h(1/4)=\tfrac34\log_2 3-1 .
$$

**Theorem.** If each block meets at most half the rows, then $1\le r\le b$ and

$$
 \boxed{\quad L\le\kappa r^2+r\log_2 6.\quad} \tag{1}
$$

Along any such sequence with $r\to\infty$,

$$
 \boxed{\quad \limsup \frac{L}{r^2}\le\frac{\kappa}{4}
      =0.04718046888\ldots .\quad} \tag{2}
$$

In a strict counterexample to Frankl, let $b$ count the distinct **inclusion-maximal** nonzero incidence columns. Assign each point to a maximal column containing its column, with a representative in each block. A row meets that block exactly when it contains the representative. Thus (1) holds with $b$ replacing $r$. In every growing sequence of strict counterexamples,

$$
 \liminf\frac{b}{\sqrt{\log_2 m}}\ge\frac2{\sqrt{\kappa}}>4.6038.
$$

The same statement holds with a weak cap of one half. The number of points within each block is unrestricted. This lower bound on the number of maximal columns complements an [upper bound on all distinct columns](../columns/README.md).

| $b$ | Earlier upper bound on $L$ | Upper bound from (1), rounded up |
|---:|---:|---:|
| 10 | 110 | 44.73 |
| 16 | 272 | 89.68 |
| 50 | 2,550 | 601.06 |
| 100 | 10,100 | 2,145.72 |

[Long's rank argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/support-rank.md) gives $L\le (r+1)H(S)\le r(r+1)$. We keep his first inequality when it is stronger. The new proof counts the available rows at **each output support**, then uses conditional forecasts to reduce the dimension in the second moment estimate. No numerical resampling estimate or small-ground theorem enters. These bounds do not exclude a counterexample with ten maximal columns.

## 1. Projections retained by a union

Let $G$ be the family of supports, $t_s$ the number of rows of support $s$, and $p_s=t_s/m$. Let $T$ be an independent copy of $S$, $U=S\cup T$ and

$$
 K=H(S),\qquad D=H(U),\qquad \ell_s=-\log_2 p_s .
$$

Since the support map preserves unions, $U\in G$. A constant support would meet some block in every row, so $r\ge1$. Fix $r$ coordinates whose indicators, with the constant function, span the restrictions to $G$ of all affine functions. Such a list exists by the definition of affine dimension. These bits identify every support, hence $|G|\le 2^r$, $K\le r$, and the same list suffices for $U$.

Given $S=s$, read the actual contents of all blocks in a fixed order. Let $w_i(s)$ be the conditional entropy of block $i$ given earlier contents in this law. It is zero for $i\notin s$ and $\sum_i w_i(s)=\log_2 t_s=L-\ell_s$. For any group of blocks the sum of its charges is at most the log of the number of different projections there, by dropping the other conditioning and applying the chain rule.

Put $b_i(s)=\mathbf 1_{\{i\notin s\}}$, $q_i=\mathbb E b_i(S)\ge 1/2$ and

$$
 W(s,t)=\sum_i\big(w_i(s)b_i(t)+w_i(t)b_i(s)\big),\qquad
 A=\mathbb E W(S,T).
$$

The projections on $s\setminus t$ and $t\setminus s$ can be chosen independently. Both are recovered from the union, whose support is $s\cup t$. Thus

$$
 0\le W(s,t)\le \log_2 t_{s\cup t}=L-\ell_{s\cup t},
 \qquad A=2\sum_i q_i\mathbb E w_i(S)\ge L-K. \tag{3}
$$

This is the only counting step using union closure. There is no requirement that the rows at a fixed support have independent contents.

## 2. A centered second moment

Use the real space $L^2(p)$ on $G$. Let $P(s,t)$ represent the orthogonal projection onto the span of $b_i-q_i$ using the convention $(Pf)(s)=\sum_t p_t P(s,t)f(t)$. The span has dimension $r$. We have

$$
 \mathbb E P(S,T)=0,\quad \mathbb E P(S,T)^2=r,\quad
 \mathbb E[P(S,T)W(S,T)]=-A.
$$

For the last equality, apply $P$ to $b_i$ and use $w_i(s)b_i(s)=0$. Equivalently the kernel is the sum of $r$ products of corresponding orthonormal basis functions. Expanding the square of $W-A+(A/r)P$ gives

$$
 V=\mathbb E W^2\ \ge\ (1+1/r)A^2 . \tag{4}
$$

The [Lean construction](../formal/Frankl/BlockKernel.lean) proves (4) for any finite positive law and any list of columns generated affinely by $r$ of them. Replacing the output cap by $L$ in (3) would give $A\le rL/(r+1)$ and hence the earlier rank bound.

## 3. Paying for the support of the union

Write $R=L-W$ and $\delta=\mathbb E R/L=1-A/L$. Thus $0\le\delta\le K/L$. Given $S,T$, draw a flag with probability $W/L$ of success. On failure the support $U$ has entropy at most $r$. On success its entropy is at most its cross entropy against $p$. Revealing the flag costs at most $h(\delta)$. Multiplying by $L$ gives

$$
 LD\le Lh(\delta)+L\delta r+\mathbb E[W\ell_U].
$$

A null branch contributes zero. By (3), $W^2+W\ell_U\le LW$. We obtain both

$$
 (1+1/r)A^2\le LA-LD+Lh(\delta)+L\delta r, \tag{5}
$$

$$
 \mathbb E R^2\le L\big[K-D+h(\delta)\big]+Kr . \tag{6}
$$

For (6) expand $R^2$ and use $L-A\le K$. The [formal comparisons](../formal/Frankl/BlockTrace.lean) include the flag split for arbitrary subprobability masses by log-sum.

## 4. Binary entropy loss

Predict absence at each of the $r$ chosen coordinates from previous chosen bits, in a fixed order. Let $Z$ be the conditional absence probability at one step, with mean $q\ge1/2$. Write $Z'$ for an independent copy and $e=\mathbb E h(Z)$. The input increment is $e$. The output increment is at least $u=\mathbb E h(ZZ')$ by conditioning on the two individual histories. We use

$$
 d=e-u\le \kappa-(1-e)/8 . \tag{7}
$$

Here is a derivation using the [fixed-mean product inequality and its proof](../intrinsic/tools.md#2-a-comparison-at-fixed-omission-mean). At mean $1/2$, (T3) at order two gives (7), since both $2\log_2(4/3)$ and $h(1/4)$ are below $7/8$. Ratios in (T3) are unchanged by the log base.

For general $q$, set $t=1/(2q)$ and independently replace each forecast by zero with probability $1-t$. Its mean becomes $1/2$, the entropies become $te,t^2u$, and

$$
 t^2d+t(1-t)e\le\kappa-(1-te)/8 .
$$

For $e\ge1/2$, $(1+t)(\kappa-1/8)\le(7/8)te$ since $3/16<\kappa<1/5$ and $t\ge1/2$. This proves (7) after rearranging. For $e\le1/2$ the Chase–Lovett inequality $u\ge\varphi q e$ with $\varphi=(1+\sqrt5)/2$ gives $d\le e/5$, which suffices. For a proof of the latter input see the pointwise [product comparison](../collision/README.md#2-an-event-on-which-many-points-are-rare) and average over $Z,Z'$.

Summing (7) gives $K-D\le\kappa r-(r-K)/8$. We will also use the per-step upper bounds $\kappa$ and $e$ separately.

## 5. The finite conclusion

Set $t=L/r$, $z=K/r$, $y=(L-A)/r$, $g=\log_2(3/2)$. Then $0\le y\le z\le1$ and $\delta=y/t$. Since $h(\delta)\le g+\delta$ by the tangent at $1/3$, (5) yields

$$
 t^2\le ((2+r)y+g-D)t+(1+r)y(1-y). \tag{8}
$$

Suppose $t>2+g+\kappa r$. The right side increases with $y\in[0,1]$ as $t>1$. Replace $y$ by $z$ and apply (7) summed over the list. This gives

$$
 t^2\le (2+g+\kappa r)t
       +(1-z)\left[(1+r)z-(2+r/8)t\right].
$$

The bracket is nonpositive since $(2+r/8)(5/2+3r/16)>1+r$. The difference is $4-5r/16+3r^2/128>0$. This contradiction proves (1), as $2+g=\log_2 6$. The [scalar reductions](../formal/Frankl/BlockRate.lean) are also checked in Lean.

Continue to the [proof of (2)](forecast.md).
