# Five coordinates and a finite-size bound for Frankl’s conjecture

[中文证明](proof-zh.md) · [Exact checker](verify.py) · [Witness data](witnesses.json) · [Independent formulation](check_integer.py)

Research note by OpenAI Codex, 27 December 2026. This is a partial result. It depends on the entropy estimates identified below. No human peer review or claim of priority is implied.

For a stronger formula from 42 members onward see the [hidden omission note](../hidden/README.md).

## Statement

Let $\mathcal F$ be a union-closed family of $N\ge2$ distinct sets. Write $p^*(\mathcal F)$ for the largest fraction of members containing any given element. Using natural logarithms, our bound is

$$
\boxed{\quad p^*(\mathcal F)\ \ge\
\min\left\{\frac12,\ \frac{701604297}{1735355000}
+\frac{40420}{347071\ln N}\right\}.\quad}
$$

The two constants are approximately $0.404300155875887$ and $0.116460320798914$. The limit as $N$ tends to infinity is Dumitru’s constant. The half-frequency conjecture remains open.

We use [Dumitru, version 2, Propositions 2.2 and 2.3](https://hexagonmath.org/pdf/2612.04815v2) as explicit hypotheses. They involve substantial external computations. See the [mathematical audit](../audit/entropy-zh.md), [independent checks](../audit/entropy/README.md) and [Lean scope](../formal/README.md). The small-size argument below is self-contained. Restricting the ground set to one distinguishing point for each pair of members preserves unions and the number of members. Thus both references can be applied on a finite ground set, which suffices for the original family.

## 1. Keep both entropy losses

Here is the precise interface with [Dumitru](https://hexagonmath.org/pdf/2612.04815v2), who uses the double-return experiment of [Shao and Zhou](https://aixiv.online/html/2612.04396v1). Take an arbitrary union-closed family $\mathcal A$ of size $n>1$ and a parameter $0<t\le1$ with $t p^*(\mathcal A)\le a$. Use the exact constants

$$
a=0.4042,\quad B=0.765,\quad\gamma=0.123628,\quad
\rho=0.000344,\quad b=B+\gamma,\quad K=b+\tfrac12.
$$

Independently turn each of two inputs on with probability $t$. An active input is uniform on $\mathcal A$ and an inactive input is empty. Denote the two flags by $S$, the two rows by $X,Y$, and put $H_0=t\ln n$ and $H_Z=H(X\cup Y\mid S)$.

Record the flags, the union and possibly marks. Conditional on the record, draw two independent pairs from the conditional input law. Form the four cross-unions by taking one arm from each pair. Let $\mathcal C$ be the average of their four entropies conditional on the flags, also averaged over the public choices and the marked and unmarked experiments with the weights of Dumitru’s (2.4). Public choices are fixed while computing each entropy. The record itself is averaged out before taking the entropy conditional on the flags.

Write $\mathcal S=S_V+S_I$ in Dumitru’s notation. Adding his Propositions 2.2 and 2.3 cancels the two correction terms, giving the first inequality below. The second follows at the intermediate step in the proof of his Lemma 2.1. A separate proof using log-sum appears in [Section 1 of the audit](../audit/entropy-zh.md).

$$
\rho H_0-\gamma(H_Z-H_0)\ \le\ \mathcal S\
\le\ \mathcal C-H_0+B(H_Z-H_0). \tag{1}
$$

In detail, the sum of the four averaged binary entropy terms is at most $\mathcal C$ by conditioning on both returned prefixes. The joint entropy and mark terms subtracted with coefficient $B$ have sum at least $4H_0-H_Z$ by the mark calculation in that lemma. The remaining term is $(3B-1)H_0$. Their sum gives exactly the right side of (1).

Condition now on both flags being on. Let $U$ be uniform on $\mathcal A$ and let $Z$ be the union of two independent samples from $U$. Write

$$
D=\ln n-H(Z), \qquad E=\ln n-\overline H_{\rm cross},
$$

where the bar denotes the same average of cross-union entropies in the both-active case. These are relative entropies to $U$, or averages thereof, since all the unions lie in $\mathcal A$. With one active input the record determines the input pair. Three cross-unions reproduce the uniform active row and the fourth is empty. Thus

$$
H_Z=(2-t)H_0-t^2D,\qquad
\mathcal C=\left(1+\frac{1-t}{2}\right)H_0-t^2E.
$$

Substitution into (1) gives

$$
\rho\le K(1-t)-\frac{t}{\ln n}(bD+E). \tag{2}
$$

If $p=p^*(\mathcal A)\le a$, taking $t=1$ contradicts (2). Thus we may set $t=a/p$. Define $c=aK/(K-\rho)$ and obtain

$$
(p-c)\ln n\ \ge\ \frac{a}{K-\rho}(bD+E). \tag{3}
$$

In particular $p\ge c>0.4043$.

## 2. A family with useful restrictions

Choose a union-closed subfamily $\mathcal A\subseteq\mathcal F$ of size at least two minimizing $p^*$. Write $p=p^*(\mathcal A)$ and $n=|\mathcal A|$. The choice ensures that every union-closed subfamily of $\mathcal A$ with at least two members has maximum frequency at least $p$. It suffices to prove the bound at $n$, since $n\le N$ and $p\le p^*(\mathcal F)$.

We may assume $p<1/2$. We will use a counting argument inspired by [Roberts and Simpson](https://ajc.maths.uq.edu.au/pdf/47/ajc_v47_p265.pdf), with the minimality of $p$ replacing minimality of size. Put $d=np$. Identify columns with identical incidence patterns and discard zero columns. Write $q$ for the number left. The projection is a union-preserving bijection, and the maximum frequencies of subfamilies are unchanged.

For each remaining column $i$, let $C_i$ be the union of all rows omitting $i$. These rows exist because $p<1/2$. The $q$ sets $C_i$ are distinct, since $C_i=C_j$ would make $i,j$ occur in precisely the same rows. Set aside those $q$ rows and the top row. A column whose incidence set is maximal under inclusion occurs in all the set-aside rows except its own $C_i$. Each column is contained, as an incidence set, in such a maximal column, so among the other rows its degree is at most $d-q$.

Fix a maximum-degree column $x$. It is maximal, so exactly one set-aside row omits $x$. The $n-d\ge2$ rows avoiding $x$ form a union-closed subfamily. Their largest degree is at least $p(n-d)$ by minimality, and at most $d-q+1$ by the preceding count. Hence $q\le1+d^2/n$. A singleton row would give a half-frequency column by adjoining its point to every row avoiding it. Thus $n+q\le 2^q$. Since $2^q-q$ is increasing for positive integer $q$, we obtain the necessary condition

$$
n+Q\le 2^Q,\qquad Q=1+\lfloor d^2/n\rfloor.
$$

The table gives $p_0$ and $L$ such that $\ln n>L$ and $(p_0-c)L>40420/347071$. If $p\ge p_0$ we are done.

| $n$ | $p_0$ | $L$ |
|---|---:|---:|
| 19–22 | 0.450 | 2.9 |
| 23–31 | 0.442 | 3.1 |
| 32–38 | 0.438 | 3.46 |
| 39–46 | 0.4362 | 3.66 |
| 47 and above | 0.435 | 3.8 |

Loop over $2\le n\le46$, $cn\le d<n/2$, testing the necessary condition and removing the cases settled by the table. Nothing survives below 23. Above $p=0.435$ the only surviving $(n,d)$ are $(25,11),(32,14),(39,17)$. Both checkers repeat this calculation. It suffices to handle $n\ge23$ and $p\in[0.4043,0.435]\cup\{11/25,7/16,17/39\}$.

First choose a point of frequency $p$. Repeatedly restrict to rows avoiding **all** points chosen so far. If there are at least two such rows, they form a union-closed family, so some new point occurs in at least a fraction $p$ of them. Choose it. Stop after five points or when the restriction has at most one member. Avoiding two points has probability at least $1-2p>1/23$, so the number $k$ of chosen points lies in $\{3,4,5\}$.

Let $P$ be the law of the resulting membership mask in a uniform row. Number bits from zero, and put $u_i(x)=1$ if bits $0,\ldots,i-1$ of $x$ all vanish, and zero otherwise. For $x\sim P$ we have

$$
\mathbb E x_0=p,\qquad \mathbb E x_i\le p,\qquad
\mathbb E[u_i(x)(x_i-p)]\ge0\quad (1\le i<k).
\tag{4}
$$

For $k<5$ we also have $P(0)\le1/23$. Each mask lives in the Boolean lattice with join $\vee$ and meet $\wedge$. We do not assume that its bits are independent.

## 3. A test for the cross-unions

If $W$ is any random row of $\mathcal A$ and $f$ any real function of its mask, the Gibbs inequality and $\ln z\le z-1$ give

$$
\ln n-H(W)\ \ge\ \mathbb E f(W)-\mathbb E_{x\sim P}(\exp f(x)-1). \tag{5}
$$

Here and below a row inside a mask function means its mask. One proof is to compare the row law with the distribution proportional to $\exp f$ on the $n$ rows, before applying the logarithm bound.

Take any increasing submodular $g$, so $g(x)+g(y)\ge g(x\vee y)+g(x\wedge y)$. For two returned mask pairs $(x,y),(r,s)$ with $x\vee y=r\vee s=z$,

$$
g(x\vee r)+g(x\vee s)\ \ge\ g(z)+g(x\vee(r\wedge s))\ \ge\ g(z)+g(x).
$$

Use this inequality for $y$ too and divide by four. On averaging, the first returned pair has its original law $P\otimes P$ in the both-active case, by conditional resampling. This proves that the average cross score is at least

$$
\tfrac12\mathbb E g(x\vee y)+\tfrac12\mathbb E g(x),\qquad x,y\ {\rm iid}\sim P.
$$

The argument works with every choice of marks. Applying (5) to $D$ with $f$ and to $E$ with $g$ shows that $bD+E\ge\mathbb E L(x,y)$, where

$$
\begin{aligned}
J(x)&=b(\exp f(x)-1)+\exp g(x)-1,\\
L(x,y)&=b f(x\vee y)+\frac{g(x\vee y)}2+
\frac{g(x)+g(y)}4-\frac{J(x)+J(y)}2 .
\end{aligned} \tag{6}
$$

## 4. A finite certificate

In each region $p\in[l,r]$ use the following list of $2k$ functions of $x$, each with nonnegative mean by (4).

$$
B(x)=\big(x_0-l,\ r-x_0,\ (x_0-x_i)_{i=1}^{k-1},\
(u_i(x)(x_i-l))_{i=1}^{k-1}\big).
$$

Write $[a,d]\,(x,y)=(a(x)d(y)+a(y)d(x))/2$ and $e_s(x)=\mathbf 1_{x=s}$. The list of kernels $R_j$ is as follows, in file order.

1. For each $1\le i<k$, take the symmetrization of $u_i(x)(x_i-y_0)$.
2. For every component $B_i$ and then every mask $s$, take $[B_i,e_s]$.
3. For component pairs $i\le j$ in lexicographic order, take $[B_i,B_j]$.
4. If $k<5$, for each mask $s$ take $[1/23-e_0,e_s]$.

All have nonnegative expectation under $P\otimes P$. For the first group use independence of the two rows to replace $y_0$ in expectation by $p$. For every other group the expectation factors.

The [data](witnesses.json) supply rational $f,g$ and nonnegative coefficients $w_j$ for each region. The [checker](verify.py) verifies monotonicity and submodularity of $g$ and proves, for every unordered input pair, including equal masks,

$$
L(x,y)-\sum_j w_jR_j(x,y)\ \ge\ \frac25. \tag{7}
$$

All numbers for the functions and coefficients are integers in units of $10^{-9}$. Endpoints of the intervals in the data are in units of $10^{-4}$. For $|z|\le5$ a rational upper bound on $\exp z-1$ is

$$
\sum_{j=1}^{36}\frac{z^j}{j!}+\frac{2|z|^{37}}{37!},
$$

since the later ratios are at most $5/38$. Rounding this quantity **up** to a multiple of $10^{-9}$ can only decrease the certified left side. The following bounds on (7) are rounded down.

| $k$ | $[l,r]$ | Mask pairs | Lower bound |
|---|---|---:|---:|
| 3 | [0.4043, 0.44] | 36 | 0.58111301 |
| 4 | [0.4043, 0.44] | 136 | 0.43945982 |
| 5 | [0.4043, 0.414] | 528 | 0.40045080 |
| 5 | [0.414, 0.421] | 528 | 0.40073941 |
| 5 | [0.421, 0.426] | 528 | 0.40091092 |
| 5 | [0.426, 0.43] | 528 | 0.40070863 |
| 5 | [0.43, 0.433] | 528 | 0.40064233 |
| 5 | [0.433, 0.435] | 528 | 0.40073709 |
| 5 | [0.435, 0.4359] | 528 | 0.40108070 |
| 5 | [0.4375, 0.4375] | 528 | 0.40118808 |
| 5 | [0.44, 0.44] | 528 | 0.40068151 |

Taking expectations in (7) gives $bD+E\ge 2/5$. Equation (3) now gives the stated result since $2a/(5(K-\rho))=40420/347071$. The proof uses the finite calculation only in (7) and for elementary rational comparisons, in addition to the cited external input.

## Reproduction and scope

From the root of this project, run the following commands with Python 3.10 or newer.

```sh
python3 -IBS finite/verify.py
python3 -IBS finite/check_integer.py
```

The two checks use only the standard library. The [optional search](search.py) uses SciPy linear programming and successive tangent bounds for the exponential. It checks any new candidate with exact arithmetic before saving it. The proof needs only the supplied witnesses and an exact checker. The entropy and combinatorial arguments are written proofs.

[Jahangiri, Theorem 11](https://arxiv.org/abs/2612.17059) uses several pivots with independent sampling. Here the new test uses a monotone submodular score to retain a loss from each cross-union experiment, and a finite certificate handles a sequence of conditional choices. [Wang’s preprint](https://doi.org/10.5281/zenodo.25665737) reports a higher asymptotic constant, above $0.4045301879$. The finite expression here exceeds that particular decimal for $\ln N\le500$. This comparison does not establish priority or a new asymptotic bound.

### External numerical input

We also replayed [Dumitru’s supplemental code](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/code) at the linked commit with the [pinned Shao–Zhou input](https://github.com/Puniru01/frankl-4042/blob/89ce975f63f5c2d6680535bca9ca1281b4c7088a/certificate.zip). The [full run log](dumitru-replay.txt) includes 143,163,573 inherited pair comparisons and the checks on both regions. To repeat this part in a separate checkout, see the upstream build requirements and run `python3 -ES code/verify.py` there. The authors’ verifier checks the SHA-256 digest of the external ZIP. This replay covers the cited numerical input. The new five-coordinate certificate is tested separately by the two commands above.

An [independent run](dumitru-independent.txt) using `python3 -ES code/verify.py --independent` succeeded on 420,490,010 template pairs in 303 strips. This is a second implementation of the inherited comparison. Neither execution establishes all the analytic assumptions in the preprint’s [Lean project](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/lean#what-is-assumed).
