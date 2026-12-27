# A quantitative obstruction for mixtures of uniform products

[Local theorem](README.md) · [中文证明](transfer-zh.md) · [Checks](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

## 1. Setup

Take a finite union-closed family of $m>1$ rows, $L=\log_2 m$, maximum frequency $P=1/2-\eta$ with $\eta>0$, and $X$ any fixed projection of the uniform row. Every union of two possible values of $X$ lies in a set of at most $m$ words. Entropies and divergences are in bits unless marked otherwise.

Take a finite signal $B$ jointly distributed with $X$. For each label $b$ of positive probability choose a product law $Q_b$ over a partition of the projected coordinates into blocks of size at most four. Each factor is uniform on a nonempty collection $A$ of words. The law $\mu_b$ of $X$ given $b$ must be supported on that product. No closure of the classes or of the factors is needed.

For any two positive-probability labels, join points lying in a common block of **either** partition. Require each connected component to have at most four points. A common partition is sufficient. Put

$$
 H_0=H(X\mid B),\quad A_0=L-H_0,\quad
 D=\mathbb E_b D_{\rm KL}(\mu_b\Vert Q_b),\quad
 T=\mathbb E_b\sum_{\text{blocks}}\log_2 |A|=H_0+D .
$$

**Theorem.** Under these conditions,

$$
                  A_0+D>\eta^2L/32.                                  \tag{5}
$$

For a mixture $Q=\sum_b\lambda_b Q_b$ of $K$ such products take the posterior label under $Q$ given $X$. Infinite divergence already implies (1) of the [local note](README.md). Otherwise the posterior is well defined almost surely. The divergence of the two joint laws equals the marginal divergence, since the posteriors agree. The chain rule gives $D\le D_{\rm KL}(\mathcal L(X)\Vert Q)$. Also $A_0\le L-H(X)+\log_2 K$. This proves (1) from (5).

We use the arrangement of same-class and independent-class experiments in [Long's transfer](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/couplings/blocks.md). Here a finite loss can be given for uniform models, including factors whose supports fail union closure.

## 2. Changing the two marginals

Generate two rows one component at a time. The component order may depend on the pair of labels, and is fixed before sampling. Given both pasts, the next law on each side is the true conditional law given its **own** past. Induction gives the prescribed marginal law in each arm given both labels. The output entropy given the labels is at least the sum of the expected one-step union entropies given both pasts. This follows by the chain rule since both pasts determine the output past.

For a single step start from a coupling of two model factors with output masses $\rho_z$. On each arm use a maximal coupling from the model marginal $p$ to its true conditional law $q$, independently given the two model words. If the reference word is $x$, its probability of being changed is $\lambda_x=(1-q_x/p_x)_+$. Indeed one can keep mass $\min(p_x,q_x)$ on the diagonal and couple the residuals arbitrarily. All model words have positive reference mass on their own alphabet.

Write $d_i$ for the divergence of true from model in **nats** on arm $i$, $d=d_1+d_2$, and $\delta_i$ for the total variation distances. We have on each arm

$$
 \mathbb E_p\lambda^2\le
 \sum_x\frac{(p_x-q_x)^2}{\max(p_x,q_x)}\le2d_i,\qquad
 2\delta_i^2\le d_i.                                                \tag{6}
$$

The middle estimate follows by bounding $t\ln t-t+1$ below by $(1-t)^2/(2\max(1,t))$ at $t=q_x/p_x$. The second inequality is Pinsker's. See [the scalar bounds](../formal/Frankl/CouplingCost.lean) and [finite Pinsker proof](../formal/Frankl/CouplingVariation.lean).

For all pairs where at least one word changes, let $r_z$ be their mass at the old output $z$ and $s_z$ their mass at the new output. Thus $\rho'_z=\rho_z-r_z+s_z$. Both totals are the same and at most $\delta_1+\delta_2$. Jensen conditional on the old output and $(u+v)^2\le2(u^2+v^2)$ give

$$
 \sum_{\rho_z>0} r_z^2/\rho_z\le4d,\qquad
 \sum_z s_z^2\le(\delta_1+\delta_2)^2\le d .                         \tag{7}
$$

To see the first bound, the conditional probability of change given both old inputs is at most the sum of their two $\lambda$'s. We allow a changed input even if the union is unchanged.

Use $F(x)=x\ln x$ with value zero at zero. Removing mass $r\le p$ from $p>0$ costs

$$
 F(p-r)-F(p)\le-r(1+\ln p)+r^2/p .                                  \tag{8}
$$

This follows from $\ln(1-r/p)\le-r/p$ with the endpoint by continuity. Adding mass $s$ to $u\ge0$ costs at most $s$ if $u+s\le1$. More precisely when $u\le1/n$,

$$
 F(u+s)-F(u)\le(1-\ln n)s+ns^2/2 .                                 \tag{9}
$$

Indeed $\ln(u+t)\le-\ln n+\ln(1+nt)\le-\ln n+nt$ for $t>0$. All three comparisons also have [formal proofs](../formal/Frankl/CouplingGain.lean) with (8) in [the preceding file](../formal/Frankl/CouplingCost.lean).

## 3. One label, possibly different histories

Set $R=\mathbb E_b\sum_A\sigma(A)$ for the original model factors, with $\sigma$ as in [Section 5](README.md#5-allowing-nonclosed-supports). We claim

$$
                     .71 R\le(\ln 2)(A_0+29D).                      \tag{10}
$$

Draw a common label for both arms. Read all closed model factors first, identically in both arms, using their **actual joint law**. For each remaining model factor $A$, write $n=|A|\le15$, $k=k(A)$ and $t=k/n$. The two true one-step laws can now be different. Couple the two **model** uniforms, starting on the diagonal. For each of the $k$ disjoint witness pairs move $1/(3n)$ from each of their two diagonal cells to the corresponding two off-diagonal cells. The unions are distinct and outside $A$. Precisely $3k$ outputs now have mass $2/(3n)$ and $n-2k$ have mass $1/n$. Their entropy in nats is

$$
                  \ln n+2t\ln(3/2).
$$

Apply the two separate corrections of Section 2, even when the pasts differ. Let $r_*$ be the mass removed from the $3k$ smaller cells. By (7), $r_*^2\le(2t)4d$. Applying (8) and then (9), the linear terms cancel except for $r_*\ln(3/2)$, and the loss in nats is at most

$$
                  r_*\ln(3/2)+4d+nd/2 .
$$

Since $.405<\ln(3/2)<.406$ and $.406\sqrt{8td}\le .1t+3.5d$, the corrected entropy is at least $\ln n+.71t-15d$. [Formal comparison](../formal/Frankl/CouplingGain.lean).

Let $D_0$ be the expected sum of the one-arm conditional divergences in bits on these nonclosed factors. By the chain rule $D_0\le D$. The entropy of the identical initial segment plus the subsequent model log sizes averages to $H_0+D_0$. The two arms contribute $2D_0\ln 2$ nats to the sum of $d$. Consequently

$$
 L\ln 2\ \ge\ (H_0+D_0)\ln 2+.71 R-30D_0\ln 2,
$$

which proves (10). No identity between the two conditional laws on a nonclosed step was used.


## 4. Independent labels and the change in the charges

Draw labels independently. Use the common components specified in Section 1. On each component the model law on each arm is uniform on a product of its constituent factors. By the product property of the local theorem, model charges do not change on merging, and the sum of the two $\sigma$ allowances over components averages to at most $2R$.

At a given step use (4a) for the two models and then correct to both actual conditional laws as in Section 2. In (4a) keep the model charges, but now seek the bound with **actual conditional omissions**. In nats (8) and the bound $s$ for addition give entropy loss at most $\sum_z r_z(-\ln\rho_z)+4d$. Also, when an arm changes, its omission probabilities can increase the opposite charge contribution by at most the number of present bits in the old input, hence by at most $|z|$ for the old union $z$. This uses $0\le a_i,b_i\le1$. Thus in bits the combined cost for entropy and charges is at most

$$
            4d/\ln2+\sum_{\text{arms}}\mathbb E[\lambda_X f_Z],
       \qquad f_z=|z|-\log_2\rho_z .                                \tag{11}
$$

Here $X$ in each arm denotes its model word and $Z$ the model union. Only positive model outputs occur in the expectation. On the two arms and over steps the first term sums in expectation to $8D$, since grouping the product factors does not change the divergence.

**A second moment.** For $c=2^{|z|}$ and $p=\rho_z>0$,

$$
 p(f_z-3)^2\le 9p+\tfrac{17}{250}c .                                \tag{12}
$$

For $f_z\le6$ this follows from $f_z\ge0$. Otherwise set $u=(f_z-6)\ln 2$. Then $p e^u=c/64$ and

$$
 p f_z(f_z-6)=\frac{c}{64}e^{-u}
        \left(\frac{u^2}{(\ln2)^2}+\frac{6u}{\ln2}\right).
$$

Use $u e^{-u}\le1/e,\ u^2e^{-u}\le4/e^2$ and $\ln2>.693,\ e>2.718$ to obtain (12). The [formal proof](../formal/Frankl/CouplingCost.lean) handles the threshold and both inequalities.

For one arm set $g(x)=\mathbb E[f_Z\mid X=x]$ where $q_x<p_x$, and $g(x)=0$ elsewhere. The cost in (11) on this arm is $\sum_x(p_x-q_x)(g(x)-3)$, since the masses agree. By Jensen, (12) and $\sum_z 2^{|z|}\le 3^4$,

$$
 \sum_x p_x(g(x)-3)^2\le V,\qquad V=9+81\cdot17/250 .
$$

More explicitly, bound the centered square by the conditional mean of $9+\max\{f_Z(f_Z-6),0\}$, also valid when $g(x)=0$. Replacing $p_x$ by $\max(p_x,q_x)$ adds exactly $9\delta_i$. Thus Cauchy and (6) give the one-arm upper bound $\sqrt{2d_i(V+9\delta_i)}$.

Ignore deterministic model components on the arm being charged since that arm then never changes. The expected number of other components on either given arm is at most $T$, since each has log size at least one. In each arm the expected sum of $d_i$ is $D\ln2$. Another Cauchy application with (6) bounds its expected sum of $\delta_i$ by $v=\sqrt{(\ln2)DT}$, even with a factor of two to spare in the squared bound. Thus for the two arms together the second part of (11) costs at most $E$ with

$$
                      E^2=8(\ln2) D (VT+9v),\qquad E\ge0 .           \tag{13}
$$

For each pair of labels each arm has its own actual class law, so averaging a conditional omission over the pasts gives the corresponding actual class omission. The opposite charge depends only on the opposite label, by consistency on products. Averaging over independent labels therefore gives at least $2(1-P)T$ for the charge sum. The output entropy is bounded by $L$. We have proved

$$
                  (1+2\eta)T\le L+\tfrac{16}5 R+E+8D .              \tag{14}
$$

## 5. Finishing the bound

We only need $\eta\le1/8$. Indeed the [Chase–Lovett inequality with proof](../collision/README.md#2-an-event-on-which-many-points-are-rare), applied bit by bit to independent full rows and conditioning on both pasts, gives $L\ge\varphi(1-P)L$ with $\varphi=(1+\sqrt5)/2$. This implies $P\ge1-1/\varphi>3/8$.

By (10), (14), $T=L-A_0+D$ and $\ln2<.694$,

$$
                    2\eta L\le 98(A_0+D)+E .                        \tag{15}
$$

Indeed $(16/5)R\le3.13(A_0+29D)$, and the coefficient of $D$ after the subtraction from the left is at most $3.13\cdot29+8-1<98$.

If $A_0+D\le\eta^2 L/32$, then $D\le L/2048$, $T\le L+D$, and $v\le L/50$. Hence $VT+9v\le14.8L$ and (13) gives $E\le9.1\sqrt{DL}$. Dividing (15) by $\eta L$ gives the contradiction

$$
       2\le 98/256+9.1/\sqrt{32}<2 .
$$

This proves (5). The [Lean reduction](../formal/Frankl/CouplingRate.lean) takes the cost and output estimates as hypotheses. The full argument includes finite computations and written information-theoretic steps. No step assumes that a counterexample admits an inexpensive product approximation.


## 6. Exact mixtures and disjoint partitions

If $D=0$, all class laws agree with their models. In Section 3 the gain in bits is exactly $2\log_2(3/2)\,\sigma(A)$ for a nonclosed step. Hence $2\log_2(3/2)R\le A_0$. Now (14) gives

$$
 2\eta L\le\left(1+2\eta+\frac{8}{5\log_2(3/2)}\right)A_0 < 4A_0 .
$$

The strict inequality uses $\eta\le1/8$, $\log_2(3/2)>7/12$ from $3^{12}>2^{19}$, and $A_0>0$ forced by the first inequality. Thus an exact mixture for the full uniform row must have $K>m^{\eta/2}$. For example, partition the family into $K$ disjoint Cartesian products of nonempty four-point collections satisfying the pairwise condition, and use the index of the part. Each conditional law is the required uniform product. If all the model factors are closed, $R=0$ and the stronger conclusion $K\ge m^{2\eta/(1+2\eta)}$ follows. A cover by overlapping products need not give an exact mixture with the desired marginals.


For a cover of the full family by $K$ such products **contained in the family**, there is still a bound. Mix their uniform laws with probabilities proportional to their sizes. Every member has probability at least $1/(Km)$, so the divergence is at most $\log_2 K$. Consequently (1) gives $K>m^{\eta^2/64}$ without a disjointness assumption.
