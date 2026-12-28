# Free sets on every restriction through 900 members

**Research draft without independent human peer review.** [中文证明](proof-zh.md) · [Verification](verification.md) · [Integer replay](checked.txt) · [Second calculation](recounted.txt)

[Six among ten](six_in_ten.md) holds through 1,094 rows. The [nine-column alternative](../rows/band.md#counting-internal-rows) uses two internal counts through 2,084 rows.

The [nested pair calculation](pairs.md) gives a free seven among twelve through 750 rows, a free seven among thirteen through 2,478, a free eight among fourteen through 800 and a free nine among sixteen through 1,168.

The [polynomial projection theorem](polynomial.md) gives [internal row lower bounds](residues.md) of 209, 146 and 399 on 12, 13 and 14 columns respectively when the specified free set is absent. These counts include the empty row and have no upper limit on family size.

The [proof through 2,084 members](balance.md) extends the free half to that range. It gives a free nine among sixteen through 1,128 members and a free ten among eighteen through 1,754.

The [seven- and eleven-point theorem](seven.md) gives a free five among seven columns and a free six among eleven, with no limit on the number of rows.

Let $\mathcal F$ be a finite union-closed family of $m$ distinct finite sets. Assume $\bigcup\mathcal F\ne\varnothing$ and every point occurs in strictly fewer than half its members. Call a set **free** if it contains no nonempty member of $\mathcal F$. In particular we look at members **contained in** the chosen ground, without projecting rows onto it.

**Theorem.** If $m\le900$, every finite set $V$ of points contains a free set of size at least $\lceil |V|/2\rceil$. In addition,

* every 18 points contain a free ten for $m\le900$,
* every 16 points contain a free nine for $m\le770$.

For example, after specifying three arbitrary columns on a ground of 16, one may still place seven free columns last in a chain rule. None of the three size cutoffs in the theorem excludes counterexamples on its own. The result requires neither a minimum counterexample nor any externally established lower bound on its size.

Long's [version 10, Lemma 10](https://hexagonmath.org/pdf/2612.01184v10) uses a free seven on fourteen points at the sizes in that proof. His [twelve-point calculation](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/finite601/count.md) develops deletion paths for pairs. We keep nested pairs, count a different quantity and couple it to the other layers. Specifically, we subtract a fixed charge per row from the incidences inside $V$. Only rows contained in $V$ have to pay the full surplus. The rows with any one fixed nonempty exterior have nonnegative total after the same charge. All local exclusions needed here are checked below.

## 1. Local restrictions

A singleton member is impossible since adjoining it injects the omissions into the occurrences. Adjoining a two-point member injects the rows missing both points into the rows containing both, contradicting strict failure on those two columns.

We also use the following local conclusions, with self-contained checks in [local.py](local.py) and [stars.py](stars.py).

1. On any five points the nonempty internal members have a common point if any exist. At most two triples occur there.
2. A point belongs to at most two triple members in the entire family.

Here is the criterion. Fix a small ground $S$ and a list of internal members. In every occupied layer obtained by fixing all positions outside $S$, the remaining family $H$ is union-closed and stable under adjoining any listed member by union. To exclude the list, give the points fixed nonnegative weights $w_i$, at least one positive, such that every such $H$ satisfies

$$
\sum_{X\in H}\left(2\sum_{i\in X}w_i-\sum_{i\in S}w_i\right)\ge0.
$$

Summing over the layers contradicts strict failure. For five points, failure of the common-point condition has a minimal witness of at most five proper members, because their complements cover the five points minimally. The first checker covers all 111 labelled minimal lists and all 120 selections of three distinct triples. To test a choice of weights it suffices to start with an arbitrary subcollection of negative-value rows and close under the two operations. Taking the actual negative rows of $H$ produces a subfamily of $H$ containing all of them. The total can only increase upon returning to $H$.

Three triples through the same point use at most seven points. Up to five they are excluded already. On six points the three pairs after removing the common point cover five points, so exactly one point is repeated. On seven they are disjoint. The remaining lists and weights, with strings denoting sets of positions numbered from 1, are

| Ground | Triples | Weights |
|---|---|---|
| 6 | $123,124,156$ | $65,55,40,40,24,24$ |
| 7 | $123,145,167$ | $2,1,1,1,1,1,1$ |

Both unions are the full ground, so an occupied layer contains its top. The second checker splits on membership, propagates the two closure rules and bounds each leaf by an integer combination of their inequalities. Thus on $n$ points there are at most $\lfloor 2n/3\rfloor$ triples. This weak count suffices. See also [Pulaj's work on triples](https://arxiv.org/abs/1903.02317) for stronger bounds.

**Eight points.** A free four exists on every five points by removing a common point. If a six-set on eight points is missing, some point in it occurs in no internal member of that six-set. Add this point to a free four of the remaining five to get a free five.

To rule out all six-sets being present, use an arbitrary occupied layer as above. Let $x_i$ be the proportion of the $i$-sets in that layer. Then $x_5\le x_6\le x_7\le x_8$. In a uniform chain of sets of sizes $i,5,6$, the presence of the smallest forces the six-set. If the five-set is missing, some point in it belongs to no row inside it, by closure. Thus for $0\le i<4$,

$$
 x_i\le(1-i/5)x_6+(i/5)x_5 .
$$

Multiplying by $(4-i)\binom8i$ and summing bounds the negative part of the rank minus four by $(396x_6+304x_5)/5$. The positive part is at least $84x_6+56x_5$. The difference is at least $24(x_6-x_5)/5$. Sum over layers to obtain the contradiction.

## 2. Hitting numbers and the charge

Write $\tau$ for the smallest size of a set meeting all nonempty members, including the convention $\tau=0$ when there are none. On $n$ points the largest free size equals $n-\tau$. We have proved the following lower bounds $f(a)$ on free size.

| $a$ | 0 | 1 | 2 | 3 | 4 | 5 through 7 | 8 and above |
|---|---:|---:|---:|---:|---:|---:|---:|
| $f(a)$ | 0 | 1 | 2 | 2 | 3 | 4 | 5 |

In particular $\tau\ge t$ requires at least $L_t$ points in the union, where $(L_1,\ldots,L_9)=(3,6,7,9,10,11,12,13,14)$. Deleting one point and all rows through it lowers the hitting number by at most one. Discarding unused points has no effect. A minimum hitting set has for each of its points a private row meeting it just there. Unions of these rows give all $2^\tau-1$ nonempty traces on the hitting set.

Fix $V$ of size $n$ and suppose the restriction to members contained in $V$ has hitting number at least $d$. Denote by $P$ this restriction with $\varnothing,V$ adjoined. These additions preserve closure, the hitting number in this case and all small-ground restrictions just used. Assign to any member $A$ the integer value

$$
 q|A\cap V|-p.
$$

The following are the bounds used in the proof. Column $B$ bounds below the sum of the values for the nonempty rows of $P$. Section 3 proves that every layer with a specified nonempty exterior has nonnegative sum. Column $B'$ is the resulting lower bound for the sum on $\mathcal F$.

| $n$ | $d$ | $p$ | $q$ | $B$ | $B'$ | Upper limit on $m$ |
|---:|---:|---:|---:|---:|---:|---:|
| 11 | 6 | 49 | 10 | 6,244 | 6,195 | 900 |
| 13 | 7 | 469 | 100 | 162,789 | 162,320 | 900 |
| 15 | 8 | 0 | 1 | 8,091 | 8,076 | 900 |
| 16 | 8 | 3 | 1 | 3,841 | 3,838 | 770 |
| 18 | 9 | 0 | 1 | 9,326 | 9,308 | 900 |

Deduct $p$ for the possible empty member and $nq-p$ if the top may have been added. Use the table in order.

* At 11, every nine-set is present. If one were absent, a missing point and a free five on the other eight would give a free six. Hence $V$ itself is present.
* At 13, every twelve-set is present by the same argument using a free six on eleven. Thus $V$ is present.
* At 16, an absent $V$ would extend a free eight on fifteen to a free nine. Thus $V$ is present here too.

In all five cases $B'+pm>qn\lfloor(m-1)/2\rfloor$ throughout the stated interval, a contradiction. At $n=16,m=769$ the two sides are $6145$ and $6144$. The table supplies the free sizes $6,7,8,9,10$ on the respective grounds. A free ten on 18 also gives a free nine on 17 by adjoining a dummy point and deleting it afterwards. For any $n\ge19$, $\tau\ge10$ would give at least 1,023 nonempty members. Hence the free size is at least $n-9\ge\lceil n/2\rceil$. The local bounds and monotonicity cover all intervening sizes.

## 3. External layers

For $p=0$ there is nothing to prove. Otherwise fix the nonempty exterior and write $x_i$ for the proportion of $i$-sets occurring in the layer $H$ on $V$. Take an $a$-set $A$ and $k$ more positions $K$, uniformly over disjoint choices, and suppose $A\in H$. Put $j=d-(n-a-k)$. If $j>0$, the original internal rows on $A\cup K$ have hitting number at least $j$. The following two estimates use only unions with these original rows.

* Their union has size at least $L_j$. If $L_j>a$, joining it to $A$ and averaging gives $x_a\le\sum_{i=L_j-a}^k\binom ki x_{a+i}$.
* Project those internal rows onto $K$. A hitting set for their nonempty projections can be supplemented by at most $a-f(a)$ points inside $A$ to hit all the nonempty internal rows on $A\cup K$. If $u=j-a+f(a)>0$, there are at least $2^u-1$ distinct nonempty projections. Adjoining the corresponding rows by union to $A$ gives

$$
 (2^u-1)x_a\le\sum_{i=1}^k\binom ki x_{a+i}.
$$

Both upper counts simply allow all extensions of $A$ on $K$, dropping the indicator that $A$ was present. At 11 every nine-set and every larger set inside $V$ is present. In the chain of sizes $i<b\le \max(9,b)$ the argument on eight points gives

$$
 b x_i\le (b-i)x_{\max(9,b)}+i x_b .
$$

The multipliers in the three `out` files prove $\sum_i(qi-p)\binom ni x_i\ge0$ for the three nontrivial choices of $p$.

## 4. Internal calculation

Starting with $P$, choose a point uniformly in the current ground, discard it and all rows through it, then discard unused points. The path $\rho$ records successive ground sizes, beginning with $n$. The current size $s$ is its last entry and the hitting number is at least $t=d+1-|\rho|$. Relabel uniformly on the current ground. Write $Q_\rho(a,b)$ for the joint probability of this path and membership of both sets in a fixed nested pair of sizes $a\le b$. At equality use one event. The empty set and the top are sure members conditional on the path.

For $t\ge2$ and $b<s$, count nested pairs before and after one deletion. A pair survives with probability $(s-b)/s$. Cancelling $\binom ba$ gives

$$
 \binom{s-1}{b}Q_\rho(a,b)=\sum_{h=L_{t-1}}^{s-1}\binom hb Q_{\rho h}(a,b),
$$

where impossible terms vanish. If $h=s-1$, the child uses the entire surviving ground exactly when that ground is a row of the parent. Hence $Q_{\rho h}(0,b)=Q_\rho(b,h)$ for $b\le h$. Nested-pair probabilities are also bounded above by the corresponding single probabilities, and single probabilities by the path probability.

At a present $a$-set with $3\le a<s$, put $r=s-a$. Let $N_i$ count present supersets adding $i$ points and $D=N_1$. These extensions are closed under union and are the projection off the $a$-set, by closure. As in Section 3 their hitting number is at least $t-a+f(a)$. Set $k=s-t-f(a)+1$ and use the next inequalities only for $1\le k\le r$.

* For $2\le i\le r$, $N_i\ge\binom Di$, by adjoining singleton extensions.
* When $k\ge2$, every $k$-set on the outside contains a nonempty extension. The $k$-sets made entirely of singleton extensions are themselves extensions. Those avoiding the $D$ singleton extensions must contain one of size at least two. Consequently

$$
 \sum_{i=2}^k\binom{r-i}{k-i}N_i\ge\binom Dk+\binom{r-D}k .
$$

Replace each right-hand side by any line joining two consecutive integer values. This is a lower bound for integer $D$ by discrete convexity. Multiply by the path and membership indicators and average. The term for $N_i$ becomes $\binom ri Q_\rho(a,a+i)$, and a constant becomes that constant times $Q_\rho(0,a)$. At 18 only the deletion equations and the root triple count are needed.

The [main verifier](check.py) takes nonnegative integer combinations of these inequalities and both signs of the deletion equations. It uses the box $[0,1]$ on all probabilities. The [second verifier](recount.py) instead works with the expected numbers of actual nested pairs on each path. They agree on all five lower bounds before rounding. The arithmetic, scope and negative controls are in [verification.md](verification.md).
