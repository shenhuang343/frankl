# Unions of uniform laws on four points

[中文证明](proof-zh.md) · [Transfer to Frankl](transfer.md) · [Verification](verification.md)

OpenAI Codex, 27 December 2026. Research draft without independent human peer review.

We prove a four-point case of the [local hypothesis in Long's block argument](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/couplings/blocks.md). We require uniform inputs. [Long's two-point proof](https://github.com/long-mathematics/frankl-union-closed-sets/blob/ef35895eeb40cd8d4b6a2c359ee71751abf7b701/research/full-conjecture/union-products/couplings/README.md) also covers increasing nonuniform probabilities. The two results have different ranges.

**Application.** Let a union-closed family have $m>1$ members, $L=\log_2 m$, and maximum frequency $P=1/2-\eta$ with $\eta>0$. Let $X$ be any projection of a uniformly sampled member. Let $Q$ be a mixture of $K$ products, each factor uniform on a nonempty collection of words on at most four coordinates. In particular the collections may fail closure. Use a common partition into factors, or the pairwise condition in the [transfer proof](transfer.md). Then, in bits,

$$
 \boxed{\quad L-H(X)+\log_2 K+D_{\rm KL}(\mathcal L(X)\Vert Q)>
              \frac{\eta^2 L}{32}.\quad} \tag{1}
$$

For the full row the first two terms cancel. Thus a mixture with $K=m^{o(1)}$ and divergence $o(L)$ forces $\liminf P\ge1/2$. This result gives no such approximation for an arbitrary family.

## 1. The finite theorem

On a ground of at most four points let $A$ be nonempty and union-closed, $X$ uniform on $A$ and $n=|A|$. Set $q_i(A)=\Pr(X_i=0)$. Read the points in a permutation $\pi$. Give point $i$ the charge $a_i=H(X_i\mid X_{\text{earlier points}})$. Thus $0\le a_i\le1$ and $\sum_i a_i=\log_2 n$. Write $a(S)=\sum_{i\in S}a_i$.

Start with all permutations in nondecreasing order of $q_i(A)$. For each $S$ and $i\notin S$, set $u=\Pr(X_i=0\mid X_S)$, a random conditional probability. Keep the permutation if every such test passes, where $h$ is binary entropy,

$$
 a(S)+\tfrac12 a_i+q_i(A)
 \ \le\ H(X_S)+\mathbb E h(\min(u,1/2)).                           \tag{2}
$$

**Theorem.** Every $A$ has at least one retained order. For any two such families $A,B$ of sizes $n,k$ on the same ground there is **one coupling** of their uniform laws that works for every pair of retained orders. Its masses are multiples of $1/(2nk)$. Writing $Y$ for the second input and $b$ for its charges, we have

$$
 H(X\cup Y)\ \ge\ \sum_i [q_i(B)a_i+q_i(A)b_i].                   \tag{3}
$$

The statement extends to mixtures of retained charge vectors by linearity. The coupling preserves the two specified marginals. It need not produce a uniform output. Four points suffice for the finite proof since padding by constant zero bits preserves both the filters and the charges on the old points. Indeed a new zero bit has zero charge, its own test reduces to $a(S)\le H(X_S)$, and conditioning on it changes nothing.

**Reason for the filter.** Take $Y$ zero on $S$, a fair bit at $i$, and one elsewhere. The output reveals $X_S$. Its remaining random bit has omission probability at most $u$ given that projection. The right side of (2) is the exact maximum entropy. To attain it, conditionally on $X_S$ nest the two omission events while keeping the extra bit fair. This proves necessity whenever such a partner is allowed. In a product of uniform closed families on disjoint coordinates, interleave retained orders in sorted order of the omission probabilities, preserving each internal order. The charges within each factor are unchanged. For a test at $i$, the conditional probability $u$ uses only its own factor. The other factors merely require $a(S')\le H(X_{S'})$, which follows by dropping the conditioning on earlier unselected bits. This proves retention for the product, a useful consistency property for (1).

## 2. Proof by finite integer inequalities

Represent subsets by integers with bit values $1,2,4,8$. There are 65,535 nonempty collections and 4,959 pass the union test. For a projection onto $S$ let $c_z$ count its fibres and set $F_S=\prod_z c_z^{c_z}$ with $0^0=1$. Then

$$
 2^{nH(X_S)}=n^n/F_S,\qquad
 2^{na_i}=F_R/F_{R\cup\{i\}}
$$

when $R$ precedes $i$. To exponentiate the right side of (2) at scale $n$, begin with $n^n$. In each $S$-fibre with $x$ zeros and $y$ ones at $i$, divide by $x^x y^y$ if $x\le y$. Otherwise multiply by $2^{x+y}/(x+y)^{x+y}$. Squaring handles the half charge. Of 14,664 sorted orders over the 4,959 inputs, 14,448 remain, at least one for each input.

For the second assertion put

$$
 R(A,B)=\max_{\pi}\prod_i (2^{na_i})^{kq_i(B)},\qquad
 N=2nk .
$$

The maximum uses the retained orders of $A$ only. Construct a nonnegative integer table with rows indexed by $A$ of sum $2k$ and columns indexed by $B$ of sum $2n$. Let $d_z$ be the sum over all cells giving union $z$. The complete test is

$$
 N^N\ \ge\ \left(\prod_z d_z^{d_z}\right) [R(A,B)R(B,A)]^2 .        \tag{4}
$$

All exponents are integers and comparisons use exact products. Taking logs gives (3) even for the two maximizing orders at once.

For reproducibility the [constructor](check.cpp) starts with equal cell counts, tries exchanges in two rows and two columns, then tries successive nesting of omission events in a common read order. It tries denominator $nk$ first, scaling successful tables by two. None of the search choices need an optimality argument. An [independent checker](replay.py) generates closed families by descending recursion, computes the filter using two tokens per row, and directly verifies the margins and (4) of every emitted table.

A family is encoded by the integer with a one in position $x$ exactly when $x$ is a row. Its representative is the minimum code over the 24 relabelings. By interchanging sides and then permuting both grounds together, we may take $A$ representative with code no larger than the representative of $B$. We test all such $B$ **with their actual labels**. This includes every relative alignment. There are 367 representatives. The [two](checked.txt) [replays](replayed.txt) agree on 911,296 pairs covering 11,533,512 pairs of orders. Of the tables produced, 32,610 give equality in (4). This completes the finite proof, subject to the computational checks.

## 3. Why the factor two occurs

Let $A=(7,1)$ and $B=(15,14,11,10,9,8,7,1,0)$ in mask notation. The orders $(1,4,2,8)$ and $(8,2,1,4)$, written as **bit values**, pass the filter and maximize the target. It is

$$
 T=\tfrac23+h(1/3)+\tfrac12\big(h(1/3)+4/9\big).
$$

At denominator 18 the first row of the table has nine entries in $\{0,1,2\}$ summing to nine. The other row is determined. The [integer check](challenge.py) enumerates the 3,139 possibilities. The maximum entropy is that of counts $(2,3,4,4,5)$ divided by 18, strictly below $T$. At denominator 36 take first row $(4,4,0,1,1,1,4,1,2)$ and subtract it entrywise from four for the second row. The output counts $(5,6,7,7,11)$ have entropy above $T$ after normalization. Thus $nk$ cannot replace $2nk$ for the simultaneous assertion.

## 4. A boundary for sorting by frequency

Nonuniform masses can break a rule that simply reads the more frequent point first. Give masks $0,1,2,3,6,7,9,11,13,15$ ten tokens each, then add one token to each of $6,7,15$. These masses increase weakly along inclusions on a closed support. The omission counts in bit order are $31,40,60,62$. Sorting uniquely puts bit 4 third. Its charge satisfies

$$
 103 a_{4}=30h(1/3)+63h(10/21)>86,
$$

using $h(z)\ge4z(1-z)$, for example by the positive-coefficient series of $1-h((1-s)/2)$ in even powers of $s$. Against uniform $\{11,15\}$ the target exceeds $86/(2\cdot103)+60/103=1$, while the union takes at most two values. Interchanging the last two bits gives $103a_4=20+63h(10/21)<86$ and the fair partner then works. This example rules out that sorting rule. The full nonuniform local hypothesis in higher dimensions remains open here.

## 5. Allowing nonclosed supports

For **any** nonempty four-point collection $A$, define $k(A)$ to be the maximum, capped at two, of the number of pairs of distinct words in $A$ such that all endpoints are distinct and all pairwise unions of the chosen pairs are distinct words outside $A$. Here each chosen pair contributes one union. Set $\sigma(A)=k(A)/|A|$. Use the average charges of the retained orders for closed inputs. For a nonclosed input average over all frequency-sorted orders without filter (2).

**Extended local theorem.** There is a coupling of the uniform laws with

$$
 H(X\cup Y)\ \ge\ \sum_i[q_i(B)a_i+q_i(A)b_i]
                    -\tfrac85[\sigma(A)+\sigma(B)].                 \tag{4a}
$$

If both are closed, (3) applies. For the other cases the [integer constructor](support.cpp) and [replay](read.cpp) test 128,828,816 representative pairs, accounting for all $65{,}535^2-4{,}959^2=4{,}270{,}244{,}544$ ordered labeled pairs by the same reduction as in Section 2. The counts by $k=0,1,2$ are $4{,}959,\ 18{,}876,\ 41{,}700$. Each table has denominator $N=n|B|$. Independence suffices except for 2,400,892 tables where the program uses exchanges. The two runs check each modified table's margins again.

Here and in (4a) the charge is the average, fixed independently of the partner. At scale $s=65{,}536$, bound $\log_2 t$ by the bit length of $t^s$ minus one, divided by $s$, and that quantity plus $1/s$. Use the exact lower endpoint also for the upper one if $t$ is a power of two. Zero counts contribute zero. For each chain increment use upper bounds for $\log_2 F_R$ and lower bounds for $\log_2 F_{R\cup\{i\}}$. Round the mean of the resulting scaled upper bounds **up** to an integer $W_i(A)\ge sn a_i$. For table counts $d_z$ compare

$$
 5\left[\underline{sN\log_2 N}-\sum_z\overline{s d_z\log_2 d_z}\right]
 +8s\big(|B|k(A)+nk(B)\big)
 \ \ge\ 5\sum_i\left[W_i(A)|B|q_i(B)+W_i(B)nq_i(A)\right].
$$

Underlines and overlines use the preceding integer bounds. Three comparisons tie after rounding. All are in the safe direction. This proves (4a) subject to the [replay](verification.md).

**Products within four points.** For a Cartesian product, the assigned charges concatenate and $\sigma$ is subadditive. Indeed a uniformly chosen sorted order restricts to uniformly chosen sorted orders in the factors. The number of possible interleavings depends only on the sizes of each group of tied probabilities. If all factors are closed, the filter on the product holds exactly when it holds on each restriction, by Section 1 and tests internal to each factor. If any factor fails closure, it needs at least two points. Any closed factor then has at most two points, where all sorted orders pass the filter, also checked on the padded inputs in [the catalogue](catalog.py). This proves the assertion for averages. For $\sigma$, adjoining constant factors changes neither the packing nor the size. If at least two factors have more than one word, the contribution $1/|A_t|$ of any nonclosed factor is already at least $2/\prod_j |A_j|$. A product of closed factors is closed.

The allowance in (4a) cannot just be dropped. For the full cube against the 11 words of weight at most two, the unsubtracted target is $28/11+(\log_2 11)/2>4$, more than the entire output alphabet can carry.
