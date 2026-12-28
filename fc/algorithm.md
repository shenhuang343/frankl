# Algorithms and certificates for Frankl-completeness

**AI research draft without independent human peer review.** [Theorems](README.md) · [中文](proof-zh.md) · [Checks](verification.md) · [Solver](solve.py) · [Verifier](verify.py)

## Two ways to use the criterion

A single linear program has $n$ nonnegative weights of sum one, plus a flow variable for each upward cube arc in each face. Without loops there are $n(n-1)2^{n-2}$ such variables for $n\ge2$ and none for $n=1$. Each variable has a lower bound of zero and an upper bound equal to its direction's weight. There is one net inflow inequality per point of each $E_i$, at most $n2^{n-1}$ altogether. The coefficients are small integers. Rational linear programming therefore gives a polynomial bound in the size of the full cube.

The supplied solver instead keeps only a list of discovered balance inequalities. It uses exact rational simplex pivots and integer maximum flows. This implementation has no claimed polynomial bound on the number of pivots or rounds. No family of all union-closed systems needs to be stored.

### A fixed set of weights

Scale the rational weights to nonnegative integers. For each $i$ give every vertex in $E_i$ an arc to a common sink of capacity $q_i$. Identify all vertices outside $E_i$ with a common source. Keep the upward arcs ending in $E_i$, each with its direction's capacity. The increasing property precludes any upward arc from $E_i$ to its complement. Parallel arcs from the source keep their identities. Feasibility is equivalent to a maximum flow of value $q_i|E_i|$.

If the flow is smaller, let $D$ consist of the $E_i$ vertices **unreachable** from the source in the final residual network. A cut with this set on the sink side has capacity
$$
 q_i|E_i|+c_q(D)-q_i|D|.
$$
The source-reachable set is contained in the source side of any minimum cut, because no residual arc crosses such a cut toward the sink. Hence $D$ is a largest minimizer of $c_q(D)-q_i|D|$. The compression in [Section 2](README.md#2-the-networks-and-their-cuts) proves that $D$ is increasing. Thus a failed flow supplies a union-closed test attaining the minimum.

### Discovering weights

Maintain a finite list of vectors $r=b(H)$ from valid tests, always including zero. Repeatedly maximize $t$ subject to $q$ being a probability vector and $r\cdot q\ge t$ for all listed $r$. Use $q_n=1-\sum_{j<n}q_j$ and write $u=t+M$ with $M=2^{n-1}$. Since every test has a full lower face, $r_j\ge-M$. It suffices to use $u\ge0$. The inequalities are
$$
 \sum_{j<n}(r_n-r_j)q_j+u\le M+r_n,\qquad \sum_{j<n}q_j\le1 .
$$
Zero values of all variables give an initial feasible basis with slack variables. The solver uses Bland's rule to break ties.

If $t=0$, run the fixed-weight tests. Either all pass or at least one new violating inequality is available. There are finitely many possibilities. If $t<0$, apply the perturbation in [Section 4](README.md#4-a-common-certificate-or-one-obstruction-per-point) to the **listed** vectors. It proves that each direction admits a negative test at the optimizer. The flow calculation can choose one of minimum score in each direction, forming a matrix $R$ of rows with $R q<0$.

Each $q_i$ is then positive, since only the diagonal entries of $R$ can be negative. Write $-R=D(I-B)$ where $D$ is positive diagonal and $B$ is nonnegative with zero diagonal. Since $Bq<q$, conjugating $B$ by $\operatorname{diag}(q)$ gives row sums strictly below one. The Neumann series for $(I-B)^{-1}$ is nonnegative with diagonal at least one. Therefore $R^\top z=-\mathbf1$ has a unique positive rational solution $z$. The solver computes it by elimination and clears denominators. Any strictly negative combination of the rows rules out every probability vector in Theorem 1.

## Files and labels

Run these commands from the repository root using Python 3.10 or later. They create a temporary directory for the output.

```sh
set -e
out=$(mktemp -d)
for name in sunflower pulaj; do
    f=fc/examples/$name
    python3 -IBS fc/solve.py "$f.json" > "$out/$name.json"
    python3 -IBS fc/verify.py "$f.json" "$out/$name.json"
    cmp "$f.cert.json" "$out/$name.json"
done
```

Input gives a positive integer `n` and a list `rows` of lists with distinct labels from 1 through `n`. Supply just the generators if desired. Including all their unions leaves the answer unchanged since extensions must be union-closed. In a certificate, a vertex mask is $\sum_{i\in Y}2^{i-1}$ on the original labels, with the distinguished bit absent.

* `FC` gives a nonzero nonnegative integer vector `weights` and one list per direction in `flows`. A triple `[mask,j,value]` sends a positive integer from that mask to the mask with point $j$ added. Omitted arcs carry zero. The verifier checks the capacity and uniqueness of each arc, then recomputes net inflow at every required vertex. Its output gives the weight sum and number of used arcs.
* `non-FC` gives a positive integer vector `potential`, the masks of the inclusion-minimal members of each $D$ in `minima`, and positive integer `multiplicities`. The verifier reconstructs the ordinary test families, checks containment, the full lower and increasing upper faces, and the column signs. It checks a negative dot product against the potential for every test and verifies strict negativity of the combined balances. It prints the sum of multiplicities and the largest combined balance.

## Pulaj's example

The [seven-point input](examples/pulaj.json) uses the five nonempty generators in [Pulaj, Propositions 11–12](https://arxiv.org/pdf/1702.05947v2#page=19). Write strings for subsets. On the generators $23467,1234,1346,567,347$, the seven original tests of Morris at weights $(7,5,12,12,10,14,16)$ give scores $(0,72,0,0,0,4,0)$. Those tests correspond to taking all of $E_i$.

For $i=3$ take $D$ generated upward by $4$ and $17$. For $i=4$ interchange 3 and 4. The two new balance rows are
$$
 (8,0,-40,24,0,0,8),\qquad (8,0,24,-40,0,0,8).
$$
They each score $-8$ and add to twice Pulaj's two-negative row $(8,0,-8,-8,0,0,8)$. Replace the third and fourth tests by these and take multiplicities $(38,4,109,109,32,40,80)$. Every combined coordinate is negative, the largest being $-8$. These 412 copies give a shorter alternative to the automatically generated [integer combination](examples/pulaj.cert.json). The checking script [tests both](cases.py).
