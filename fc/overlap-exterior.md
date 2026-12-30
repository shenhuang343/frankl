# The exact outer frequency of the two-triple minimizers

**AI research draft without independent human peer review.** [中文](overlap-exterior-zh.md) · [The minimizers](overlap.md) · [Lean minimum](../formal/Frankl/ExteriorMinimum.lean) · [Equivalence](../formal/Frankl/ExteriorEquivalent.lean) · [Checks](verification.md#two-overlapping-triples)

[Preprint and citation](https://shenhuang343.github.io/frankl/fc-two-triples.html) · [Hexagon 2612.12136v1](https://hexagonmath.org/2612.12136v1) · [PDF](../docs/fc-two-triples-v1.pdf)

For $n\ge2$, define $q(n)$ to be the least possible maximum column count among all union-closed families with exactly $n$ rows. We allow arbitrary finite grounds. The minimum exists, since a chain gives each size and the possible counts are integers. Frankl at size $n$ says $2q(n)\ge n$.

For $k\ge0$ consider all equality families from [the finite bound](overlap.md#4-all-minimizers) with $82+55k$ rows, exact internal rows $P$ and four marked counts $41+27k$. Write $p(k)$ for the minimum possible maximum count **over exterior points only**. Then
$$
 \boxed{p(k)=58+45k+10q(k+2).}
$$
In particular the statement that every such minimizer has an exterior point appearing at least $68+50k$ times is equivalent to Frankl for $k+2$ rows. This equivalence preserves the original difficulty. The weaker assertion of an exterior strict majority follows unconditionally from $q(k+2)\ge1$.

## Lower bound by projecting one group

Put $n=k+2$ and $N=82+55k$. Use the three groups of omissions described in the [classification](overlap.md). Each exterior point is absent from the four base rows and then only from the rows of one group, if any. For each omission containing the point the extra number of absences is 7 in the $M$ group or 10 in either of the other groups.

Take the $L$ group of $k+1$ tags, add the full tag $Z$ and intersect each tag with the union $U$ of the omissions of this group. The $n$ projections stay distinct, since the removed points were present in every tag. The projected family $A$ is union-closed by the within-group rule. Every $i\in U$ has
$$
 d_i(H)=N-4-10(n-d_i(A))=58+45k+10d_i(A).
$$
The point $i$ of largest count in $A$ supplies the lower bound. This works for the $R$ group as well. [Lean projection](../formal/Frankl/ExteriorProjection.lean) · [Extraction](../formal/Frankl/ExteriorExtract.lean)

## Reverse construction for any input

Let $A$ be any union-closed family of $n$ rows with column counts at most $t$. A finite nonempty union-closed family contains its ground as its greatest row. On each of two disjoint copies of the ground, take the complements of the rows of $A$, discarding the empty complement. This gives the $L$ and $R$ groups of $n-1$ omissions. They are closed under nonempty intersections and the degree formula above holds on both grounds.

For the $M$ group we need a union-closed family $G$ of $5n-3$ rows on a third disjoint ground, with
$$
 7(|G|-d_i(G))\ge10(n-t)
$$
for every point. Its nonempty complements then give the required $5n-4=5k+6$ omissions. They keep each of the remaining exterior counts at most $N-4-10(n-t)$.

For $n=2$ use $M$ itself on a fresh copy of its four points. It has seven rows and all counts at most four. For $n\ge3$ take the product of $A$ with the five-row family
$$
 \{\varnothing,x,y,xy,xyzw\}.
$$
A product row is the union of one row from each factor on disjoint grounds. Delete three inclusion-minimal rows one after another, each time choosing a minimal row of the remaining family. This preserves closure because a minimal row cannot be the union of two other surviving rows.

On the first factor all counts are at most $5t$, so each point is absent at least $5(n-t)-3$ times. Multiplication by 7 gives the desired inequality whenever $n-t\ge1$, and for $t\ge n$ the target is nonpositive. On the second factor counts are at most $3n$, so it suffices that $7(2n-3)\ge10(n-1)$. This holds from $n=3$ onward and $t\ge1$.

The three groups now give an equality layout. The construction shows that whenever maximum count $t$ is achievable at size $n$, maximum exterior count $58+45k+10t$ is achievable at size $N$. Choosing $t=q(n)$ proves the formula. The Lean proof relabels copies on fresh grounds, takes a [product and truncates it](../formal/Frankl/ExteriorProduct.lean), verifies the [middle group](../formal/Frankl/ExteriorMiddle.lean) and [assembles the family](../formal/Frankl/ExteriorBuild.lean).

## Two small cases

| $k$ | $n$ | $q(n)$ | Rows in the minimizer | Count at each mark | Least possible exterior peak |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 1 | 82 | 41 | 68 |
| 1 | 3 | 2 | 137 | 68 | 123 |

For three rows, besides the greatest row there is another nonempty row. One point is in both. Chains containing the empty set attain the bounds for two and three rows. See [the exact small cases](../formal/Frankl/ExteriorSmall.lean).

The implication for all finite sizes uses only integer comparisons. With $n$ odd, the smallest allowed maximum integer under Frankl is $(n+1)/2$, giving a bound five above $68+50k$. An exterior bound at $68+50k$ already rules out every strict counterexample because of the factor 10 in the formula.
