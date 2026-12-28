# Verification of the subcube statements

**AI research draft without independent human peer review.** [Proof](README.md) · [中文证明](proof-zh.md) · [Original problem](https://arxiv.org/pdf/1310.8179#page=17)

## What is quantified

The declarations use the namespace `Frankl.EdgeStability`. The equality for the infimum is [`ellis_eleven`](../formal/Frankl/DyadicWitness.lean). The preceding `dyadic_minimum` proves the stronger assertion that the infimum is a minimum.

| Mathematical object | Lean interpretation |
|---|---|
| Vertices and dimension | Vertices are finite sets of coordinates. A ground `V` has dimension `V.card`. Its vertices form `V.powerset`. The general inequalities are polymorphic in the coordinate type. The infimum uses all finite subsets of $\mathbb N$ as grounds, so it includes a copy of every finite cube. |
| Subcube | `tile V S W` leaves $S\subseteq V$ free and fixes every other bit to its value in $W$. The predicate `Box V C` allows all choices, including singletons and the full cube. The cardinality is $2^{\lvert S\rvert}$. |
| Distance and adjacency | `dist` is the sum of the two set difference cardinalities. At the vertex level distance one defines an edge. Applied to families it counts the symmetric difference. |
| Boundary | `links A B` counts ordered adjacent pairs from $A$ to $B$. Thus `arcs A` counts each internal edge twice, and `edgeBoundary V A` counts each crossing edge once. `edge_identity` proves their sum is $n m$. |
| Allowed sizes | $m=2^d$ with $d$ a natural number, including zero. In particular $A$ cannot be empty. |
| Distance constraint | For every subcube, $m\le 2^j D(A,C)$. The lower bound even works with only size-$m$ subcubes. The definition of `values` and the witness still quantify over **all** sizes. |
| Objective | `normalized V A d` is $\lvert\partial A\rvert/m-(n-d)$. Since $m=2^d$, this is Ellis's excess divided by $m$. |
| Index | $j\ge1$. For $j=0$, a one-vertex subcube contained in the family violates the distance constraint. The theorem uses no convention about an empty infimum. |

## Formal coverage

The [project audit](../formal/README.md) adds 103 statements for this argument. The proof is independent of the enumerations below. Each item links to the implementation.

1. [CubeMetric](../formal/Frankl/CubeMetric.lean), [CubeStack](../formal/Frankl/CubeStack.lean) and [Subcubes](../formal/Frankl/Subcubes.lean) put distances, edges, arbitrary faces and subcubes on actual finite sets.
2. [StabilityRate](../formal/Frankl/StabilityRate.lean) and [CubeStability](../formal/Frankl/CubeStability.lean) prove the sharp linear estimate. The final lemma in [DyadicWitness](../formal/Frankl/DyadicWitness.lean) shows optimality by a square with three vertices.
3. [HalfProfile](../formal/Frankl/HalfProfile.lean), [CubeOutside](../formal/Frankl/CubeOutside.lean) and [HalfCube](../formal/Frankl/HalfCube.lean) prove the numerical profile inequalities and the two exterior cases. The small-slice argument uses recursion by the number of remaining vertices.
4. [DyadicCube](../formal/Frankl/DyadicCube.lean) proves the reduction to a cube of the same size and the integer inequality for the doubled internal edge count. [CubeBoundary](../formal/Frankl/CubeBoundary.lean) converts that inequality to the usual boundary.
5. [DyadicWitness](../formal/Frankl/DyadicWitness.lean) verifies all the distance tests for the example, computes its boundary and proves the statement about the minimum over all dimensions.

## Independent finite checks

Run from the repository root with Bash, Python 3.10 or later, and a C++20 compiler. The flag `-mpopcnt` is an optional speedup on x86 processors with POPCNT. Omit it elsewhere.

```bash
set -eo pipefail
d=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -mpopcnt -fsanitize=undefined -fno-sanitize-recover=all stability/cubes.cpp -o "$d/cubes"
"$d/cubes" | diff -u stability/cubes.txt -
python3 -IBS stability/check.py | diff -u stability/check.txt -
echo 'Both stability transcripts match.'
```

* [C++](cubes.cpp) visits families of every power-of-two size in dimensions zero through five, requiring the all-zero vertex to be present. Translating the cube by a vertex of a nonempty family always achieves this and preserves all the quantities tested. In the output `tested` counts actual iterations, and `labelled` gives the total number before this restriction. Double counting families with a distinguished vertex gives `labelled = tested * N / m` where $N=2^n$. For $n=5,m=16$ there are 300,540,195 iterations covering all 601,080,390 families. The program counts internal edges by bit shifts, compares against every same-size subcube, and tests the strict half threshold. It checks $j=1,\ldots,\max(1,d-1)$. Larger $j$ impose the same condition once every positive distance qualifies, and $j2^{-j}$ is nonincreasing. [Output](cubes.txt)
* The last columns count subcubes, families at distance at least $m/2$, those attaining the half bound at that distance threshold, and equalities at each tested $j$. All are counts in the tested sample.
* [Python](check.py) enumerates all nonempty subsets through dimension four without the translation reduction. It constructs all $3^n$ oriented subcubes from ternary patterns, computes the edge boundary directly and checks the sharp linear rate with integer powers. For power-of-two sizes it reproduces the C++ counts on the shared sample. It also checks 2,177,939 large-slice parameter cases through $r=12$ and constructs the examples through $j=16$. [Output](check.txt)

Finite checking helps identify interpretation and implementation errors. The conclusions for unbounded dimensions and all positive indices are proved in Lean.
