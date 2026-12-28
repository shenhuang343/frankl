# Scope and reproduction of the face criterion

**AI research draft without independent human peer review.** [Proof](README.md) · [中文](proof-zh.md) · [Algorithms](algorithm.md) · [Lean replay](../formal/README.md)

## Formal statements

The twelve modules below add 82 audited statements. The main theorems are about arbitrary finite sets of marks $V$ and prescribed rows $P\subseteq2^V$. A test is allowed to be empty. The support may include unused marks. Neither $P$ nor an extension has to contain the empty set. The equivalences concerning existence of weights assume $V$ is nonempty and use an infinite type for labels to allow arbitrarily many new points. Every individual extension is finite.

| Step | Lean declarations and source |
| --- | --- |
| Directed cut compression and integration | [DirectionCuts](../formal/Frankl/DirectionCuts.lean), `extend`, `integrate` |
| Directional scores and cube boundaries | [DirectionalBalance](../formal/Frankl/DirectionalBalance.lean), `cost_eq`, `adjustment` |
| Transfer with the retained term in (2) | [FaceTransfer](../formal/Frankl/FaceTransfer.lean), `retained` |
| Tests with a full face and fixed-weight equivalence | [OneFace](../formal/Frankl/OneFace.lean), `reduction`, and [FaceExtensions](../formal/Frankl/FaceExtensions.lean), `extension_faces` |
| Existence of weights or strict witnesses in every direction | [SingleTests](../formal/Frankl/SingleTests.lean), `best`, and [FaceAlternative](../formal/Frankl/FaceAlternative.lean), `alternative` |
| Extension construction and characterization of FC | [TagLift](../formal/Frankl/TagLift.lean), `tag`, and [CompleteTest](../formal/Frankl/CompleteTest.lean), `iff_certificate`, `iff_negative` |
| Feasible flows and incoming cuts with real capacities | [Intake](../formal/Frankl/Intake.lean), `cut_bound`, and [DeficitEnergy](../formal/Frankl/DeficitEnergy.lean), `feasible` |
| Final equivalences for fixed weights and FC | [FaceNetwork](../formal/Frankl/FaceNetwork.lean), `Frankl.SingleFace.network_fixed` and `Frankl.SingleFace.network_complete` |

The proof uses previously checked generator lemmas in this repository. In Lean the networks have harmless loops and their flow functions are restricted by the finite sets of arcs used in the formulas. Counting the variables, algorithmic complexity, the rational search, the integer certificate formats and all program executions below are outside the formal proofs. The general Frankl conjecture remains open.

## Finite checks

* [exhaust.cpp](exhaust.cpp) independently computes the signs for all stable tests and for tests with a full lower face. It uses a union table and a subset transform. For $n=4$ there are 4,960 union-closed families, of which 77 have at least one full lower face. For every one of the 65,536 prescriptions and all $6^4$ vectors with coordinates in $\{0,\ldots,5\}$, the two violation flags agree. Of 84,934,656 comparisons, 36,963,896 have a negative witness on both sides. [Output for $1\le n\le4$](exhaust.txt).
* [validate_flows.py](validate_flows.py) compares `Face.cut` with direct minimization over all increasing subevents. It generates every possible increasing event in each dimension from zero through four and all capacity and demand vectors in $\{0,1,2,3\}^n$. The largest case runs 172,032 flow problems, using 7,581 nested pairs of events. It checks a minimum score and maximal cardinality on failure, and capacities and net inflow on success. [Output](flows.txt).
* [cases.py](cases.py) runs the [solver](solve.py) and [independent integer checker](verify.py) on all 276 prescriptions for $1\le n\le3$. It checks the [two fixtures](examples), including [Pulaj's weights and a shorter negative combination](algorithm.md#pulajs-example), and rejects six deliberate corruptions. These include a missing flow, duplicate or over-capacity arcs, a wrong potential, an invalid deletion and wrong multiplicities.
* The same script reproduces the **FC classification** of the 24 entries of Tables 1 and 2 of [C. D. Long, version 2](https://hexagonmath.org/pdf/2612.06648v2), with 17 FC and 7 non-FC. The checks concern the threshold one half. They do not verify all the optimal marked frequencies in that paper. [Output](cases.txt).

## Commands

From the repository root, with Bash, Python 3.10 or later, and a C++20 compiler supporting the undefined behavior sanitizer, run the following. The Python scripts use only the standard library.

```sh
set -eo pipefail
out59=$(mktemp -d)
g++ -std=c++20 -O3 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all fc/exhaust.cpp -o "$out59/test"
"$out59/test" | diff -u fc/exhaust.txt -
python3 -IBS fc/validate_flows.py | diff -u fc/flows.txt -
python3 -IBS fc/cases.py | diff -u fc/cases.txt -
for name in sunflower pulaj; do
    f=fc/examples/$name
    python3 -IBS fc/solve.py "$f.json" > "$out59/$name.json"
    python3 -IBS fc/verify.py "$f.json" "$out59/$name.json"
    cmp "$f.cert.json" "$out59/$name.json"
done
```

For the Lean proofs use [the full replay instructions](../formal/README.md). The integer checker does not import the solver. It reconstructs each negative witness as a family of sets and uses the input labels directly for both kinds of certificates. Finite testing can detect implementation mistakes and does not establish the universal statements by itself.
