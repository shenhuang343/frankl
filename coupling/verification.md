# Verification of the four-point estimates

[Local proof](README.md) · [Transfer](transfer.md) · [中文证明](proof-zh.md)

Research draft without independent human peer review. The two finite proofs rely on computer enumeration. Their application to arbitrary column counts uses written entropy arguments.

## Reproduction

On Linux with Bash, Python 3.10 or later, GNU g++ with C++20, and GMP including C++ headers, run this from the repository root. No network access or floating-point optimization is needed.

```sh
bash coupling/verify.sh
```

The [script](verify.sh) stops on pipeline errors. It compiles the table constructors and streams their certificates to the verifiers. It compares outputs with the committed summaries. The large tables are generated on demand and held only in the pipe. All counts below include singletons and unused coordinates.

## Closed inputs

- [families.hpp](families.hpp) tests all positive masks, computes projected counts, and tests each sorted chain of increments against single fair-bit partners by cross multiplication.
- [check.cpp](check.cpp) constructs integer couplings. The final test reconstructs every union count from the table, checks both margins and uses integer powers for the two independent maxima over retained orders. The first denominator is $nk$, the fallback is $2nk$. All tables are serialized with denominator $2nk$.
- [replay.py](replay.py) builds the families by descending recursion, with a different filter implementation using two tokens per row. It enumerates the required pairs, checks their exact IDs in the stream, and recomputes the charges and the integer inequality. See [constructor](checked.txt) and [replay](replayed.txt) counts.
- [challenge.py](challenge.py) checks the family classification, 990 product inequalities for the allowance, the two examples, all 3,139 small tables for the denominator obstruction and seven deliberately invalid inputs. See [results](challenged.txt).

## Remaining inputs

- [support.cpp](support.cpp) checks all pairs having a nonclosed input. It uses directed integer bounds with scale 65,536. Its search starts with one count in every cell. If necessary it exchanges units, preserving both margins, and transmits the resulting table. See [counts](supports.txt).
- [catalog.py](catalog.py) generates the labels by full permutation orbits and checks stabilizer consistency, packing numbers and the upper charges. It reuses the independent fair-bit filter from the closed replay. [read.cpp](read.cpp) reconstructs the independent tables and reads a replacement exactly when the rounded inequality demands one. A direct recomputation gives [these results](read.txt). The three rounded ties need no numerical tolerance.
- Both streams use two unsigned 16-bit little-endian incidence codes, then one byte per table entry in row-major order. Both word lists are in descending mask order. The remaining-input stream has denominator $nk$. The verifier also rejects an empty stream and a false pair ID.
- The count of ordered labeled pairs is reconstructed by weighting each representative with its orbit size. Use a factor of two when the two orbit representatives are distinct, and one otherwise. The test count among remaining inputs depends on the order of orbit representatives. The weighted count must equal $65{,}535^2-4{,}959^2$.

The two paths share their certificate format and the mathematical reduction. They use separate implementations for checking the emitted tables. Agreement cannot rule out a shared mathematical error.

## A proof repair and formal scope

An initial derivation tried to repeat a same-marginal diagonal move after an earlier block had been coupled nontrivially. The two true conditional laws can differ by that point. For instance, with one uniform law on masks $1,2$ and the other concentrated on $1$, the output entropy is one bit. Coupling two uniforms instead could yield $\log_2 3$ bits. The [regression test](challenge.py) distinguishes these cases. In the [revised argument](transfer.md#3-one-label-possibly-different-histories) the diagonal move is applied to ideal uniforms only. Each arm is then corrected to its own conditional law. The two divergence costs enter separately.

The [Lean audit](../formal/README.md) includes 19 statements in the following modules.

- [CouplingCost](../formal/Frankl/CouplingCost.lean) covers removal, addition, the second-moment score and the centered error inequality.
- [CouplingVariation](../formal/Frankl/CouplingVariation.lean) proves a rational divergence estimate, finite Pinsker and the conditional square bound.
- [CouplingGain](../formal/Frankl/CouplingGain.lean) includes the missing-output split, unequal histories with stipulated cost bounds, and addition to a cell of small or zero mass.
- [CouplingRate](../formal/Frankl/CouplingRate.lean) gives the final deduction from the aggregate budgets.

The enumeration, probabilistic constructions, product consistency, chain-rule bookkeeping, derivation of all the aggregate budgets and the exact-mixture corollaries remain outside Lean. The theorem imposes a necessary condition on hypothetical counterexamples. It does not establish Frankl’s conjecture in general.
