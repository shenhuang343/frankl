# Formal checks of selected lemmas

Lean 4.37.1, Mathlib v4.37.1. See the [density audit](../audit/density-zh.md) and the [entropy audit](../audit/entropy-zh.md) for the connection with the two arguments.

```sh
cd formal
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose Frankl
```

The [recorded output](check.txt) gives the theorem types, axiom reports and kernel replay. None of these files import an earlier paper’s formalization. The modules use finite sets, natural numbers and the reals in Mathlib.

| Module | What the checked statements cover |
|---|---|
| [Profile](Frankl/Profile.lean) | Binary edge numbers, the two-face inequality and the gap at a power of two |
| [Loss](Frankl/Loss.lean) | The arithmetic needed when a set is split along a coordinate |
| [Faces](Frankl/Faces.lean) | The two faces of an actual downset, outgoing edges and the two shortfall counts |
| [Geometry](Frankl/Geometry.lean) | The edge bound including interior points, and a missing coordinate at equality |
| [Shortfall](Frankl/Shortfall.lean) | The arbitrary-order refinement of cube isoperimetry from [Lemma 1](../boundary/README.md), including orders exceeding the dimension |
| [Reserve](Frankl/Reserve.lean) | The disjoint partition of edges and the deduction for a finite family of nested levels with explicit pointwise caps. Covers the accounting in (6) with even a separate order allowed per level |
| [Cut](Frankl/Cut.lean) | The incoming-edge bound on arbitrary subsets of a rising support, from size-wise tests |
| [Arrows](Frankl/Arrows.lean) | Existence and uniqueness of the closure, and injections between generator classes |
| [Transfer](Frankl/Transfer.lean) | The grouped payment at one destination, for all real truncation parameters |
| [Delayed](Frankl/Delayed.lean) | The adjusted decreasing factor and comparison for all arrows at one destination, including the two-source case in [the delayed estimate](../layers/README.md) |
| [Allocation](Frankl/Allocation.lean) | Layer-by-layer compensation, bounds on shares, the finite telescoping identity and the formula for the remaining drop |
| [Credit](Frankl/Credit.lean) | The extra deduction from a weighted sign, including all incoming classes at an arbitrary destination in [the joint estimate](../joint/README.md) |
| [Fibre](Frankl/Fibre.lean) | The total number of omissions in an arbitrary subset of directions in a generator class |
| [Prefix](Frankl/Prefix.lean) | Sizes of lifted events, inclusion for nonconsecutive prefixes and the characterization of an omitted coordinate in an ideal |
| [Information](Frankl/Information.lean) | Finite log-sum with zeros, variational bound, posterior samples, both marginals and the entropy bound for any finite mark channel with positive overlap |
| [Finite](Frankl/Finite.lean) | The four-union score on a lattice, including arbitrary weights with the stated marginal and common join. The thinning algebra and the final two constants given the entropy and mask inequalities |
| [Support](Frankl/Support.lean) | The two bounds on the number of columns of a separated union-closed family with minimal maximum frequency below one half |

The real-weight level-set argument, the translation from a grouped sum to the variation of a function, the greedy order, the closing induction and the certificate computations are outside this formalization. The entropy arguments about conditioning on prefixes, the analytic lower estimates of Dumitru and Shao–Zhou, and the conversion of all numerical witnesses into theorems remain outside the formalization. There is no end-to-end Lean theorem about Frankl’s conjecture here.

## Separate kernel checks

The [kernel report](kernels.json) covers 70 audited statements together with their dependencies. The Lean default and paranoid checkers, lean4lean, nanoda, con-leche and con-ron accepted the export. All 70 axiom reports list `propext`, `Classical.choice` and `Quot.sound`. The uncompressed NDJSON export used for this run has SHA-256 `cfbd4b720095f3942e0c49cb33862cacaff8e94f8821bac79743e71a7f6ca54f`. Build and resolution show as skipped in the JSON because the kernel comparison operates on a completed export. The ordinary build and Lean replay run before it.

On Linux with bubblewrap and user namespaces, run `bash replay.sh` from `formal/`. On a minimal host where mounting `/run/user` fails, the [wrapper](sandbox.py) provides an empty temporary parent for just that mount.

```sh
COMPARATOR_BWRAP="$PWD/sandbox.py" bash replay.sh
```
