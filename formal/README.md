# Formal checks of selected lemmas

Lean 4.37.1, Mathlib v4.37.1. See [the Chinese proof audit](../audit/density-zh.md) for the connection with the density argument.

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
| [Cut](Frankl/Cut.lean) | The incoming-edge bound on arbitrary subsets of a rising support, from size-wise tests |
| [Arrows](Frankl/Arrows.lean) | Existence and uniqueness of the closure, and injections between generator classes |
| [Transfer](Frankl/Transfer.lean) | The grouped payment at one destination, for all real truncation parameters |

The real-weight level-set argument, the translation from a grouped sum to the variation of a function, the greedy order, the closing induction and the certificate computations are outside this formalization. There is no end-to-end Lean theorem about Frankl’s conjecture here.
