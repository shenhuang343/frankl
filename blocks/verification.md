# Verification of the block estimates

[中文主证明](proof-zh.md) · [渐近证明](forecast-zh.md) · [English](README.md) · [Asymptotic argument](forecast.md)

The estimates are analytic. The scripts below are reproducible tests and checks on constants, with no large numerical certificate. The manuscript has not had human peer review.

From the repository root, with Python 3.10 or newer, run

```sh
python3 -IBS blocks/count.py | diff -u blocks/count.txt -
python3 -IBS blocks/kernel.py | diff -u blocks/kernel.txt -
```

## Private projections and constants

[The counting test](count.py) visits all nonempty union-closed families on one through four labelled points, allowing unused points, with all partitions of those points. The four-point list is also checked by testing each of the 65,535 nonempty candidates directly. This gives 75,019 pairs of families and partitions, with 1,302,613 ordered pairs of realized supports. For a fibre of size $n$ and partition of it into cells of sizes $n_i$, the program uses $\prod_i n_i^{n_i}$ to express the entropy as $\log_2 n - n^{-1}\log_2(\prod_i n_i^{n_i})$. Thus the conditional charges in (3) can be compared with projection counts by integer arithmetic. The test includes partitions that violate the half cap, since the projection bound works for those as well. Only the final bound on $L$ is tested on the 489 examples with nonempty union passing the cap.

[The output](count.txt) also checks the rounding of (1), $\kappa/4$ and the reciprocal square root in the consequence of (2). A collection of $r+1$ singleton supports with unit charges gives equality in (4) and detects a spuriously decreased rank. This algebraic example needs no closure. The test for the product of private projection counts rejects both a missing target and a target with one pattern removed.

During development the integer elimination loop read an entry from a row before its preceding pivot update. There is a two-row regression test for this. The expected number on four points was also corrected to 4,959 by excluding the empty family. These were test implementation errors. No enumeration assumption enters the proof.

## Forecasts

[The matrix test](kernel.py) uses arbitrary rational masses and synthetic charges on small Boolean supports. It reconstructs the basis by weighted orthogonalization and checks the moment and trace identities exactly. It then recomputes the prediction errors, tests the triangular determinant, evaluates the product of the squared singular values by a Gram determinant and checks the identity used in (15). There are [225 tests](kernel.txt), with 280 retained directions in total. All 132 tests having at least one such direction detect the deletion of the quadratic subtraction in the lifting identity. The 93 empty lists check the empty determinant convention. The examples do not assert that the charges arise from an actual union-closed family. The tests complement the genuine examples above.

## Formal scope

* [BlockKernel](../formal/Frankl/BlockKernel.lean) constructs a projection on finite weighted functions, handles dependent columns and proves `rank_bound` under the affine spanning and support hypotheses on the charges.
* [BlockTrace](../formal/Frankl/BlockTrace.lean) proves the price identity, the second moment from it, the entropy split in nats, the cost from the pointwise cap, and the identity for lifting a vector. Division by $\ln 2$ gives the entropy split in bits.
* [BlockRate](../formal/Frankl/BlockRate.lean) proves the algebra in (7) given its two scalar inputs, the summed comparison, and (8) and (1) from the listed inequalities. In `finite`, $D$ is the output support entropy, $C$ is $\mathbb E W\ell_U$, and $V$ is $\mathbb E W^2$.
* [BlockLift](../formal/Frankl/BlockLift.lean) checks the prediction error transfer, the bound on the number of small singular values given their product, and several estimates in the trace argument.

The [replay instructions](../formal/README.md) cover these modules. The chain rule applications, analytic binary product estimates, Hilbert space and singular value arguments, exponential moment estimate, and passage to the limit still require the written proof. Neither (1) nor (2) is an end-to-end formal theorem here.
