# Six free columns among any ten through 1,094 members

**AI research draft without independent human peer review.** [中文证明](six_in_ten-zh.md) · [Calculation](six_in_ten.py) · [Log](six_in_ten.txt) · [Reproduction](verification.md#six-among-ten)

**Theorem.** Let $\mathcal F$ be a finite union-closed family with nonempty union. If each point occurs in strictly fewer than half of its $m$ rows and $m\le1094$, then every ten columns contain six points containing no nonempty row. We call these six columns free. The family need not contain the empty row or satisfy minimality.

Fix ten points $V$ and assume they contain no free six. The internal family $P$ consists of the rows contained in $V$, with an empty row adjoined if necessary. We have $\tau(P)\ge5$ since a transversal of size at most four leaves at least six free points. Every eight points in $V$ give an internal row. Indeed, if the union of the rows contained in those eight misses a point, combine that point with [five free points among the other seven](seven.md). The six are free because a row contained in them cannot use the missing point. Thus every subset of size at least eight is present. We do **not** assume that seven-element subsets are present.

Apply the internal and exterior systems of the [nested pair proof](pairs.md) at $n=10,d=5$. In its notation the least sizes for transversal levels zero through five are $(0,3,6,8,9,10)$. The internal calculation uses [residue counts](residues.md), and the exterior calculation uses one branch with no bound on singleton count or fibre size. An exterior fibre $H$ consists of the traces on $V$ with one fixed nonempty outside part. It is union-closed and $A\cup B\in H$ whenever $A\in H,B\in P$.

Give row $X$ score $10000|X\cap V|-48082$. The two nonnegative combinations in [the first table](weights/10-six-in.json) and [the second table](weights/10-six-out.json) give the following lower bounds, with denominator $10^{10}$. The [integer check and rational recount](six_in_ten.py) agree before rounding.

| Rows being counted | Inequalities | Positive multipliers | Numerator |
|---|---:|---:|---:|
| Nonempty internal | 1,188 | 45 | 20,948,874,308,008,802 |
| Any one exterior fibre | 2,741 | 195 | 2,439,999,999,475 |

Hence the nonempty internal rows have integer score at least $2,094,888$, and each exterior fibre has nonnegative score. Allow the original empty row to cost $48,082$. The sum of the ten degrees is at most $10\lfloor(m-1)/2\rfloor$. This would require
$$
 2094888-48082+48082m-100000\lfloor(m-1)/2\rfloor\le0.
$$
The left side is smallest at $m=1093$ in the stated range, where it equals $432$. This proves the theorem.

The two checks share the multipliers. The [formal lemmas for nested pairs](../formal/Frankl/ExternalPairs.lean) apply to the counting steps. The two tables and this entire application have not been verified end to end in Lean. The argument does not settle the case of arbitrarily many rows.
