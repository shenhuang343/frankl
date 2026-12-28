# Two bases cover all columns within one of the degree cap

**AI research draft without independent human peer review.** [中文](cover-zh.md) · [Lean proof](../formal/Frankl/TwoBases.lean) · [Checks](verification.md#two-covering-bases) · [Projection and deletion](signatures.md#1-projection-and-the-first-deletion)

Suppose a finite union-closed family with nonempty union has all degrees strictly below half its size. Minimize the number of rows, then the number of columns, taking a representative $\mathcal F$ containing the empty row. Write $m=2D+1$ for its size, $d_x$ for the degree of $x$ and $\delta_x=D-d_x$ for its deficit. A point of degree $D$ is tight.

Fix any coordinate $i$. Write $Q$ for the rows omitting $i$. The **bases** are the rows of $Q$ that remain in $\mathcal F$ on adjoining $i$. Let $P$ be the family of bases, $r=|P|$, $M=\bigcup Q$, and let $G$ be the projection deleting $i$ and identifying duplicates.

**Theorem.** Among points of maximum degree in $G$, choose $y$ occurring in as few bases as possible. There are two distinct bases $B,C$ properly below $M$, with $y\in B\setminus C$, satisfying both conclusions.

* At least two distinct bases are proper subsets of both $B$ and $C$.
* Whenever $x\ne i$ and $x\notin B\cup C$,
$$
                         d_x\le d_y-2 . \tag{1}
$$

Thus $B\cup C$ covers all points of degree at least $D-1$ except possibly $i$. If $y$ is not tight, the same holds for degree at least $D-2$. The theorem applies in every direction with no upper bound on the number of rows, columns or complete edges.

For five or six edges, [Long, version 10](https://hexagonmath.org/pdf/2612.01184v10), Lemma 11, gives the score estimate used in the [directional argument](directions-zh.md). We obtain the corresponding inequality for arbitrary $r$, retaining a coefficient depending on $d_y$ and the entire weight of the intersection. The proof uses minimality and requires no numerical exclusion interval.

## 1. Choosing the two bases

Write $j_x=d_P(x)$ and $\alpha_x=D-d_G(x)=\delta_x+j_x$ for $x\ne i$. Take
$$
 a=\min_{x\ne i}\alpha_x,\qquad
 y\in\arg\min_{\alpha_x=a} j_x .
$$
By the [deletion argument](signatures.md#1-projection-and-the-first-deletion), $2\le j_y\le a$, $2a<r$, and there are $X\in Q\setminus P$ and $z\ne i$ such that
$$
                 y\in X,\quad z\notin X,\quad \alpha_z<r-a . \tag{2}
$$

Here is a recap. A projection losing no rows would reduce the ground size. Thus $G$ has fewer rows and maximal degree at least half its size $2D+1-r$, giving $2a<r$. At least $r-j_y$ rows containing $i$ omit $y$, so at least $r-a-j_y\ge r-2a$ members of $Q\setminus P$ contain $y$. Delete from $G$ the first $r-2a$ of these in order of increasing size. Union closure persists because any proper subrow in $G$ of a deleted row that contains $y$ belongs to the same list and occurs earlier. If (2) failed, all degrees in the remaining $2(D-r+a)+1$ rows would be at most $D-r+a$, contradicting minimality.

The union of a base with any member of $Q$ is a base, so $M\in P$. Outside $M$, projected degrees are at most $D-r$. Thus $y,z\in M$. Some base omits $y$ and some base omits $z$ since $j_y,j_z<r$. Let
$$
 B=\bigcup\{R\in Q:z\notin R\},\qquad
 C=\bigcup\{R\in Q:y\notin R\}.
$$
Each union uses at least one base, hence is itself a base. Since $X\subseteq B$, we have $y\in B\setminus C$. In particular $B,M$ are distinct bases through $y$, giving the asserted $j_y\ge2$.

## 2. Bases properly below both

At least one base, $M$, contains both $y,z$. Thus at least
$$
        r+1-j_y-j_z\ \ge\ 2+\delta_y+\delta_z \tag{3}
$$
bases omit both. Here $j_y=a-\delta_y$ and $j_z\le r-a-1-\delta_z$. All these bases lie in $B\cap C$ and differ from $B$.

If $z\in C$, they also differ from $C$. If $z\notin C$, we have $C\subsetneq B$ and all $r-j_y$ bases omitting $y$ omit both. Removing $C$ still leaves $r-j_y-1\ge a\ge2$ bases. In either case we can select distinct bases $A,L$ properly below both $B$ and $C$. More precisely, the number of such bases is at least the right side of (3) minus $\mathbf 1_{\{z\notin C\}}$.

If $j_y=2$ and $z\in C$, then $B\cup C=M$, since $B\cup C$ is a base through $y$ strictly larger than $B$. This equality is unnecessary in general.

## 3. Two strict inequalities

Suppose $x\ne i$ and $x\notin B\cup C$. By maximality of $B,C$, every row of $Q$ through $x$ contains both $y$ and $z$. Base $B$ contains $y$ but misses $x$, giving $j_x<j_y$. Our choice among tied projected maxima rules out $\alpha_x=a$. Hence
$$
 d_y-d_x = \bigl(d_G(y)-d_G(x)\bigr)+(j_y-j_x)\ \ge\ 1+1 .
$$
This proves (1). In case of equality each difference is exactly one, so $B$ is the only base containing $y$ but missing $x$.

## 4. Weighted consequence

Take arbitrary nonnegative weights $w_x$ and write $s(R)=\sum_{x\in R}w_x$, $W=\sum_{x\ne i}w_x$ and $\sigma_i=\sum_{x\ne i}w_x\delta_x$. Then
$$
 s(B)+s(C)+\frac{\sigma_i}{2+\delta_y}
        \ \ge\ W+s(B\cap C)
        \ \ge\ W+\frac{s(A)+s(L)}2 . \tag{4}
$$
For the first step, pay for each missing point using (1) and apply inclusion-exclusion. The second step follows from the two inclusions. For total weight one, use $W=1-w_i$ and, if desired, replace the fraction on the left by the larger allowance $\tfrac12\sum_x w_x\delta_x$. The four bases $A,L,B,C$ are distinct and all differ from $M$. The weights need no restriction to maximal columns.

## 5. Two local examples

For this section take just the base data and nonnegative integer labels for the deficits. We make no assumption that a counterexample realizes these labels. Words denote sets of letters. Adjoin two common points $a_0,b_0$ to each displayed row to form $P$, and let these two points vary freely to form $Q$.

* Use $\varnothing,u,v,uv,uvw,uvwy,uvwyx,uvwyxh$ with $\delta_x=1,\delta_h=3$ and all other labels zero. Both $x$ and $y$ attain the minimum $\alpha=3$, but $j_y=3,j_x=2$. Choosing $y$ and then $z=x$ misses $x,h$, including $x$ of deficit one. Choosing $x$ instead and taking $z=h$ misses just $h$, whose deficit exceeds that of $x$ by exactly two.
* Use $\varnothing,u,v,uv,uvy,uvz,uvyz,uvyzx$ with $\delta_x=3$ the only nonzero label. Choosing $y,z$ gives incomparable bases and still misses $x$.

The [Lean file](../formal/Frankl/TwoBases.lean) proves `cover`, `strict_drop`, `equal_case`, `weighted` and `four_rows` from the stated `Global` assumptions. See the [written normalization](signatures.md) from an arbitrary hypothetical failure. [Small tests](verification.md#two-covering-bases) include base families on up to five points. Frankl's conjecture remains open in this draft.
