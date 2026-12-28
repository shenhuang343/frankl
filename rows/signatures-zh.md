# 投影后的最高度数、完整边数与共同生成行

**AI 研究稿，未经独立人工同行评审。** [English](signatures.md) · [主要 Lean 命题](../formal/Frankl/MinimumProjection.lean) · [复算](verification.md#edge-signatures) · [五条边的结构](bottom-zh.md)

若存在并集非空、所有点的度数严格不到行数一半的有限并封闭族，在所有这样的反例中先最小化行数，再最小化列数，取含空行的代表。各列互异，行数为奇数 $m=2D+1$。若为偶数，删除一条极小行便得更小反例。至多四行时，只要有非空真子行，它与顶行的公共点便已达到一半。若无非空真子行则至多两行，也已有一点达到一半。因此 $D\ge2$。

称度数等于 $D$ 的点为**满度点**，不能写成两个真子行的并的非空行为**生成行**。方向 $i$ 的完整边指形如 $X,X\cup\{i\}$ 的两行，其中 $i\notin X$。称 $X$ 为基行。记 $P$ 为该方向的基行族，$r=|P|$，去掉 $i$ 再合并重复行得投影 $G$。固定 $y\ne i$，令 $j$ 为含 $y$ 的基行数。

**定理一。** 设 $y$ 是满度点，且在 $G$ 中仍达到最高度数，允许并列。若没有生成行同时含 $i,y$，则
$$
 j\ge4,\qquad 2j+1\le r\le j+2^{j-2}+2.
$$
$j=4$ 时只能有 $r=9$。特别地，若 $r\le8$，则 $G$ 的每一个最高度数点 $y$ 都与 $i$ **同属某条生成行**，而且 $d_y\ge D-1$，这里不要求 $y$ 满度。

**定理二。** 若恰有三个满度点，则任取其中两个不同点 $i,y$，方向 $i$ 至少有**七条**完整边，其中至少**四条**两端都含 $y$。若 $r=7$ 或 $8$，则 $G$ 中每个最高度数点在原族中的度数都为 $D-1$，恰在两个基行中出现，并与 $i$ 同属某条生成行。

两条定理针对全局极小反例，对行数和列数都无上限。[Lean 证明](../formal/Frankl/MinimumProjection.lean)从 `Global` 指明的奇数行数、$D\ge2$、度数上限和两个极小性条件出发，不使用有限行数排除定理或熵计算。一般猜想仍未解决。

## 1. 投影与第一次删行

本节依据 [Long 的方向论证](directions-zh.md)，亦见其[五条边手稿](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/five-edges.md)。下文写出细节，列清两个后续证明的前提。

记 $Q$ 为原族中遗漏 $i$ 的行。合并重复行相当于在投影前丢弃完整边的下端，故
$$
 |G|=2D+1-r,\qquad d_G(x)=d_x-d_P(x)\quad(x\ne i).
$$
完整边有 $r$ 个上端，故 $r\le D$。若 $r=0$，则 $G$ 是行数相同而列数更少的反例。因此 $r\ge1$。有 $Q\subseteq G$，$P\subseteq Q$，并且 $P$ 中任一行与 $Q$ 中任一行取并仍在 $P$ 中。特别地，$M=\bigcup Q\in P$。在 $G$ 中，$Q\setminus P$ 里任一行的子行也都在 $Q\setminus P$ 中，否则把含 $i$ 的原像与该行取并便得到其上邻行。

取 $G$ 的一个最高度数点 $y$。置 $a=D-d_G(y)$。由极小性，$2(D-a)\ge |G|$，即 $2a<r$。又有 $a\ge j$。在 $M$ 外，每点的投影度数至多 $D-r$，因为除 $i$ 外只能在原族含 $i$ 的行中出现，还漏掉了全部 $r$ 个完整边上端。因此 $y\in M$ 且 $j\ge1$。

在含 $i$ 的行中，至少 $r-j$ 个完整边上端遗漏 $y$，所以含 $y$ 的行至多 $D-r+j$ 个。于是 $Q\setminus P$ 中至少有
$$
 d_y-(D-r+j)-j=r-a-j\ge r-2a
$$
行含 $y$。按行的大小递增排列，删去前 $r-2a$ 行。余族仍并封闭，因为若被删行能由两个真子行取并得到，至少一个是名单内更小的行。还剩 $2(D-r+a)+1\ge3$ 行。必有被删行 $X$ 漏掉某个 $d_G(z)>D-r+a$ 的点 $z$，否则剩下的度数都严格不到一半。这样的点属于 $M$，且某个基行 $A$ 不含它，因为出现在每个基行里的点，投影度数也至多 $D-r$。于是 $X\cup A$ 是含 $y$ 且不含 $z$ 的另一个基行，异于 $M$。这证明了
$$
 2\le j\le a,\qquad 2a+1\le r,\qquad r\ge5. \tag{1}
$$
特别地，若 $r\le6$，则 $a=j=2$ 且 $d_y=D$。

## 2. 只看含标记点的基行，如何恢复其他基行

若对任意 $x\ne y$，都有一行含 $y$ 而不含 $x$，称 $y$ 的列极大。$d_y\ge D-1$ 时必然如此。否则，含 $x$ 的行既包括所有含 $y$ 的行，还包括方向 $y$ 至少五条完整边的基行，矛盾。

现在设 $y$ 的列极大，且没有生成行同时含 $i,y$。任一含 $y$ 的行都包含一条最小的含 $y$ 行，后者必为生成行，故属于 $Q$。特别地，每个 $G$ 中含 $y$ 的行都含有这样的 $Q$ 中见证行，每个 $x\ne y$ 也都能被某个见证行避开。

令 $J$ 为除 $M$ 外含标记点 $y$ 的基行所组成的族，$d=|J|=j-1$。此处 $y\in M$，因为有见证行。对每个遗漏 $y$ 的基行 $A$，记
$$
 U(A)=\{B\in J:A\subseteq B\}.
$$
则 $A=(\bigcap (U(A)\cup\{M\}))\setminus\{y\}$。事实上，对 $x\in M\setminus(A\cup\{y\})$，取 $Q$ 中含 $y$ 不含 $x$ 的行 $W$。则 $W\cup A$ 是 $U(A)$ 中遗漏 $x$ 的基行。由此所有记录 $U(A)$ 互异。记它们组成的族为 $\mathcal T$，则
$$
 s=|\mathcal T|=r-j\le 2^d . \tag{2}
$$
这里不要求 $y$ 在 $G$ 中度数最高。可与[基行补集的交偏序](orders-zh.md)比较，(2) 只用含标记点的基行编码。

## 3. 哪些位置能与其他位置组成全部四种取值

对任意 $\mathcal T\subseteq 2^J$，若两个不同位置在记录中能取到全部四种组合，称这对位置被打散。令 $K$ 包含所有满足下述条件的位置，即它与其他每一个位置组成的对都被打散。记 $g=|K|,\ B_0=J\setminus K,\ b=|B_0|$，令 $p$ 表示在 $B_0$ 上的不同投影数。

**引理。** 若 $b>0$，则 $p\le2^{b-1}+1$。当 $2s>2^d$ 且 $g\ge2$ 时，
$$
 s\le d+1+\sum_{B\in K}\max(0,m_B-1),\qquad
 m_B=|\{T\in\mathcal T:B\notin T\}| . \tag{3}
$$

在 $B_0$ 上把没有被打散的点对连边，所得图没有孤立点。由 [Pajor 不等式](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Combinatorics/SetFamily/Shatter.html#Finset.card_le_card_shatterer)，投影族能打散的子集至少有 $p$ 个，它们都是这张图的独立集。取大小为 $c$ 的最大独立集 $C$，置 $W=B_0\setminus C$。两部分都非空，且各点在另一部分都有邻点。独立集在 $W$ 上若取空，有至多 $2^c$ 种选法，若取满只有一种，其他每个交集至多允许 $2^{c-1}$ 种选法。求和正是 $2^{b-1}+1$。星形图的独立集族能取到这个上界。

固定 $K$ 上的一种取值，至多有 $p$ 个记录。记 $O=\sum_{B\in K}m_B$，则
$$
 2s\le O+(g+2)p .
$$
因为只有全取和恰好漏取一个位置的 $1+g$ 种情况还需补足，分别补二和一。在 (3) 的条件下有 $(g+2)p\le s+b+1$。当 $b=0$，这由 $2^{g-1}\ge g$ 得到。$b=1$ 不可能。当 $b\ge2$，使用 $s\ge2^{g+b-1}+1$ 和
$$
 (2^g-g-2)2^{b-1}+b\ge g ,
$$
后者由 $g\ge2$ 时 $2^g\ge3g-2$ 推出。故 $O\ge s-b-1$，再减去至多 $g$ 即得 (3)。

## 4. 为同一个最高度数点分组删行

现在再假定 $y$ 满度，且其投影度数 $D-j$ 最高，仍假设没有生成行同时含 $i,y$。由 (1) 和 (2)，$s>j$ 且 $j\ge3$。把第 3 节的 $K$ 用于第 2 节的记录族。下面从极小性推出方向相反的严格不等式
$$
 \sum_{B\in K}\max(0,m_B-1)<s-j . \tag{4}
$$

固定 $B\in K$。对其他每个 $C\in J$，取值 $10$ 和 $01$ 说明 $B,C$ 不可比较，$11$ 说明存在遗漏 $y$ 的基行 $A\subseteq B\cap C$。必有 $B\cup C=M$，否则将得到一个严格包含 $B$ 的 $J$ 中成员。

用 $\mathcal L_B$ 记 $G$ 中含 $y$ 且漏掉 $M\setminus B$ 内至少一点的所有行。令 $L=\bigcap P$。有以下三个事实。

* **每行都包含 $B\setminus L$。** 取 $X\in\mathcal L_B$，设 $X$ 遗漏 $x\in M\setminus B$。在 $X$ 内取 $Q$ 中的含 $y$ 见证行 $W$。因为 $W\cup B$ 仍遗漏 $x$，它只能等于 $B$。若 $X$ 遗漏 $z\in B\setminus L$，取基行 $E$ 遗漏 $z$，则 $C=W\cup E\in J$ 且 $C\ne B$。取上段的公共基行 $A$，则 $W\cup A$ 是含标记点且同时包含于 $B,C$ 的基行，矛盾。
* **各组互不相交。** 对 $K$ 中不同于 $B$ 的 $C$，都有 $M\setminus C\subseteq B\setminus L$。
* **组的大小与度数之差。** 对 $x\in M\setminus B$，含标记点却不含 $x$ 的基行只有 $B$。其余遗漏 $x$ 的基行与 $B$ 取并后仍遗漏 $x$，故包含于 $B$。反之包含于 $B$ 的基行都遗漏 $x$。于是
$$
 d_P(x)=j-1+m_B,\qquad
 d_G(y)-d_G(x)\ge c_B:=\max(0,m_B-1).
$$
仅比较两点度数，就知 $\mathcal L_B$ 至少有 $c_B$ 行。

若 (4) 左端至少为 $s-j=r-2j$，便可在每组中按行大小递增取一段开头的行，组 $B$ 至多取 $c_B$ 行，总共取 $r-2j$ 行。每个被选行在 $G$ 中所有含 $y$ 的真子行都更早入选，因此删掉所选行后仍并封闭。$M$ 外和 $L$ 内的点度数原本至多 $D-r$。对其余各点，若有被删行遗漏该点，则在相应组里它必在 $M\setminus B$ 中，而至多有一个这样的组。故遗漏至多发生 $c_B$ 次，恰好能用度数差抵消。所有剩余度数都至多
$$
 (D-j)-(r-2j)=D-r+j ,
$$
剩余行数却为 $2(D-r+j)+1$，与极小性矛盾，得 (4)。

## 5. 推论

若 $s>2^{d-1}$，由 (3) 和 (4) 得 $g\le1$。因 $d\ge2$，这时 $b>0$。由计数引理，
$$
 s\le2^gp\le2^{d-1}+2 .
$$
若 $d=2$ 或 $3$，则 $g=1$ 也不可能。此时唯一的那个位置至多出现于 $p\le d$ 个记录，仅它一组的删行额度就至少为 $s-d-1=s-j$，与 (4) 矛盾。因此在这两个维数上 $s\le2^{d-1}+1$。由于 $s>j$，排除了 $j=3$。当 $j=4$ 时只能 $s=5$。这证明定理一的上下界。

若 $r\le8$，由 (1) 知 $j\ge2$ 且 $a\le3$，故 $d_y\ge D-1$。若 $y$ 满度，刚证的下界说明存在共同生成行。若 $d_y=D-1$，则 $j=2$，没有共同生成行会由 (2) 得到 $r\le4$。定理一得证。

设恰有三个满度点。没有生成行同时含两个满度点。否则若一条生成行含全部三个点，删掉它即可。若只含两个点，再取一条含剩余点的生成行，同时删掉这两行。两种情形都保持并封闭，且各点度数严格不到一半。这给出了 [Spence 关于三个满度点的条件](https://github.com/Fieldnote-Echo/frankl-conjecture-audit/blob/1e182bffea21048ba817ed5a94213ed0e20f7c95/frankl-conjecture-audit.tex#L427)在并封闭族一侧的表述。另见 [Long 对三个满度点的讨论](https://github.com/long-mathematics/frankl-union-closed-sets/blob/5bacb24ef68849495be2122952ee679bb4f17bf5/research/full-conjecture/projection/README.md#exactly-three-tight-columns-of-a-minimum)。

取满度方向 $i$。若 $r\le8$，由于共同生成行的结论，$G$ 中最高度数点原来都不满度。由第 1 节便有 $r\ge7$，且它们都满足 $d_y=D-1,j=2$，投影度数为 $D-3$。其余满度点在投影中因此至少损失四次。若 $r\ge9$，但满度点 $y\ne i$ 至多在三个基行中出现，则由 (2) 得 $r\le3+2^2=7$。这证明定理二。

**核验范围。** 从 `Global` 的假设到 `top_effect` 和 `triple` 的推导均有 [Lean 命题](../formal/Frankl/MinimumProjection.lean)，包括[恢复基行](../formal/Frankl/EdgeSignature.lean)、[打散点对计数](../formal/Frankl/ShatteredPairs.lean)、[分组删行](../formal/Frankl/DeletionLists.lean)及[在投影上的应用](../formal/Frankl/SignatureBands.lean)。从假想的任意反例归约到 `Global` 的过程为书面论证。另有[两套小规模检查](verification.md#edge-signatures)，推导不依赖这些枚举。
