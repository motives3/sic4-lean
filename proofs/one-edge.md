# Reconstruction from one edge

Let $G$ be the Gram matrix of a complex SIC in dimension four. Put $u_{ijk}=G_{ij}G_{jk}G_{ki}$. Fix any $a\ne b$. The data

$$
(u_{aij}^2)_{i,j},\qquad (u_{abj})_{j\ne a,b}
$$

determine the labelled lines up to unitary equivalence. If [no nonempty subset of the fourteen entries sums to zero](edge-products.md#good-edges), the squares alone suffice. Each occurrence of a repeated value is counted separately.

This proof supplies the edge degree bounds used in [reconstruction from the squares alone](square-rigidity.md). It also applies to a second matrix without Hermitian symmetry in the two-row step.

After dephasing at $a$, two candidate Gram matrices agree up to signs, since their entry ratios are the ratios of marked triples. The first row agrees and the list gives a second common row. It remains to prove [the following matrix assertion](../lean/Sic4/FlipRigidity.lean).

**Two common rows.** Suppose $T$ has rank at most four, diagonal one, opposite products $1/5$ off the diagonal and entries $T_{ij}=\pm G_{ij}$. If rows $a,b$ agree with those of $G$, then $T=G$. No independence assumption on four selected columns is needed.

## Polarizing a change

The ratios agree at opposite entries, so $T_{ij}/G_{ij}=T_{ji}/G_{ji}$. In particular $T$ is Hermitian. Both matrices satisfy $G^2=4G$, $T^2=4T$ and the polarized SIC identity. For a common column $a$ and any $x$, set

$$
B_x=\{j:T_{jx}\ne G_{jx}\},\qquad f_j=5G_{ja}G_{jx}.
$$

The polarized identity gives $\sum_j5G_{ij}^2 f_j=8f_i$. The corresponding equation for $T$ has identical squared coefficients and replaces $f_j$ by $-f_j$ precisely on $B_x$. Subtraction gives the [restriction identity](../lean/Sic4/FlipPolar.lean)

$$
\sum_{j\in B_x}5G_{ij}^2 f_j=8\,1_{B_x}(i) f_i
\quad\text{for all }i.
$$

On $B_x$ the entries of $f$ have modulus one. Removing the diagonal leaves a matrix $A$ with zero diagonal and unit off-diagonal entries $5G_{ij}^2$, with $Af=3f$.

* On a nonempty support of any eigenvector with eigenvalue three, the largest coordinate in modulus gives [at least four labels](../lean/Sic4/FlipSize.lean). With exactly four, equality forces a common modulus and $5G_{ij}^2 f_j=f_i$ at every distinct pair. Multiplication around triangles makes their products real. Such a [real quartet](../lean/Sic4/FlipFour.lean) identifies the standard class. The [prescribed quartet](../lean/Sic4/FlipQuartet.lean) itself spans the four-space because mixed signs are impossible and the positive Gram block is invertible.
* On at most five labels, a flat eigenvector $f$ spans the [entire eigenspace](../lean/Sic4/FlipFlat.lean). Normalize its entries to modulus one. The matrix $A+I-ff^*$ has zero diagonal, with squared row norm $2(|B_x|-1)-6\le2$. Each absolute row sum is at most $\sqrt8<4$. A second eigenvector orthogonal to $f$ would have eigenvalue four for this matrix.

For any pair $x,y$, let $d_{xy}$ count the indices $i$ where the product of the three signs on $ixy$ is negative. Switching $T$ by a diagonal sign matrix makes column $x$ common, and the changes in column $y$ are exactly these indices. The first edge moment leaves a zero sum on the changes. At least five unchanged unit phases are needed to sum to $2\sqrt5$. We conclude that [every $d_{xy}$ is zero or between four and nine](../lean/Sic4/FlipDistance.lean).

## Counting the columns of degree five

Suppose $G\ne T$. None of the other fourteen columns is unchanged, by [three-row recovery](sign-recovery.md#three-common-rows). Write $d_x=|B_x|$. Whenever $d_x\le5$, polarize against both common columns. Uniqueness of the eigenvector and cancellation of $G_{jx}$ show that columns $a,b$ are proportional on $B_x$. A four-element support would span the four-space, contradicting independence of the two common labels. Thus $d_x\ge5$.

For two five-sets $B_x,B_y$ that intersect, the two ratios between common columns agree at any shared label. The union has at most six labels since any seven SIC vectors span. Hence $|B_x\mathbin{\triangle} B_y|\le2$. This symmetric difference, or its complement in all sixteen labels, counts the negative triangles on $xy$ according to the sign on $xy$. The distance bound forces [the sets to be equal](../lean/Sic4/FlipGraph.lean).

Each five-set occurs at most twice. Indeed, polarizing all its columns against $a$ makes them proportional on this same set. Three such columns would yield two independent differences orthogonal to five vectors, of which any three are independent. This is the [rectangle argument](../lean/Sic4/FlipIncidence.lean). At most two disjoint five-sets fit among fourteen labels, so at most four columns have degree five. The [ordered change count](../lean/Sic4/FlipCount.lean) satisfies

$$
m=\sum_x d_x\ge 14\cdot 6-4=80.
$$

## Why eighty changes are impossible

Let $B$ be four times the orthogonal projection onto the span of columns $a,b$ of $G$. Then $B=G_{:,I}(G_{I,I})^{-1}G_{I,:}$ for $I=\{a,b\}$. In particular $B^2=4B$, $\operatorname{tr}B=8$, and $GB=TB=4B$. Subtract $B$ and write $X=G-B$, $Y=T-B$. Both are Hermitian with $X^2=4X$, $Y^2=4Y$. Since every changed ordered entry contributes $4/5$,

$$
\frac45m=\operatorname{tr}\big((X-Y)^2\big)=64-2\operatorname{tr}(XY),
\qquad \|XY\|_F^2=16\operatorname{tr}(XY).
$$

Thus equality must hold, $XY=0$ and $GT=4B$. For $i\notin I$ comparison of the two diagonals gives

$$
4-\frac25d_i=(GT)_{ii}=4B_{ii}
=2-10\operatorname{Re}u_{abi}.
$$

Since $d_i\ge5$, all fourteen normalized real parts $r_i=5\sqrt5\operatorname{Re}u_{abi}$ belong to $[0,1]$. The [marked moments](../lean/Sic4/Marked.lean) would give $6=\sum_i r_i^2\le\sum_i r_i=2\sqrt5$. This [strict energy argument](../lean/Sic4/FlipStrict.lean) rules out the last case.

## Comparing two inputs

The [reconstruction theorem](../lean/Sic4/OneEdge.lean) follows. On a good edge the first moment rules out any changes on the list. Equality of squares at one mark also implies equality of squares everywhere by multiplying three triangles through the mark and cancelling the three rational opposite products.

If the first SIC is nonstandard, a second labelled class with the same marked squares must differ on **five to nine** of the fourteen entries on **every** edge. Zero changes would give reconstruction, and four would give a real quartet. This [separation statement](../lean/Sic4/FlipComparison.lean) applies even when the two inputs have no known arithmetic relationship. Thus a nonidentity permutation preserving the marked squares and changing at most four entries on any single edge [detects the standard class](../lean/Sic4/SquareRecognition.lean). The permutation acts on every index, including the mark.
