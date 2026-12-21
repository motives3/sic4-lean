# From marked graphs to a common Gram span

[The uniqueness argument](unrestricted.md) uses twelve real Gram matrices. It needs one real vector $w$ that works in every block. Solving each entry separately would lose this condition.

## Representatives and labels

A product of overlaps specifies a directed multigraph. Summation over its vertices turns it into a scalar. We use the difference of the real parts of the sums for the input SIC and for the reference. Relabelling the vertices leaves a sum unchanged. Reversing every arc conjugates it, so it leaves the real part unchanged.

[The entry map](../lean/Sic4/ReplayQuery.lean) reduces the two triangles of each real Gram difference to 11,792 marked requests. The check on the lower triangle verifies the selector in **both** orders. Reordering the free vertices, changing the three distinguished labels together and reversing all edges account for different drawings of the same request. The graph code retains multiplicities.

For marks numbered $0,1,2$, the indicator of distinctness is

$$
1-[0=1]-[0=2]-[1=2]+2[0=1=2].
$$

Here the brackets compare label assignments. Auxiliary vertices remain unrestricted. [Five roots](../lean/Sic4/ReplayFive.lean) supply the corresponding unrestricted sums, including any loops created by the identifications. The square-root factor is checked against the parity of the original length.

## Local graph checks

The [graph table](../lean/Sic4/ReplayRecords.lean) stores a representative, a sparse row and the instructions for deriving it. An internal pointer gives the number of an earlier node, a permutation and a reversal bit. A dictionary reference instead supplies the graph whose moment is a coordinate of the input vector. [Induction on the node number](../lean/Sic4/ReplayGraph.lean) proves the interpretation of every row in a verified prefix. Looking up a child restores its name in the coordinates of the parent. The [inverse lookup](../lean/Sic4/ReplayGraphTables.lean) is checked on all $7!$ permutations.

Each five by five minor vanishes because the Gram matrix has rank at most four. Multiplication by a fixed monomial and summation over the label assignments give a linear equation. [The determinant check](../lean/Sic4/ReplayPatterns.lean) matches each of the $120$ terms with its graph pointer before using the signed row sum. The monomial stays fixed while the column endpoints permute. A [table of eighteen patterns](../lean/Sic4/ReplayTipTable.lean) gives the contribution of the five new edges. Of the 8,194 input slots, 6,645 contain selected minors. An unused slot must decode to zero.

## Exact elimination

For a row with signed coefficients $a_j$, the [integer code](../lean/Sic4/ReplayLinearDigits.lean) is $\sum_j a_j B^j$, where $B=2^{62}$. The checker carries an upper bound on the sum of absolute coefficients through each combination. When the code vanishes and this bound is strictly less than $B$, reduction modulo $B$ gives $a_0=0$. Division by $B$ and induction give the other coefficients. This test permits signed digits without ambiguity.

Each of the 9,743 new equations has a positive integer multiplier and a combination of earlier equations. The [triangular checks](../lean/Sic4/ReplayLinearBank.lean) therefore preserve vanishing. The [readout checks](../lean/Sic4/ReplayLinearQueries.lean) clear the denominators of the 11,792 outputs. Two pairs of graph coordinates have repeated coefficients. The [parameter map](../lean/Sic4/ReplayLinearTarget.lean) adds coordinates 539 and 540 to coordinates 245 and 256, respectively, using zero-based indices. This gives the same 539 real parameters for every query.

[The graph induction](../lean/Sic4/ReplayGraphAll.lean) covers the entire table. The [minor](../lean/Sic4/ReplayMinorRanges.lean) and [request](../lean/Sic4/ReplayQueryRanges.lean) proofs extend the initial intervals to all roots. The resulting [common span](../lean/Sic4/ReplaySpan.lean) and the [diagonal certificate](diagonal-certificate.md) yield the [classification](../lean/FullClassification.lean).
