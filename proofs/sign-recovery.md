# Recovering the signs of marked triples

This note gives the common-row rank argument and a proof using four-column independence. The [one-edge proof](one-edge.md) removes that assumption and [the square-field argument](square-fields.md) improves the relative degree bound to two.

Let $G$ be the Gram matrix of a four-dimensional complex SIC and put $u_{ijk}=G_{ij}G_{jk}G_{ki}$. Fix a label $a$ and write

$$
K=\mathbb Q(u_{ijk}:i,j,k),\qquad F_a=\mathbb Q(u_{aij}^2:i,j).
$$

All raw triples are rational functions of the [triples through the mark](../lean/Sic4/RawPhaseField.lean). Using raw triples matters because an embedding fixing $F_a$ could move $\sqrt5$.

* The square table at $a$ and the two lists $(u_{abj})_j,(u_{acj})_j$ for any distinct $a,b,c$ determine the labelled lines up to unitary equivalence.
* At most seven additional marked triples generate $K$ over $F_a$. In particular $[K:F_a]\le128$. If $ab,ac$ are [good edges](edge-products.md#good-edges), then $K=F_a$.
* Under the additional hypothesis that every four columns of the frame are independent, a single list suffices. One can choose at most four generators from that list, so $[K:F_a]\le16$. A single good edge through $a$ then implies $K=F_a$.

The [degree bounds](../lean/Sic4/MarkDegree.lean) are relative to the field of squares.

## Three common rows

Dephase two frames at $a$. Their Gram entries differ by signs if their raw marked squares agree. Agreement of the two raw lists gives three common rows, indexed by $a,b,c$. In the [matrix comparison](../lean/Sic4/SignComparison.lean), $T$ has rank at most four, diagonal one, opposite products $1/5$ off the diagonal and entries $T_{ij}=\pm G_{ij}$. The signs in opposite positions agree.

Let $D=G-T$. If the vectors of the common labels span dimension $k$, the common columns span a space $U$ of dimension $k$. The image of $D$ lies in the sum of the two column spaces, of dimension at most $8-k$. It vanishes on the common row coordinates. Restriction to those coordinates is injective on $U$ by positivity of the corresponding Gram block. Thus [the rank of $D$ is at most $8-2k$](../lean/Sic4/SignRows.lean). Any three SIC vectors are independent and any seven span. Consequently $\operatorname{rank}D\le2$, and a nonzero $D$ has at least ten active labels, those with nonzero rows.

Join two active labels when their entry changes sign. Both matrices satisfy $G^2=4G$ and $T^2=4T$. Hence $D$ kills a common column, all of whose coordinates are nonzero. Each active label therefore has at least two neighbors. At a changed pair $ij$, the [rank-two pivot](../lean/Sic4/SignPivot.lean) gives

$$
D_{kl}=\frac{D_{kj}D_{il}}{D_{ij}}+\frac{D_{ki}D_{jl}}{D_{ji}}.
$$

Let $B$ be the neighbors of $i$ and $C$ the remaining active labels, including $i$. The rows of $D$ in $C$ are nonzero multiples of row $i$. Thus $D[C,B]=2G[C,B]$ has rank one. Two proportional restricted columns give a nonzero linear combination of their vectors orthogonal to the vectors in $C$, so $|C|\le6$. Now $|B|\ge4$. Three proportional restricted columns give two independent orthogonal differences, so $|C|\le2$ by independence of any three vectors in $C$. See the [rectangle bound](../lean/Sic4/SignIncidence.lean).

Choosing a vertex and removing all its nonneighbors including itself removes at most two vertices at a time. This produces [four mutually changed labels](../lean/Sic4/SignGraph.lean). Pivot at two of them, $i,j$, and write $X_k=D_{kj}D_{ik}/D_{ij}$ for each remaining label. The pivot formula, zero diagonal and opposite products $4/5$ at the changes yield

$$
D_{kl}D_{lk}=2X_kX_l+8/5.
$$

Taking $k=l$ gives $X_k^2=-4/5$ while distinct $k,l$ give $X_kX_l=-2/5$. Squaring the latter contradicts the former. This proves equality of the Gram matrices.

## Two common rows under four-column independence

Assume every four frame columns are independent and $a,b$ give common rows. Now $\operatorname{rank}D\le4$. Both matrices are Hermitian since the signs agree at opposite entries. For $E=4I-G-T$ one has $E^2+D^2=16I$. It follows that $\operatorname{tr}(D^2)\le16\operatorname{rank}D\le64$. Each ordered change contributes $4/5$, so [at most 80 ordered entries change](../lean/Sic4/SignEnergy.lean). Among the fourteen other labels, the simple graph of agreements has at least $14\cdot13-80=102$ ordered edges.

An invertible common principal block of order four determines a corner from its row and column on the block, by the [rank-four pivot](../lean/Sic4/SignSpan.lean). For an agreement edge $ij$, use the block $a,b,i,j$. Any two distinct common neighbors of $i,j$ must agree. If $D\ne0$, every vertex $y$ in an agreement clique has a flip to some $x$ outside the clique, since otherwise there would be three common rows. The vertex $x$ agrees with at most one member of the clique, by the same pivot. A clique of size five would therefore supply four columns on which row $x$ changes sign. Pivot on those four to get $T_{xa}=-G_{xa}$, impossible. These are the [two graph restrictions](../lean/Sic4/SignLink.lean).

For a graph on $m$ vertices, if the degree sum on each edge is at most $s$, summing over edges and applying Cauchy–Schwarz bounds the ordered edge count by $ms/2$. Here $s=14$ would give only 98. Otherwise take an edge with degree sum greater than 14. Its endpoints and common neighbors form a clique of size $c=3$ or $4$. Each outsider has at most one neighbor in this clique. In the remaining graph each adjacent pair has at most two common neighbors, so its degree sum is at most $14-c+2\le13$. The [total ordered count](../lean/Sic4/SignCounting.lean) is bounded by

$$
c(c-1)+2(14-c)+\lfloor 13(14-c)/2\rfloor<102.
$$

This proves the [single-list conclusion](../lean/Sic4/OneEdge.lean).

## Field descent and the seven generators

Let $\sigma$ be a field embedding of $\mathbb C$ into itself fixing the marked squares. Put $d_i=\sigma(G_{ai})/G_{ai}$. The matrix $T=\operatorname{diag}(d)\sigma(G)\operatorname{diag}(d)^{-1}$ has the same row and column at $a$ as $G$. Its entry ratio $T_{ij}/G_{ij}$ equals $\sigma(u_{aij})/u_{aij}$ by the rational opposite products. This [change of gauge](../lean/Sic4/RawPhaseGauge.lean) avoids any assumption that $\sigma$ commutes with complex conjugation. The common-row results and [field descent](../lean/Sic4/PhaseDescent.lean) therefore recover $K$ from $F_a$ and the specified lists.

For $a\ne b$ the fourteen raw values $u_{abj}$ with $j\ne a,b$ sum to $2/5$ and have modulus $1/(5\sqrt5)$. Remove inclusion-minimal nonempty zero subsums until no further removal is possible. At least five terms remain, and each removal takes at least two terms. There are at most four removed groups. Within a group the terms whose signs change under $\sigma$ sum to zero. Minimality means either all or none change. The remainder is fixed by its sum and the absence of zero subsums. Thus [one representative per group](../lean/Sic4/EdgeSelection.lean) suffices to determine the row. When a specified value lies outside $F_a$, some embedding moves it. The changed terms of that row sum to zero, so the first group can be chosen to contain the specified index by minimizing a zero subsum containing it. Any smaller zero subsum avoiding that index could be removed from this group, contradicting minimality.

If the entire first row belongs to $F_a$, at most four more generators suffice. Otherwise include a movable $u_{abc}$ among its representatives and select representatives for row $ac$. They recover $u_{acb}$ and hence $u_{abc}$ because the two have nonzero rational product. [Deleting this redundant choice](../lean/Sic4/EdgeGenerators.lean) leaves at most seven. Each generator has square in $F_a$ and costs at most a factor of two in degree.

On a good edge the entire row is fixed. With two such edges the same three-row argument also [strengthens the edge-product criterion](../lean/Sic4/AdjacentField.lean) over a base containing $\sqrt5$ and the sixteenth roots of unity.

## Detecting the standard class

The [permutation test](../lean/Sic4/SquareRecognition.lean) uses one permutation on every index, including the mark. By labelled recovery, a nonidentity permutation preserving the marked squares and the two specified lists gives a nontrivial unitary symmetry. Conversely any such symmetry preserves these data. The [recognition theorem](recognition.md) therefore identifies the standard class exactly when such a permutation exists. No existence of a permutation follows from the field degree bound alone.
