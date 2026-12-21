# Deleting a family of proportional rows or columns

Let $N$ be the active matrix of a [strict leading witness](finiteness-status.md), indexed by $I$. For $H\subseteq I$ write

$$
 r(H)=\operatorname{rank}N_{H,I},\qquad
 c(H)=\operatorname{rank}N_{I,H},\qquad
 p(H)=\operatorname{rank}N_{H,H}.
$$

**Deletion theorem.** If $r(I\setminus H)\le1$, then $r(H)=4$. If $c(I\setminus H)\le1$, then $c(H)=4$.

The [Lean statement](../lean/Sic4/PoleStability.lean) treats row deletion and column deletion separately. Both apply to any subset, with no hypothesis about components or local moments.

## Local moments and loss of rank

Say $H$ carries the moments if, for all $a,b,u,v\in I$,

$$
 \sum_{j\in H} N_{aj}N_{jb}=0,\qquad
 \sum_{j\in H} N_{aj}N_{jb}N_{uj}N_{jv}=0 .
$$

Suppose $H$ carries them and $r(H)\le3$. If $H$ is nonempty then some vertex has no successor in $H$. Indeed, otherwise choose a [minimal nonempty subset](../lean/Sic4/PoleSink.lean) $S\subseteq H$ closed under successors within $H$. Its vertices still have successors in $S$. The subset of targets of these arcs is itself closed and nonempty. By minimality every vertex of $S$ also has a predecessor in $S$.

With all outer labels in $S$, the two moment sums on $H$ reduce to sums on $S$ since the first arc cannot leave $S$ within $H$. Thus $N_{S,S}$ has both moments and no zero rows or columns. Its rank is at most three. The [local rank-three exclusion](../lean/Sic4/PolePrincipal.lean) applies to these labels in the original reciprocal Gram. The Fourier count still sees all sixteen labels. This contradiction proves the assertion.

In particular $p(H)\le2$. If $p(H)=3$, restricting the rows on $H$ to columns in $H$ preserves their entire rank. The restriction is then injective on the row span, so no nonzero row can vanish in the principal block. This contradicts the preceding sink argument. Also, a sequence $a\to b\to c\to d$ in $H$ would give a triangular submatrix on rows $a,b,c$ and columns $b,c,d$ with nonzero diagonal, since loops and opposite arcs are absent. Thus $H$ has no such walk, even with repeated vertices.

## Proof of the deletion theorem

Suppose $r(H)\le3$ and $r(I\setminus H)\le1$. The row spaces form a direct sum since the total rank is four. Each moment identity is a linear dependence between entire rows when the last outer label varies. Its coefficients are $N_{aj}$ or $N_{aj}N_{jb}N_{uj}$. Hence the two sums vanish [separately on both parts](../lean/Sic4/PoleRowSplit.lean). The preceding argument gives $p(H)\le2$. These are exactly the rank bounds and moments needed in the [two-part reduction](../lean/Sic4/PolePartition.lean). A [quadrangle](critical-quadrangle.md) exists in the same matrix. The resulting [four critical rectangles](four-critical-rectangles.md) are impossible.

For columns, [transpose the restrictions](../lean/Sic4/PoleRestrictions.lean). Transposition reverses the order of the four classes and exchanges incoming and outgoing edges. Both moment identities persist with the outer labels exchanged. The proof uses the same local exclusions.

## A consequence for a direct summand of dyads

For nonempty $H$ carrying the moments, $r(H)=4$ if and only if $c(H)=4$. Indeed, when $r(H)\le3$, a sink in $H$ gives a nonzero row vanishing on all its columns. These columns cannot span the full column space. Apply the same reasoning to the transpose.

Take a full rank factorization $N=XY$ and let $T_i=Y_{\cdot i}X_{i\cdot}$. Suppose $H$ and its complement are nonempty and their dyad spans intersect trivially. Let $s$ be the dimension of the span for $H$. The [component estimate](../lean/Sic4/PoleMoments.lean) gives $|H|\ge2s+1$, and both parts carry the moments. A singleton cannot carry even the first moment, as every vertex has an incoming and an outgoing arc. Therefore $2s+1\le14$, so $s\le6$.

The [piece bound](../lean/Sic4/PolePiece.lean) assumes the further inequality $r(H)+c(H)\le s+1$. Then these two ranks cannot both be four. Both are at most three, $p(H)\le2$, and the deletion theorem forces **both** complementary ranks to be at least two. The [splitting argument](dyad-splitting.md) constructs a decomposition for which every part has the required factor bound.
