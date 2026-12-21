# Finiteness of the complex shape chart

Fix an anchor $a$. Let $X_a$ consist of complex $16\times16$ matrices $G$ satisfying

$$
\operatorname{rank}G\le4,\qquad G_{ii}=1,\qquad G_{ij}G_{ji}=\frac15\ (i\ne j),
\qquad G_{ai}=1.
$$

**Theorem.** For every anchor $a$, $X_a$ is finite and every entry of every $G\in X_a$ is algebraic over $\mathbb Q$. In particular the reciprocal matrices form only finitely many classes under invertible diagonal similarity. For sixteen equiangular lines in $\mathbb C^4$ there are only finitely many labelled unitary classes, and all their oriented triple products are algebraic.

[GlobalFiniteness.lean](../lean/Sic4/GlobalFiniteness.lean) gives the matrix theorem and the physical statement for sixteen distinct lines with an unspecified common squared angle. The matrix theorem allows non-Hermitian solutions. Finiteness alone gives no count. For physical configurations the [classification](unrestricted.md) and the [reference symmetry group of order 48](../lean/Sic4/ExampleOrbit.lean) give $16!/48$ labelled unitary classes and a single class up to relabelling.

The proof turns an infinite chart into a matrix over a residue field. Its support contains a triangle and a quadrangle. The triangle forces a direct sum decomposition of a family of rank-one matrices. The quadrangle restricts how the summands can interact. In the last step both possible internal pairings in a single summand lead to the same forbidden four rectangles.

## Why this chart suffices

Every off-diagonal entry is nonzero. The [normalization](../lean/Sic4/ChartGauge.lean)
$G_{ij}\mapsto G_{ai}G_{ij}/G_{aj}$ selects exactly one representative in each diagonal similarity class. For matrices coming from unit vectors it recovers the [oriented triple products](../lean/Sic4/ShapeFiniteness.lean) based at $a$ after multiplying column $j\ne a$ by $1/5$. Equality in the chart is equivalent to unitary equivalence of the labelled lines. A finite chart therefore gives a finite set of physical representatives, even before permutations are allowed.

## From infinitely many points to a pole

If $X_a$ is infinite, one entry takes infinitely many values. Choose a sequence of points with this entry pairwise distinct. In an ultrapower of $\mathbb C$ the inverse entry is transcendental over the constants, since each nonzero polynomial has only finitely many roots. The rank factorizations pass to the ultrapower entry by entry.

Send the polynomial variable to this inverse. Localize the polynomial ring at the variable and take a dominating valuation ring. The inverse belongs to its maximal ideal, so the entry itself lies outside the ring. It cannot be on the diagonal, the anchor row or the anchor column. The triangle through the anchor therefore has a pole as well.

The same [valuation argument](../lean/Sic4/ValuativeFiniteness.lean) over $\mathbb Q$ applies directly to a transcendental entry of a single complex point. Thus excluding all poles over valuation rings containing $\mathbb Q$ gives algebraicity as well as finiteness. [Passing to an algebraic closure](../lean/Sic4/PoleExtension.lean) preserves a pole and keeps the residue characteristic zero.

## From a pole to a strict leading witness

Write $v_{ij}$ for the additive weight of $G_{ij}$, positive at a pole. The weights are skew-symmetric. A nonzero triangle weight forces a positive maximum cycle mean $\rho$. The value group is divisible in an algebraically closed field. [Finite path elimination](../lean/Sic4/PoleMaximum.lean) proves attainment using only its order and group operations. For a trial mean $t$, each path score is an affine function with slope equal to minus its length. At each elimination step the scores are finite maxima of these functions. The least trial mean making all diagonal scores nonpositive is the largest of finitely many ratios. This works even for non-Archimedean ordered groups.

The [strict potential](../lean/Sic4/PoleCycles.lean) is tight exactly on edges that belong to a closed walk of mean $\rho$. Choose nonzero field elements $z_i$ and a common scale $s$ of weight $-\rho$. The [realization lemma](../lean/Sic4/PoleScale.lean) makes $s z_iG_{ij}/z_j$ integral, with nonzero residue precisely on the tight edges. Denote the residue matrix by $N$. The witness retains the original reciprocal system, the valuation ring and the scaling.

The [reduction](../lean/Sic4/PoleReduction.lean) gives rank at most four, no digons, $N^2=0$ and

$$
  \sum_i N_{ai}N_{ib}N_{ci}N_{id}=0
  \quad\text{for all }a,b,c,d .
$$

After [removing the zero rows and columns](../lean/Sic4/PoleActive.lean), the two equations persist. The rank is three or four. In rank three, [the support](../lean/Sic4/PoleShortRank.lean) consists of all arcs around three successive nonempty classes. A [five-row determinant and a Fourier endpoint bound](leading-rank-four.md) now exclude this alternative. Both the full leading matrix and its active restriction have rank four.

The [four-class exclusion](four-critical-rectangles.md) forces a directed triangle, which attains the maximum cycle mean. A [triangle pivot and a second five-row test](critical-quadrangle.md) force a quadrangle in the same support. The second test allows missing entries in the rank-two rectangle.

## From the two cycles to a contradiction

For a full rank factorization $N=XY$ put $T_i=Y_{\cdot i}X_{i\cdot}$. The [moment argument](../lean/Sic4/PoleMoments.lean) restricts both vanishing identities to any subset whose dyad span is disjoint from the span of its complement. A nonempty such subset of span dimension $s$ has at least $2s+1$ labels.

The [four-block lemma](../lean/Sic4/PolePartition.lean) applies when the active support has a directed quadrangle, the localized moments hold on two parts $H,H^c$, and the ranks of the rows in $H^c$, the principal block on $H$, and the rows in $H$ are at most $1,2,3$, respectively. It gives four nonempty independent classes with full rank-one rectangles between successive classes. Each class contains at least three labels. The four-class exclusion gives a contradiction. The [deletion theorem](row-deletion.md) proves a stronger consequence. If the rows on $H^c$ are proportional, the rows on $H$ have rank four. Indeed the two row rank bounds already imply both sets of localized moments and the principal rank bound. The same holds for columns.

The [two-factor splitting argument](dyad-splitting.md) proves the factor inequality on a suitable decomposition. To see that the decomposition must have more than one part, fix a [directed triangle](triangle-dyads.md). If two of its edges have alternative two-step paths, a proportional family splits off. Otherwise the dyad span has dimension at most six, while an unsplittable family would require at least seven.

Each proper part has both factor ranks at most three, and the deletion theorem bounds the ranks on its complement. Counting labels leaves two or four parts. In both cases one part has factor ranks two and dyad dimension three. The [mixed-part argument](mixed-plane.md) derives four forbidden rectangles whether or not this part contains an arc. This excludes every strict leading witness. The same exclusion applies to the pole arising from a transcendental entry, giving algebraicity.

The [Lean audit](../lean/Audit.lean) tests both a matrix statement with the defining equations displayed and a vector statement with the unitary and individual phases displayed. Neither statement assumes symmetry, a degree bound or a finite-field certificate.
