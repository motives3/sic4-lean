# A lower bound for dyadic pole heights

**Theorem.** Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$. Normalize $v(2)=1$. Suppose a matrix $T$ of size sixteen over its fraction field has rank at most four, $T_{ii}=q$ with $q^2=5$, and $T_{ij}T_{ji}=1$ for $i\ne j$. Write $w_{ij}=-v(T_{ij})$. Then
$$
 \rho=\max_{\text{directed cycles }Z}\frac{\sum_{ij\in Z} w_{ij}}{|Z|}\ \ge 1 .
$$
No symmetry, Hermitian condition or bound on the residue degree is required. This is a local statement at a place with absolute ramification index one. It leaves larger poles and ramified places open.

For a complex SIC take the oriented triple field as in [the integral obstruction](dyadic.md). Dephase $\sqrt5$ times the Gram matrix at any chosen label to get such a $T$. At every unramified dyadic prime, some oriented triangle has a pole of order at least two. Indeed a shortest critical cycle has length three or four. In the first case its weight is at least three. In the second, a chord splits its weight into two integral triangle weights summing to at least four. These products are independent of the diagonal gauge. The statement about order two does not prescribe a mark. The [next step](dyadic-third-order.md) improves two to three by excluding the only quadrangle case that could attain equality.

## From the weights to the possible slopes

It suffices to maximize over simple cycles, so the maximum is attained. If every triangle has weight zero, dephasing at one label gives an integral array, excluded by [the integral obstruction](dyadic.md). Otherwise one orientation has positive weight, hence $\rho>0$.

Add a target potential minus a source potential to the weights to make all weights at most $\rho$, with equality precisely on edges of maximum-mean cycles. Indeed increase each noncritical weight by the same small rational amount preserving the bound on every simple cycle. Subtract $\rho$ and take maximum path weights from a common source. There are no positive cycles, so negating these path weights gives the required potentials. Equality around a maximizing cycle forces equality on every edge. We call this the strict gauge.

Fractional gauges can be made in a finite valued extension by adjoining a root of $2$. Scale the balanced matrix by an element of valuation $\rho$ and reduce. The resulting matrix $N$ has rank at most four. Its nonzero entries are precisely the critical edges. Each nonempty strongly connected component of the critical graph has an invertible monomial block on a shortest cycle, since a chord would shorten it. Loops and digons are impossible by skew symmetry. There is only one component with edges, as two would force rank at least six. Its labels form the core. All other labels are exterior.

The shortest cycle has length three or four. Its total weight is integral before the gauge change. Thus the only possibilities below one are
$$
 1/4,\quad 1/3,\quad 1/2,\quad 2/3,\quad 3/4 .
$$
Every critical cycle length is divisible by the reduced denominator of $\rho$.

## Exact and divided moments

Factor $T_{ij}=f_i x_j$ in four coordinates. The sixteen dyads $P_i=x_i f_i$ have invertible trace Gram $4I+J$ in characteristic zero. Thus they form a basis, and the original rank is four. Pairing against this basis gives
$$
 \sum_i P_i=4qI,\qquad
 \sum_i\operatorname{tr}(LP_i)P_i=4(L+\operatorname{tr}(L)I).
$$
In particular
$$
 \sum_x T_{ix}T_{xj}=4qT_{ij},\quad
 \sum_x T_{ix}T_{xj}T_{kx}T_{xl}
 =4(T_{ij}T_{kl}+T_{il}T_{kj}).
$$
For distinct $i,j$, the fourteen terms $T_{ij}T_{jx}T_{xi}$ with $x\ne i,j$ have sum $2q$ and square sum $-2$.

Let $a$ be a scalar of valuation $\rho$ in the strict gauge. An evaluation $Z_x$ that is an integral linear combination of $a^2 T_{ix}T_{xj}$ has first and square sums of valuation at least two. Therefore
$$
 e_2(Z)=\sum_{x<y} Z_x Z_y
 =\big((\sum_x Z_x)^2-\sum_x Z_x^2\big)/2
$$
vanishes on reduction. Polarization gives pairwise orthogonality of reduced evaluations. In particular a nonzero reduced path evaluation needs at least three positions, since its sum and second elementary sum vanish. A list of three nonzero entries then consists of three distinct scaled cube roots. A constant nonzero list has length divisible by four. A list of exactly two nonzero values with no zeros has both counts divisible by four, by applying the sum test first and the second elementary sum to the even counts.

For an internal set where every contact column has a common weight across the set, dephase at one of its labels **over the original field**. All its contact entries become units, provided the internal entries had weight zero. This follows by adding the incident weights around a triangle. After removal of the common column scales, the projective profiles differ from the balanced ones by one common diagonal transformation. In particular when the internal reduction was all ones the new normalization preserves that property and preserves all contact ratios. Divisions using the residue kernel $2O$ in the [edge tests](dyadic-edges.md) and the higher-order calculations below are made in this unramified field.

## The four-class lemma

When a shortest critical cycle has length four, choose such a cycle $V=(v_0,\ldots,v_3)$. It gives a full pivot, so
$$
 N_{xy}=\sum_j N_{x,v_{j+1}}N_{v_j,y}/N_{v_j,v_{j+1}} .
$$
Every core label has incoming and outgoing edges to the pivot by interpolation. Let $v_j\to x\to v_k$. The choices $k=j,j-1$ are impossible by digons and triangles. If $k=j+2$, there is no edge either way with $v_{j-1}$, since either would close a triangle. An extra edge to or from $v_{j+1}$ would give a single nonzero term in the formula for $N_{xx}=0$. Thus $x$ has exactly the two indicated neighbors and belongs to class $j+1$. If all such pairs instead had $k=j+1$, both neighbor sets would be singletons, again giving a unique nonzero term. The representatives themselves belong to their own classes.

Interpolation now gives four full rank-one rectangles to successive classes and zeros elsewhere. For endpoints in the preceding and following classes the intermediates are precisely one entire class. Their products, up to scale, are the coordinatewise products of its incoming and outgoing factors. The divided moments give at least three labels per class.

Opposite weights are congruent to $2\rho$ modulo integers, by following two successive links. They have absolute value strictly below $\rho$. This excludes $1/4$. The other two cases follow from [opposite classes at one half](dyadic-half.md) and [the seven-label obstruction at three quarters](dyadic-quarters.md).

## The three-class cases

At $1/3$ or $2/3$ the core splits into three classes by path lengths modulo three from a common vertex. Paths to the same endpoint agree modulo three since one can close both by the same return path. Nonzero entries go forward by one class. The ranks of the three rectangular links add to at most four. If one has rank two, the [center argument](dyadic-center.md) excludes the configuration, allowing zeros in that link and arbitrary exterior labels.

Otherwise each link has rank one and is full because every core label has an incoming and outgoing edge. When $\rho=1/3$ there are no exterior labels. For a critical triangle and any further label, the three triangles obtained by going through that label on the return from each directed edge have integral weights summing to one. Each has weight at most one, so one is critical. At both heights the [full three-class argument](dyadic-core.md) excludes a core covering all labels. At height two a [proper core](dyadic-outer.md) is also impossible. This exhausts the possibilities below one.

## Verification scope

The local target is the proposition `DyadicSlope` in [Targets.lean](../lean/Targets.lean). It uses the triangle and quadrangle alternatives above. The implication from that proposition to the two pole conclusions is checked independently in the same file. This theorem combines written arguments with Lean lemmas. The [Lean guide](../lean/README.md) lists the exact interfaces. In particular the [binary row theorem](../lean/Sic4/DyadicBinary.lean) starts at the divided seven-by-seven matrix. The reductions from the original sixteen labels, the moment expansions and the geometric case analysis are written proofs. The [third Smith bound](dyadic-height.md) is an additional local restriction when only part of the array is controlled.
