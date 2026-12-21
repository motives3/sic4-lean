# Reconstruction from equilibrium weights

Let $n\ge2$ and let $k$ be a field in which $2n(n+1)$ is invertible. Let $P_i=y_i x_i$ be $n^2$ rank-one matrices of trace one with $\operatorname{tr}(P_iP_j)=c=1/(n+1)$ for distinct labels. Write $G_{ij}=x_i y_j$. Rows and columns may be independent. Put $d=n/(n+1)$.

For symmetric hollow arrays $h$, define the equilibrium space by

$$
\mathcal E(P)=\left\{h\mid\left[P_i,\sum_j h_{ij}P_j\right]=0\text{ for every }i\right\}.
$$

**Theorem.** For two such configurations on the same labels, inclusion $\mathcal E(P)\subseteq\mathcal E(P')$ implies that $G'$ is diagonally similar to $G$ or $G^t$. The [formal proof](../lean/Sic4/EquilibriumRecovery.lean) treats $n=4$.

## An alternating form

The trace Gram is $dI+cJ$, with $J$ all ones. It is invertible, so the $P_i$ are a basis. Testing on that basis gives

$$
\sum_iP_i=nI,\qquad \sum_i\operatorname{tr}(P_i X)P_i=d(X+\operatorname{tr}(X)I).
$$

Set $e_i=P_i-I/n$. They span the traceless matrices with the single relation $\sum_i e_i=0$. Given a subspace $E$ of equilibria, solve for alternating arrays $v$ satisfying

$$
\sum_j v_{ijk}=0,\qquad \sum_j h_{ij} v_{ijk}=0\quad(h\in E,\ i,k\text{ arbitrary}).
$$

The array $b_{ijk}=\operatorname{tr}([P_i,P_j]P_k)$ is a solution. It is nonzero by the basis property and the perfect trace pairing.

At each $i$, the rows of the full space map onto the traceless centralizer of $P_i$ under $h\mapsto\sum_j h_{ij}e_j$. To see this, polarize a two-by-two minor of a variable matrix into a symmetric bilinear form $B$ and take $h_{ij}=B(P_i,P_j)$. The differential vanishes along the tangent directions of the rank-one cone. In a basis with $P_i=E_{11}$, the matrices $N_i$ representing $B(P_i,-)$ under trace span the entire lower $(n-1)$-square block, as seen by taking minors on rows $1,a$ and columns $1,b$. The span of the minors is invariant under a basis change by Cauchy–Binet. The frame identity maps each row to $d(N_i-\operatorname{tr}(N_i)I/n)$. These matrices commute with $P_i$ and fill its traceless centralizer, since removing the scalar part is injective on the lower block.

## Why the solution space is a line

Suppose $E$ has this row-spanning property. The unweighted equations make $v$ a trilinear form on the traceless matrices in the $e_i$ coordinates. Represent $v(e_i,e_j,-)$ by $X_{ij}$ using the trace pairing. By alternation and the weighted equations, $X_{ij}$ is orthogonal to the centralizers at $i$ and $j$, hence belongs to both commutator images.

For $i\ne j$ these images meet in $k[P_i,P_j]$. Indeed split the underlying space as the span of $y_i,y_j$ and the common kernel of $x_i,x_j$. This is a direct sum since $1-c\ne0$. Both projectors are supported on the first block. The off-block columns in the intersection must belong to both image lines, hence vanish, and likewise for the rows. In the first block the intersection is the orthogonal complement of $I_2,P_i,P_j$. These three matrices are independent since the two projectors do not commute. Their commutator spans the complement.

Thus $X_{ij}=\lambda_{ij}[P_i,P_j]$ with $\lambda_{ij}=\lambda_{ji}$. For fixed $i$ join $j,k$ when $b_{ijk}\ne0$. Write $f_{ijk}=\operatorname{tr}(P_iP_jP_k)$. For distinct labels the frame identity gives

$$
\sum_l b_{ijl} b_{ilk}
=d\operatorname{tr}([P_i,P_j][P_k,P_i])
=d(f_{ijk}+f_{ikj}-2c^2).
$$

If $j,k$ were nonadjacent without a common neighbor, this would give $f_{ijk}=f_{ikj}=c^2$, contradicting $f_{ijk}f_{ikj}=c^3$. Alternation gives $\lambda_{ij}=\lambda_{ik}$ along edges. Connectivity and symmetry make all coefficients equal.

## Orientation and diagonal gauge

For the second configuration, $b'$ solves the first system by inclusion. To determine its scale, contract both remaining indices:

$$
\sum_{p,q} b_{ipq}b_{jpq}=-2d^2(n\operatorname{tr}(P_iP_j)-1).
$$

Summing in $q$ first gives $d\sum_p\operatorname{tr}([P_i,P_p][P_j,P_p])$. Expansion and the two frame identities give the formula. Its off-diagonal entries are nonzero. Thus $b'=\pm b$. The preceding triangle identity determines the sums of opposite triple traces, and $b$ determines their differences. A sign change interchanges the orientations.

Scale $G$ diagonally so its first row is all ones. Its first column is then known, and for distinct noninitial labels $G_{ij}=f_{0ij}/c$. This proves the theorem. For complex SICs diagonal scaling between Hermitian Gram matrices of these overlaps can be chosen unitary. Equal Gram matrices give an isometry of the spans. Applying this to a permutation recovers exactly the [unitary and antiunitary permutations](../lean/Sic4/EquilibriumSymmetry.lean).

## A smaller system at the reference array

For a smaller $E$ the linear solution space may have dimension greater than one. In a basis of this space, linearize the quadratic contraction above on symmetric matrices. Denote the linear map by $C$ and the prescribed contraction by $C_0$. Solve $C(B)=C_0$. If some covector $a$ satisfies $Za=0$ for every $Z\in\ker C$ and $Ba\ne0$, then $Ba$ spans the desired line. Indeed $bb^t$ in coefficient coordinates is one solution.

The [reference check](../checks/reconstruction.py) uses the three [singular biforms](stresses.md) over $\mathbb F_{81}$. The linear system has rank 555 on 560 coordinates. Its solution space has dimension five and the contraction has rank nine on the fifteen pair products. The check recovers the line and verifies it against the reference triple traces. The rank data here concern this explicit configuration.
