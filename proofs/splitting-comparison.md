# Comparing the two residual splittings away from the reflections

Retain the notation of [the reflection reduction](reflections.md). We use only two realizations with the same levels, whose residual spaces satisfy $R'=TR$ for the orthogonal reflection product $T$ described there. The affected supports lie on at most two levels of $D$, which are not complementary. Write $O$ for the exterior labels outside the supports. These may include additional labels on the affected levels. Write
$$
 r_i=(u_i,w_i),\quad L_{ij}=u_i w_j^{\mathsf T},\quad
 \tau_i=w_i^{\mathsf T}u_i .
$$
Here $u_i,w_i$ are two-entry rows. The forms $H,K$ have pairings $L_{ij}+L_{ji}$ and $L_{ij}-L_{ji}$ respectively.

**Proposition.** Extend $T$ by the identity on the anchors. Then $G'=TGT$ or $G'=TG^{\rm comp}T$, where the companion transposes the residual pairing matrix.

## 1. Alignment of residual products

We have $Q'=TQ$ since $T$ commutes with $D$ and fixes the level functions. On traceless two-by-two matrices the map
$$
 \Psi(B)_i=z_i\operatorname{tr}(B\tau_i)
$$
identifies the negative trace pairing with the dot product on $Q$ by the [complement formula](residual-complement.md) and the [frame identities](incidence.md). Consequently $\Psi^{-1}T\Psi'$ is an isometry of that three-space. If necessary take the companion of the second array. This transposes the residual products and thus changes the determinant of the isometry by $-1$.

Every determinant-one isometry of the traceless matrices is inner. Indeed it preserves the nonzero alternating volume form $\operatorname{tr}(X[Y,Z])$, so preserves the Lie bracket by nondegeneracy of the trace pairing. Extending by the identity on the scalars gives an algebra automorphism, since $2XY=\operatorname{tr}(XY)I+[X,Y]$ for traceless $X,Y$. For the image matrix units $E'_{ij}$ choose a nonzero $v$ in the image of $E'_{11}$; in the basis $v,E'_{21}v$ these units are standard.

Thus a paired change of residual bases makes $\Psi'=T\Psi$. The traces of $\tau_i$ depend only on the levels, hence
$$
 \tau'_i=(T\tau)_i.
$$
In particular on $O$ we have $u'_i=\alpha_i u_i$, $w'_i=\alpha_i^{-1}w_i$ for nonzero $\alpha_i$, since both factors are nonzero. Also $P'=TPT$ gives $H(r_i',r_j')=H(r_i,r_j)$ on $O$. Consequently
$$
 \alpha_i L_{ij}=\alpha_j L_{ji}\qquad
 (i,j\in O,\ \alpha_i\ne\alpha_j).                         \tag{1}
$$
In other words the groups
$$
 A_\alpha=\langle(\alpha u_i,w_i):i\in O,\ \alpha_i=\alpha\rangle
$$
are pairwise orthogonal for the alternating form $K$.

## 2. A weighted covariance

There is a polynomial $p$ of degree at most two vanishing on all affected levels with $p_0+p_2\ne0$, writing $p(X)=p_0+p_1X+p_2X^2$. For two affected levels $d,e$ take $(X-d)(X-e)$ since $1+de\ne0$. At one level $d$ take $X-d$ if $d\ne0$, and $X^2$ otherwise. By the residual moments for $D$, in column notation,
$$
 \sum_{i\in O} p(D_{ii})\, r_i r_i^{\mathsf T}=-(p_0+p_2)H^{-1}.
 \tag{2}
$$
In particular the unscaled $r_i$ on $O$ span the four-space. If these vectors are covered by two complementary subspaces, those subspaces are $H$-orthogonal, by writing (2) in adapted coordinates.

## 3. The groups

If all $A_\alpha$ are totally isotropic for $K$, then (1) holds for all pairs. Thus $L'_{O,O}=L_{O,O}^{\mathsf T}$.

Suppose exactly one group contains a nondegenerate alternating plane. The other scaled vectors belong to its symplectic perpendicular, a nondegenerate alternating plane. They span a totally isotropic subspace and therefore occupy at most one line. Thus all the other labels in $O$ have the same two residual directions, so there are at most two by [incidence](two-anchor-recovery.md#1-the-residual-coordinates). They cannot be on a common level: equal nonzero trace would force equal residual products, contrary to [absence of active levels](no-active-levels.md). At zero trace both residual cross entries would vanish, giving opposite entries one.

In fact there are no other groups. If there were one, the main group would have dimension at most three by (1). Choose a nonzero linear functional annihilating the **unscaled** main group. Its evaluation is a nonzero function in $R$ supported on the affected supports and at most two additional labels. There are at most four distinct levels here. The four first moments against $1,\lambda,z,z^2$ force zero sum on each level by interpolation. Every additional label on a level outside the affected levels is alone there in this support and therefore has zero coefficient. We obtain a nonzero function in $R$ supported on at most two noncomplementary levels, impossible by (2). Thus $L'_{O,O}=L_{O,O}$ in this case.

If two groups contain nondegenerate alternating planes, these are the only groups and each has dimension two. By (2) their unscaled planes are complementary and $H$-orthogonal. Hence $L_{ij}+L_{ji}=0$ between them. By (1) all such pairings vanish unless the parameters are opposite. Outside that exception, again $L'_{O,O}=L_{O,O}$.

Finally either equality $L'_{O,O}=L_{O,O}$ or $L'_{O,O}=L_{O,O}^{\mathsf T}$ extends to $TL'T=L$ or $TL'T=L^{\mathsf T}$ respectively. Indeed both matrices have columns and transposed rows in $R$, on which restriction to $O$ is injective by (2). The [two-anchor formula](two-anchor-recovery.md) gives $G'=TGT$ or $G'=TG^{\rm comp}T$ with $T$ extended by the identity on the anchors. Taking the companion earlier merely interchanges the alternatives.

## 4. Opposite parameters

Suppose two groups have opposite parameters. Denote the two unscaled planes by $X,Y$. They are mutually $H$-orthogonal, hence each is nondegenerate for $H$. If $K(X,Y)=0$ then both cross pairings vanish and the preceding conclusion holds. Suppose $K(X,Y)\ne0$.

For $i$ in the first group and $j$ in the second, put $a=\lambda_i,b=\lambda_j$. The opposite-product equation in [skew-square form](six-levels.md) reduces to
$$
 K(r_i,r_j)^2=(1+a+b-ab)^2+ab=:B(a,b).                  \tag{3}
$$
Within a single level all residual directions are distinct as in [the intersection test](intersection-test.md). There are at most two labels per level in either group. Indeed, suppose three distinct directions in $X$ have common level $a$. They have $H$ norm $-q_a$. If $q_a=0$, a nonzero binary quadratic would vanish on three projective points. Otherwise choose a label $j$ in the other group with $K(\cdot,r_j)$ nonzero on $X$, possible since that group spans $Y$. By (3) the binary quadratic
$$
 K(v,r_j)^2+(B(a,b)/q_a)H(v,v)
$$
vanishes on those three directions and so identically. This is impossible since its first term has rank one and its second rank zero or two. The same proof applies to $Y$.

In each group, consider only the labels whose levels are outside the $s\le2$ affected levels. These labels already span their plane by (2), since the weight vanishes everywhere on each affected level. Project the four first moments to $X$ along $Y$ or vice versa, using the weights
$$
 l^{-2}\prod_{\lambda_*\ {\rm affected}}(l-\lambda_*)\,p(l),
 \qquad \deg p\le3-s .
 \tag{4}
$$
Thus the residuals of the remaining labels sum to zero against every such weight in their own plane. If they occupied at most two levels, interpolation would force zero sum on each. This cannot happen with one nonzero vector or two nonproportional ones. Each group therefore uses at least three different levels outside the affected levels.

The matrix of $B(a,b)$ on all cross pairs has rank three: in the monomial columns $(1,l,l^2)^{\mathsf T}$ it has coefficient matrix
$$
 \begin{pmatrix}1&2&1\\2&1&-2\\1&-2&1\end{pmatrix}
$$
of determinant $-16$, and both evaluation matrices have full rank. On the other hand (3) expresses it as a pairing between the symmetric squares of $X$ and $Y$, each of dimension three. Equality of the column and row spaces in these two factorizations gives fixed isomorphisms
$$
 C_X (1,\lambda_i,\lambda_i^2)^{\mathsf T}=r_i r_i^{\mathsf T},
 \qquad C_Y (1,\lambda_j,\lambda_j^2)^{\mathsf T}=r_j r_j^{\mathsf T}
$$
in coordinates on the respective planes. In particular no level can repeat within one group.

Each group now has at least $6-s$ labels outside the affected levels: the two independent coordinate lists of these residuals annihilate the $4-s$ independent weights (4). We claim $C_X$ maps the entire projective conic of quadratic monomials to the conic of rank-one symmetric tensors. With at least five different levels this follows by evaluating the homogeneous quartic determinant on five points. The only other case is four labels, all outside the affected levels, with $s=2$. In that case the kernel of (4) has dimension two. Writing $\omega_i$ for the nonzero factor preceding $p$ in (4), a basis is given by the evaluations of
$$
 h_i=\left(\omega_i\prod_{k\ne i}(\lambda_i-\lambda_k)\right)^{-1}
 \quad\text{and}\quad \lambda_i h_i
$$
over these four labels. Therefore $r_i=h_i U(1,\lambda_i)^{\mathsf T}$ for one invertible two-by-two matrix $U$. Its symmetric square and $C_X$ agree projectively at four conic points. They coincide projectively since these points form a projective frame: any three are independent.

Consequently $C_X$ is, up to scale, a symmetric square, since a projective isomorphism of nonsingular plane conics induces a fractional linear map on their projective-line parameters. Equivalently, writing $C_X(1,a,a^2)^{\mathsf T}$ as a symmetric two-by-two matrix, its three entries are independent quadratics with zero determinant. They have no common nonconstant factor by independence. The diagonal entries are thus relatively prime with square product, so they are squares of linear forms up to constants. Absorb the constants over the algebraic closure and choose compatible signs for the off-diagonal entry.

For any $j$ in the second group, the binary quadratic $B(a,\lambda_j)$ in the first input must therefore be a square by (3), first on the sample and then identically since at least three levels occur. Its discriminant is
$$
 b(4+b-4b^2)=b(1+b-b^2),\qquad b=\lambda_j .
$$
This cannot vanish at three distinct nonzero values of $b$. Thus the remaining case also gives $L'_{O,O}=L_{O,O}$, completing the comparison.
