# Nine common dyads in characteristic three

Fix two arrays of sixteen trace-one rank-one matrices in the same four-dimensional space over $\overline{\mathbb F}_3$. Within each array assume $\operatorname{tr}(P_iP_j)=-1$ for distinct labels. Equivalently, writing $P_i=y_i x_i$, the matrices $G_{ij}=x_i y_j$ have diagonal one and off-diagonal opposite products $-1$.

**Theorem.** If the arrays have nine or more dyads in common, their unordered sets coincide. The statement concerns actual dyads in the same coordinates.

We use the [frame and incidence identities](incidence.md). Remove all common dyads. The remaining lists have equal sums of tensor squares, since their original sums represent the same trace operator. Contracting one slot gives equal spans, since each list is independent. A rank-one matrix supported on $m$ old dyads with all $m$ coefficients nonzero has rank at least the sum of the two factor ranks on this support minus $m$. For $2\le m\le4$ this is at least $2\min(m,3)-m\ge2$ by triple independence. For $m=5$ it is at least $4+3-5=2$ by the five-label bound. A new trace-one dyad cannot be supported on a single position, since then it would equal that old dyad.

## 1. Six old dyads

There is at most one additional projective rank-one point in the span of any six original dyads. Indeed a full-support rank-one combination requires the two factor ranks to be three and four by the product rank bound. Transpose if needed so that the six original rows $X$ have rank three and the six original columns $Y$ have rank four. Write $D,E$ for matrices whose rows are bases of $\ker Y$ and $\ker X^\mathsf T$, respectively. For coefficients $c_i\ne0$, the combination $Y\operatorname{diag}(c)X$ has rank one exactly when
$$
 D\operatorname{diag}(1/c_i)E^\mathsf T=0 .
 \tag{1}
$$
This says $\operatorname{diag}(c)\operatorname{im}X$ contains $\ker Y$, since their dimensions are three and two.

Two distinct additional points would give a projective pencil in this linear system for the reciprocals, with homogeneous coordinate functions $\ell_i$ in two variables. None vanishes identically. Form the binary quintic matrix
$$
 P(t)=\sum_i \left(\prod_{j\ne i}\ell_j(t)\right)P_i .
$$
It has vanishing two-by-two minors identically by (1). If $m\ge2$ of the $\ell_i$ have the same root, divide out the common factor of order $m-1$ and evaluate there. This gives a nonzero rank-one point of support $m$. Values $2,\ldots,5$ are impossible, and six simultaneous zeros contradict independence of the two parameter vectors. Thus the six roots are distinct. The matrix has no common zero of its entries, and at the roots it gives the original dyads up to scale.

Factor $P(t)=y(t)x(t)$ in homogeneous polynomials. To justify this take a nonzero column, divide by the gcd of its entries, and use the minors to see that every column is a polynomial multiple of this primitive column. The degrees add to five. They are at least three for $y$ and two for $x$, since the original column and row spans have dimensions four and three. Thus the four coordinates of $y(t)$ form a basis of the binary cubics.

Write $d(t)=\operatorname{tr}P(t)$. It is a nonzero quintic. For each of the ten exterior labels $h$,
$$
 (x_h y(t))(x(t)y_h)=-d(t)
 \tag{2}
$$
by testing the linear combination against $P_h$. The ten cubic factors $x_h y(t)$ are projectively distinct since the $x_h$ are pairwise independent. A quintic has at most ten cubic divisors up to scale by choosing three of its five roots with multiplicity. Equality forces all roots simple, since any repeated root gives the same divisor from two choices. Every triple of roots must therefore occur. The three cubics containing two fixed roots lie in a two-dimensional space, contradicting triple independence of the corresponding rows. This proves the assertion. In particular the two lists cannot differ in only six positions.

## 2. Seven old dyads

If seven positions remain, a new dyad supported on six of them needs that six-set planar on one side. There is at most one such subset on each side: two would share five points spanning a plane and put all seven in the plane. By Section 1 at most two new dyads can have support six. Take two having full support seven.

Both old factor ranks are four, so (1) holds again, now by containment of a three-space in a four-space. The two new points give a binary sextic matrix $P(t)$ as before. A common root of two through five linear forms is impossible by the same support argument. If six share a root, the two full-support reciprocal vectors are proportional on these six coordinates. Their original coefficient lists are therefore also proportional there, and a combination of the two new dyads gives a single old dyad up to scale. This contradicts independence on both sides for the new pair. Seven common zeros are impossible. Thus the roots are distinct, and $P(t)=y(t)x(t)$ with each factor a complete basis of binary cubics.

Now $d(t)=\operatorname{tr}P(t)$ is a sextic and (2) holds for the nine exterior labels. It has a simple root. Otherwise the multiplicities are $6$, $4+2$, $3+3$ or $2+2+2$, giving respectively $1,3,4,7$ cubic divisors up to scale. None permits nine distinct directions.

## 3. The derivative obstruction

Let $A$ be the binary septic cutting out the seven old parameters and $[t,u]$ the determinant of their parameter vectors. The alternating biform
$$
 [t,u]\big((x(t)y(u))(x(u)y(t))+d(t)d(u)\big)
$$
has bidegree $(7,7)$ and vanishes on the seven-by-seven grid. Evaluation of binary septics there in one variable has kernel spanned by $A$, so the biform is $A(t)B(u)-A(u)B(t)$ for a septic $B$. Indeed extend $A$ to a basis and the alternating block on the other seven coordinates vanishes.

Choose an affine chart centered at a simple root of $d$. It is not a root of $A$, since the original dyads have nonzero trace. Differentiate in the first variable on the diagonal. Up to sign this gives
$$
 A^2(B/A)'=2d^2 .
$$
The derivative would have a zero of exact order two, impossible in characteristic three since its quadratic coefficient is three times the cubic coefficient of the regular power series for $B/A$. This excludes the last change and proves the theorem.
