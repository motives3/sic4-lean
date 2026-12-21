# A mixed plane cover for rank-four reciprocal matrices

Work over an algebraically closed field of characteristic three.
Let $H_{ij}=x_i^\mathsf T D y_j$ have rank four, with $D$ invertible,
$H_{ii}=H_{ij}H_{ji}=1$. Collapse proportional rows to single
representatives. The columns obey the identical equivalence
relation by entrywise reciprocity. Write $n$ for the number of
remaining labels.

**Proposition.** If $n\ge10$, there exist projective planes
$\Pi_X,\Pi_Y$ such that every label satisfies $x_i\in\Pi_X$ or
$y_i\in\Pi_Y$.

In matrix language, some nonzero vector in the column space of
$H$ and some nonzero vector in its row space have disjoint
supports. Equivalently, a partition $S\sqcup T$ exists with
$\operatorname{rank} H_{S,*}, \operatorname{rank} H_{*,T}\le3$.
The two planes need not occur on the same side of the
factorization.

This proof strengthens the [ten-point exclusion](reciprocal-position.md).
We detail the changes so that uses of general position there can
be checked individually.

## 1. Absence of a cover bounds all plane sections

Assume no such pair of planes exists. Put
$C=\langle y_i x_i^\mathsf T\rangle$. Section 1 of the linked proof
gives $\dim C\le8$ and finiteness of the projective rank-one locus
in $C$. Indeed a nonzero trace-zero rank-one element in $CD$
would give exactly a forbidden mixed cover.

Any five of the dyads are independent. If a minimal relation has
$m\le5$ nonzero coefficients, the ranks $a,b$ of the two projections
of its support satisfy $a+b\le m$ by the product rank inequality.
Distinct labels give $a,b\ge2$ (a one-term relation is impossible).
Thus the ranks are $(2,2)$ or $(2,3)$ up to interchange. Inside
$\mathbb P^{ab-1}$ the span of the dyads in this minimal relation
has dimension $m-2$, and the rank-one variety has dimension
$a+b-2$. Their intersection has dimension at least
$$
 (m-2)+(a+b-2)-(ab-1)\ \ge\ 1
$$
in both cases. This contradicts finiteness. The same dimension
argument also excludes three simultaneous collinear points, by
using the projective plane spanned by their independent dyads
inside the two-by-two matrix space.

On the other hand, dyads on any plane $\ell(x)=0$ span at most
four dimensions. The map $y x^\mathsf T\mapsto \ell(x)y$ on $C$
is surjective, since the partners of labels outside that plane
span all of $Y$ by absence of a cover. Its kernel has dimension
at most four. The transposed statement holds too. Thus every
plane on either side contains at most four labels, and every
line at most three by adjoining an outside point.

## 2. Passing to ten labels

Select any ten labels. Every nine of them still have no mixed
cover, since each plane accounts for at most four. On any such
nine, the dyads have rank eight. In fact if four are coplanar on
either side, their independent dyads and the surjectivity argument
of Section 1 already give rank at least eight. Otherwise both
projections are in linear general position and Section 1 of the
linked proof applies. This also proves absence of a coordinate
vector in $UV$ on the ten labels. We now use $C$ for their span,
which must coincide with the original $C$.

Any seven dyads are independent. For a minimal relation of length
six or seven both projections have rank four, impossible by the
product rank inequality. On either side the squares of any seven
vectors are independent as well. In a relation of length $m\le7$
on squares, the underlying vectors must have rank at most $m/2$.
The only possibility for distinct points under the plane bound is
four collinear points, which was excluded above.

## 3. Quadrics and syzygies

The argument of Section 2 of the linked proof still rules out nine
points on a twisted cubic. It uses rank eight for their dyads and
absence of coordinate vectors for the other factor on eight or
nine labels. The latter follows since at most four points are
coplanar. In particular we still have $h_x,h_y\ge8$, as follows.

If three independent quadrics contain all ten points on one side,
each is irreducible since two planes cover at most eight points.
Two of the quadrics intersect in a complete intersection of degree
four. If it has a plane conic component, including two distinct
intersecting lines, some nonzero linear combination of the quadrics
vanishes on the plane, by restriction to that conic. This contradicts
irreducibility. If all components are lines, four distinct lines
are required since three lines cover at most nine points. But three
pairwise skew lines determine a unique quadric. Indeed in coordinates
putting two on complementary two-spaces and the third on the graph
of the identity, the bilinear cross block has to be skew. Thus
among the four lines some two meet, which was excluded above.

A plane component of degree at least three would force both quadratic restrictions to that plane to vanish identically, contrary to irreducibility. The remaining possibilities are an irreducible quartic and a
twisted cubic together with a line. The first is excluded exactly
as before by Bézout. In the second at least seven points lie on
the cubic, so the three quadrics vanish identically on it and
force all ten points onto it.

For Section 3 of the linked proof, $\dim U^2 V=10$ follows from
the product rank inequality. On any $m\le10$ labels the quadratic
rank is at least $\min(m,7)$ and the linear rank on the other
side is four for $m\ge5$, so their sum exceeds $m$. The common
factor case for alternating forms still fails, since at least six
labels lie outside a given plane and their partners span. The
rest of that section and all of Section 4 are unchanged. In
particular the pairing normal form and the shared projection (1)
remain valid.

## 4. The two projection ranks

Section 5 of the linked proof applies when $r\le5$. The at least
nine distinct affine points there cannot be covered by two lines,
since each such line lifts to a plane containing at most four
labels. Thus their conic remains irreducible.

When $r=6$, there are at least eight distinct projected points
$z_i$ in Section 6. Indeed the points with $s_i\ne0$ are distinct,
and among at most four labels with $s_i=0$ at most three can
project to any one point by the line bound. At most four distinct
projected points lie on a line.

Here is a precise replacement for the cubic intersection argument.
Write $F=z\times B$ as there. Suppose its entries have no common
factor. The fixed locus $F=0$ is finite. Choose a line missing this
locus and take it as the line $s=0$ in auxiliary coordinates
$(a_1,a_2,s)$, conjugating the quadratic map $B$ accordingly.
On this line $B_3$ cannot vanish identically. Otherwise a binary
cubic $a_1B_2-a_2B_1$ has a root there, producing a fixed point.
The two cubics
$$
 s B_1-a_1 B_3,\qquad s B_2-a_2 B_3
$$
meet off the line exactly at fixed points. On the line they
intersect in length at least two, since adding $s$ to their ideal
gives the binary quadratic $B_3$ there. The quotient by $s$ has length two and hence bounds the original local intersection lengths from below in total. They share no component,
and Bézout leaves at most seven distinct fixed points.

If the vector $F$ has greatest common divisor a linear
form $f$, write $F=f F'$. From $z^\mathsf T F'=0$ we obtain
$F'=z\times A z$ with a constant matrix $A$. For example, the
kernel of multiplying triples of quadratics by the coordinate
row has dimension $18-10=8$, and the indicated matrices give an
eight-dimensional family modulo scalars. The residual points are
eigenlines of $A$. Since this locus is finite it contains at most
three points, giving at most seven distinct points including the
line $f=0$. The cases of greatest common divisor of degree two or
three now follow verbatim from Section 6, using the original
coordinates. This proves the proposition.

## Application

For the entrywise 80th power of a ternary array satisfying the original opposite-product equations, the [line and plane bounds](eight-or-nine.md) and [tensor argument](tensor-gap.md) exclude rank four.
