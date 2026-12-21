# The 80th power has rank one or at least five

Let $G$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Bracketed powers are entrywise.

**Theorem.** If $\operatorname{rank} G^{[80]}\le4$, then some diagonal conjugate of $G$ is defined over $\mathbb F_{81}$. Equivalently, $G^{[80]}$ has rank one or rank at least five.

For ranks up to three use the [low-rank argument](power-descent.md). It remains to exclude rank four. Write
$$
 G_{ij}=x_i^\mathsf T y_j,\qquad H_{ij}=G_{ij}^{80}=u_i^\mathsf T v_j
$$
using four-dimensional vectors. By the [class bound](eight-or-nine.md), rank four for $H$ implies one of the following multiplicity lists on both sides.

| Number of classes | Doubled classes | Singletons |
| --- | ---: | ---: |
| 8 | 8 | 0 |
| 9 | 7 | 2 |

The classes on the two sides coincide by reciprocity. On each side of $H$, no four distinct projective points are collinear and no five coplanar. On each side of $G$, [any three vectors are independent](incidence.md), each projective plane contains at most six labels, and no nonzero quadric contains all sixteen points. The last fact follows from the quadratic frame identity.

## Two tensor ranks

Let the rows of $Z$ be $x_i^\mathsf T\otimes u_i^\mathsf T$ and those of $W$ be $y_i^\mathsf T\otimes v_i^\mathsf T$. Then
$$
 ZW^\mathsf T=G^{[81]}.
$$
Since Frobenius preserves rank, the product has rank four. The [tensor product rank inequality](../lean/Sic4/RankFourPower.lean) gives
$$
 \operatorname{rank}Z+\operatorname{rank}W\le20.
$$
We will prove both ranks are at least eleven.

## Quadrics from pairs of classes

Consider the doubled classes as vertices. Join two if the line through their $u$ points contains no third class, including a singleton. Each vertex misses at most two other vertices. Indeed two different three-point lines through the same vertex would put five classes in one plane. Since there are at least seven vertices, any two nonadjacent ones have a common neighbor. Thus the graph is connected, and no vertex belongs to all its edges.

Suppose $\operatorname{rank}Z\le10$. For an edge $ab$, project the four-space of $u$ modulo the two directions of $a,b$ to a two-space. This kills four independent vectors of the tensor span, two from each class by pair independence of $x$ and nonproportionality of the two $u$ points. The remaining tensor span has dimension at most six in a space of dimension eight. Choose two independent bilinear forms vanishing on it, written
$$
 A_0(x)t_0+A_1(x)t_1,\qquad B_0(x)t_0+B_1(x)t_1 .
$$
Here $t$ is the image of $u$ under the projection and is nonzero on every other class. The quadric
$$
 Q_{ab}=A_0 B_1-A_1 B_0
$$
therefore contains both points of each of the remaining doubled classes, and also the full line joining them: both linear forms in $x$ vanish along this line for the same projective $t$. It contains every singleton point.

This quadric is nonzero. If $A_0,A_1$ are independent, a zero determinant forces the second form proportional to the first by unique factorization. Otherwise the first form is $\ell(x)f(t)$, and a zero determinant forces the second to be $m(x)f(t)$ with $\ell,m$ independent. At most two remaining classes can satisfy $f(t)=0$, since the corresponding plane contains the two deleted classes as well. This loses at most four of the twelve remaining labels. The others would lie on the line $\ell=m=0$, contradicting triple independence.

## Comparing adjacent edges

Two quadrics from edges sharing a vertex contain ten common original labels. If the quadrics are nonproportional, they cannot have a common plane factor. Otherwise at least four of the ten labels lie off this plane and on the intersection line of the two remaining planes. So the two quadrics cut a complete intersection curve of degree four without isolated points.

In the eight-class case they contain five distinct lines from the five other doubled classes. This exceeds the degree. In the nine-class case they contain four distinct lines and two singleton points outside those lines. The four lines exhaust the degree and leave no component for either singleton. Here distinctness of the lines and exclusion of singletons on them both follow from triple independence.

Thus adjacent edges give the same quadric up to scalar, and by connectedness the same holds throughout the graph. Every label is covered by some edge's quadric since there is an edge avoiding its class. This contradicts the quadratic frame identity. Hence $\operatorname{rank}Z\ge11$. The column side has its own graph and the identical argument gives $\operatorname{rank}W\ge11$. This contradicts the product rank bound.

## Other powers

The same argument gives the following conditional statement for every $q=3^j$, $j\ge1$. If $G^{[q-1]}$ has rank four, it must have three proportional rows. Indeed, assuming all classes have size at most two, the proof of the [class bound](eight-or-nine.md) after its opening reduction only uses that the map $z\mapsto z^q$ is a field automorphism, that the quotient is reciprocal and that the cardinalities in the diagonal terms are fixed by that automorphism. The tensor product is now $G^{[q]}$, still of rank four. Dephasing at one member of a triple gives three rows over $\mathbb F_q$. For $q=3,9,81$ this gives descent to $\mathbb F_{81}$ by [three-row descent](rational-rows.md). In particular for $d=2,8,80$, rank at most four for $G^{[d]}$ suffices for descent to $\mathbb F_{81}$, using the [lower ranks](power-descent.md) as well.

## Verification

This proof excludes rank four for the 80th power over the algebraic closure without enumerating field extensions. It uses [three-row descent](rational-rows.md), which has a separate finite check. The tensor identity and the rank comparison are formalized. The geometry producing the lower bounds on the two tensor ranks is proved above.
