# A nine-point bound for points in linear general position in a reciprocal matrix

Work over an algebraically closed field of characteristic three. Let
$H=(x_i^\mathsf T D y_j)$ be a matrix of rank four with $D$ invertible,
$H_{ii}=1$ and $H_{ij}H_{ji}=1$ for every $i,j$. Here $x_i$ and $y_i$
are columns in four-spaces $X,Y$ respectively.

**Theorem.** A subset of the labels on which every four $x_i$ and
every four $y_i$ are independent has size at most nine.

Thus in the [power rank test](power-descent.md) for $H=G^{[80]}$ of rank four, among any ten
representatives of distinct proportionality classes at least four of
the corresponding projective row points or at least four of the
column points are coplanar. The points in this conclusion are those
of $H$, not the original points of $G$.

We may restrict to ten labels in linear general position on both
sides. All claims below are conditional on this assumption. The proof
uses no prescribed symmetry, coordinates of the entries or finite
extension degree.

## 1. A finite linear section

Let $C$ denote the vector space spanned by $y_i x_i^\mathsf T$.
Write $P_i=y_i x_i^\mathsf T D$. Then $P_i-I$ are traceless and
mutually orthogonal for the trace pairing, since $4=1$ in the field.
The pairing on the fifteen-space of traceless matrices is
nondegenerate. Its totally isotropic subspaces have dimension at most
seven. Hence $\dim C\le8$, with $D^{-1}\in C$ if equality holds.

The rank-one locus in $\mathbb P(C)$ is finite. Indeed for any
$A,B\in C D$ we have $\operatorname{tr}(AB)=\operatorname{tr}(A)
\operatorname{tr}(B)$. If $A=y x^\mathsf T D$ is a nonzero member of
trace zero, testing against the $P_i$ covers the labels by
$x^\mathsf T D y_i=0$ or $x_i^\mathsf T D y=0$, at most six labels.
So the projective locus misses a hyperplane and is finite.
For any fixed nonzero $y$, the $x$ with $yx^\mathsf T\in C$ span at
most a line, and similarly with the two factors reversed.

Any seven of the given rank-one matrices are independent. A sum of
$m\le7$ with nonzero coefficients has rank at least $2\min(m,4)-m>0$
by the product rank inequality. In fact **any nine or more span
dimension eight**. Otherwise choose nine spanning dimension seven.
A basis of relations on them has the form $(c_i),(c_i t_i)$ with
all $c_i\ne0$ and all $t_i$ distinct, since a relation with two
zeros is impossible. Here and below a generic vector avoids the
finitely many proper coordinate hyperplanes.

Use $U,V$ for the spaces of evaluations of linear forms at $x_i,y_i$
respectively. Then $U+tU$ is orthogonal to $V$ for the nondegenerate
pairing with weights $c_i$, so has dimension at most five, as does
$V+tV$. We use the following elementary fact. If $W$ is a space of
functions on distinct scalars $t_i$, of dimension $d$, containing no
coordinate vector and with full support, and $\dim(W+tW)\le d+1$,
then $W$ is a coordinatewise nonzero multiple of the polynomials
through degree $d-1$. Indeed the condition that $tw\in W$ on $W$
has codimension at most one. Requiring $t^j w\in W$ successively
costs at most one additional dimension at each step. Thus some
nonzero $w$ has $w,tw,\ldots,t^{d-1}w\in W$. These are independent,
since otherwise $w$ has fewer than $d$ support positions, and
interpolation on these gives a coordinate vector. They form a
basis, proving the fact.

Apply this to $U,V$ on the nine positions. Both are weighted cubic
evaluation spaces. The bilinear forms vanishing on the given pairs
therefore vanish along the entire parametrized curve of the two
cubics, by degree six interpolation. This contradicts finiteness.
In particular $\dim C=8$, and the product evaluation space $UV$,
of dimension eight, has no coordinate vector since deleting one
label still leaves at least nine.

## 2. At most eight labels on a twisted cubic

Put $h_x=\dim U^2$, $h_y=\dim V^2$ for the dimensions of the
spaces spanned by pointwise products. Each is at least seven
by the same product rank argument. We will need $h_x,h_y\ge8$.

We recall two elementary curve observations. Every quadric through
the ten points of either projection is irreducible by the
plane bound. Two independent such quadrics cut a complete
intersection of degree four. There must be a nonplanar irreducible
curve component: a line can contain only two labels, and any other
plane component at most three, so components of degree at most two
cover at most eight labels. The possibilities are an irreducible
quartic or a twisted cubic and a line. Indeed a nonplanar irreducible
curve in three-space has degree at least three, and in degree three
is the rational normal cubic. To see the latter, projection from a
smooth point on the curve induces a nondegenerate plane image with
degree times map degree at most two. This gives a birational map to
a conic. On the normalization the four sections of degree three
then give the full cubic series. An irreducible component of degree
four exhausts the complete intersection, which is reduced in this
case by generic multiplicity one and absence of embedded points.

Suppose $h_x=7$. A third independent quadric cannot contain ten
points on the irreducible quartic by Bézout, since its quadratic
ideal is the span of the defining two. In the other case at least
eight points are on the twisted cubic. All three quadrics contain
it, so every label lies on it: the three quadrics of the twisted
cubic cut it out, as seen from the two-by-two minors of the
two-by-three Hankel matrix. Thus it suffices to exclude any nine
labels on a twisted cubic on either side, a fact we will need again below. Restrict to nine
such labels. In a finite parameter chart rescale
the $x_i$ individually so $U=\langle1,t,t^2,t^3\rangle$. Individual
rescalings here concern only projective coordinates and preserve
the span and finiteness assertions of Section 1.

Starting at $V$, form the spaces $V+tV+\cdots+t^jV$ for $j=1,2,3$.
Their dimensions start at four and end at eight. The increments
are positive (a plateau gives an invariant subspace, which would
equal the whole nine-space by full support) and nonincreasing by
multiplication by $t$. They must be $2,1,1$. Moreover $W=V+tV$
contains no coordinate vector. Otherwise deleting that position
leaves eight labels with $\dim(V'+tV')=5$. The shift lemma of
Section 1 makes $V'$ a weighted cubic space, again producing
infinitely many rank-one points by degree six interpolation on
eight labels.

The same shift lemma now applies to $W$ of dimension six. After a
coordinate rescaling it is a polynomial evaluation space of degree
at most five. Since both $V$ and $tV$ lie in it, $V$ is represented
by polynomials of degree at most four. The bilinear forms vanishing
on the nine pairs vanish along a whole curve by degree seven
interpolation, again impossible. This proves both assertions.

## 3. Existence of a common projection

Let $\mathcal I$ be the eight-dimensional space of bilinear forms
vanishing on the pairs, equivalently annihilating $C$. Its common
zero set in $\mathbb P(X)\times\mathbb P(Y)$ is finite by Section 1.
For a full-support space $W$ of evaluation rank
$r$ one has $\dim(W V)\ge\min(10,r+3)$: select independent
evaluation columns of $W$ and at most three extra labels. Linear
forms on the $y_i$ can vanish on the extra labels without vanishing
at any selected one. Thus $WV$ separates the first $r$ on this
list. In the applications $W$ has full support, so on the remaining
labels the products span all functions as well, by independence of
the respective $y_i$.

Let $\mathcal S_x$ be the kernel of multiplication of $\mathcal I$
by linear forms on $X$, as a map from $X^*\otimes\mathcal I$ to
the forty-dimensional space of bidegree $(2,1)$. Then
$$
 \dim\mathcal S_x\ge32-(40-\dim U^2V)\ge\min(10,h_x+3)-8 .
$$
A member is a linear map $A:Y\to\bigwedge^2 X^*$ such that the
alternating form $A(y_i)$ kills $x_i$ at every label. Indeed the
cancellation of the two $X$ slots is skew symmetry, and the
contractions are in $\mathcal I$. Its Pfaffian is a quadric
vanishing at all $y_i$, as is the polarization for any two
members.

There is a nonzero $A\in\mathcal S_x$ with identically zero
Pfaffian. Suppose otherwise and choose two independent members.
On their pencil the Pfaffian is a map on the symmetric square of
a two-space to the at most two-dimensional space of quadrics
through the $y_i$. Its kernel contains no pure square. Any
nonzero kernel element thus factors as the product of two
independent vectors $A,B$ in this pencil. In particular
$A(y)\wedge B(y)=0$ identically, and their Pfaffians are
independent, since a relation between them would give a zero
Pfaffian for a nonzero combination of $A,B$ by taking square roots.

Each of $A$ and $B$ gives four independent bilinear contractions
in $\mathcal I$, since each is invertible at a general $y$.
If these eight span $\mathcal I$, take any projective $y$ on the
intersection of the two Pfaffian quadrics. The two alternating
forms have a common nonzero kernel vector $x$, since they are
decomposable with wedge zero, allowing either to be zero. Thus
$(x,y)$ lies in the finite section of Section 1. This is
impossible since that intersection contains a curve.

Otherwise $A(y)a=B(y)b$ identically for nonzero vectors $a,b$.
They are independent, since otherwise a member of the pencil
would have identically zero Pfaffian. Take $a=e_1,b=e_2$.
The $(1,2)$ entries of both matrices vanish. Write the bottom halves
of their first two columns as $(P,Q)$ and $(R,P)$ respectively.
The zero mixed Pfaffian says $\det(R,Q)=0$ identically. The two
components of $Q$ are independent linear forms, since otherwise
the nonzero Pfaffian of $A$, up to sign $\det(P,Q)$, would be
reducible. Hence $R$ is a constant multiple of $Q$, contradicting
independence of the two Pfaffians.

If a nonzero $A$ has Pfaffian identically zero, its values are
decomposable. Any linear space of decomposable two-forms is either
formed with a common factor or contained in the exterior square of
a fixed three-space. In fact their supporting two-planes intersect
pairwise. Given two different ones, a third outside their sum must
contain their common line and forces every plane inside the sum to
contain it too. The common-factor case is impossible: $A(y_i)$
would vanish whenever the common factor does not kill $x_i$, on at
least seven labels spanning $Y$. Any proper subspace of the exterior
square of a three-space has a common factor. Thus $A$ has rank
three. In suitable coordinates $x=(z,u)$ and $y=(w,v)$, with $z,w$
three-vectors, the form on $X$ is the determinant form
$(x,x')\mapsto\det(w,z,z')$. Hence
$$
 z_i\wedge w_i=0. \tag{1}
$$
This formulation includes both possible projection centers.

## 4. Normalizing the pairing

Write $L=D^{-1}$. The upper left three-by-three block of every
matrix in $C$ is symmetric by (1). In particular $L\in C$ has
symmetric upper block $R$ of rank at least two. For any skew
three-by-three matrix $J$ extended by zeros to a four-by-four
matrix, $LJ\in(CD)^\perp$ for the trace pairing, since
$\operatorname{tr}(LJ y_i x_i^\mathsf T D)=x_i^\mathsf T J y_i=0$.
The trace form on $CD$ has rank one. Both $CD$ and its orthogonal
complement have dimension eight and seven-dimensional radical
given by their intersection. On the skew subspace just described
the form restricts to
$$
 \operatorname{tr}(LJ LK)=\operatorname{tr}(R J R K).
$$
This form has rank $\binom{\operatorname{rank}R}{2}$ by diagonalizing
$R$ by congruence. Therefore $R$ has rank two.

Make the same change of the three upper coordinates in both
spaces, sending $R$ to $\operatorname{diag}(1,1,0)$. Under
$x'=S x$, $y'=T y$ the inverse pairing becomes $T L S^\mathsf T$.
Changing the last coordinates independently by scalings and
linear forms in the upper coordinates now puts $L$ in the form
$$
 L=D=
 \begin{pmatrix} I_2&0&0\\0&0&1\\0&1&0\end{pmatrix}.
$$
Indeed invertibility forces the 34 and 43 entries to be nonzero.
Normalize both to one, kill the 14, 24, 41, 42 entries by shifts
using the first two coordinates, then the 44 entry by a shift
using the third. For $z=(a,s)$, $w=(b,t)$ the pairing becomes
$$
 x^\mathsf T D y=a^\mathsf T b+s v+t u .
$$
For $J$ supported on the 13 or 23 pair the restriction above is
null. A null vector of a rank-one symmetric form lies in its
radical, so $LJ\in CD$. Thus $LJL\in C$, giving
$$
 E_{14}-E_{41},\ E_{24}-E_{42}\in C. \tag{2}
$$

Let $r$ be the dimension of the image of $C$ in its upper
three-by-three block and $K$ the kernel. For $M\in K$ put
$p=M_{34}$, $q=M_{43}$. A direct multiplication gives
$\operatorname{tr}(MD)=p+q$ and
$\operatorname{tr}((MD)^2)=p^2+q^2$. By Section 1 this forces
$pq=0$, so one of these two linear forms vanishes throughout $K$.

## 5. The case $r\le5$

Transposing the entire system if necessary, take $p=0$ on $K$.
Since $\dim K\ge3$, some nonzero $M\in K$ also has
$M_{14}=M_{24}=0$. Thus $M=y_* x_*^\mathsf T$ with $y_*=e_4$.
This extra rank-one point may already be a label. By Section 1 it
has nonzero trace after multiplication by $D$, so take
$x_*=(a_*,1,u_*)$. Testing the trace identity against the original
pairs shows that every $s_i$ is nonzero. Any label with $w_i=0$
coincides with this pair by uniqueness for a fixed factor.
There are therefore at least nine remaining labels, which we can
rescale projectively to
$$
 x_i=(a_i,1,u_i),\qquad y_i=(a_i,1,v_i).
$$
The diagonal pairings $d_i=x_i^\mathsf T D y_i$ remain nonzero.
Reciprocity with the extra point gives
$$
 u_i=u_*+a_*^\mathsf T a_i-a_i^\mathsf T a_i . \tag{3}
$$
In particular all $a_i$ on these remaining labels are distinct.

Put $b_i=a_i-a_*$ and $Q(b)=b^\mathsf T b$. The projective points
$(b_i,1)$ lie on a conic since $r\le5$, including the case when
one original label has zero upper block. This conic is irreducible
by the plane bound on the $x_i$ and unique by Bézout. Write its
affine equation as
$$
 b^\mathsf T T b+\ell(b)+c=0,\qquad T=T^\mathsf T\ne0 .
$$
The leading matrix has $\operatorname{tr}T=0$, since the equation
annihilates the upper block of $L\in C$, unchanged there by
translation of the affine chart.

For two remaining labels, (3) gives
$x_i^\mathsf T D y_j=d_j+b_i^\mathsf T(b_j-b_i)$. Put
$$
 A_i(b)=b^\mathsf T b_i-Q(b),\qquad
 B_i(b)=b^\mathsf T b_i-Q(b_i).
$$
The reciprocal product identity is now
$$
 A_i(b_j)d_j+B_i(b_j)(A_i(b_j)+d_i)=0 .
$$
Let $\sum_i\lambda_i=\sum_i\lambda_i b_i=0$. Summing with weights
$\lambda_i$ kills the term multiplying $d_j$. The remaining
polynomial in $b_j$ has degree at most two, since its cubic part
also vanishes. It must be a scalar multiple of the conic equation.
Comparing leading matrices gives
$$
 Z+\operatorname{tr}(Z) I_2\in kT,
 \qquad Z=\sum_i\lambda_i b_i b_i^\mathsf T . \tag{4}
$$
Here $k$ denotes the ground field. The possible $Z$ fill the
two-space $T^\perp$ in symmetric matrices for the trace pairing.
Indeed any annihilator gives a homogeneous quadratic in $b_i$
agreeing with an affine function there, hence a multiple of the
leading part of the unique conic. In characteristic three
$Z\mapsto Z+\operatorname{tr}(Z) I_2$ has one-dimensional kernel
$k I_2$. Its image on $T^\perp$ is nonzero and contained in
$T^\perp$ since $\operatorname{tr} T=0$. By (4) this implies
$\operatorname{tr}(T^2)=0$, so the nonzero traceless $T$ has
rank one.

Write $T=hh^\mathsf T$. Then $h^\mathsf T h=0$ and the conic has
a point at infinity $(h,0)$. In the original $a$ coordinates
its homogeneous parametrization by the conic, from (3), is
$$
 (a,s)\longmapsto
 (a s,s^2,u_*s^2+a_*^\mathsf T a\,s-a^\mathsf T a).
$$
These are quartic sections on the normalization $\mathbb P^1$
and all vanish at $(h,0)$. Removing that common factor leaves
four sections of degree three. They are independent since the
remaining $x_i$ span four dimensions. Thus the image is a twisted
cubic containing at least nine labels, contradicting Section 2.

## 6. The case $r=6$

Here $K$ is exactly the two-space in (2), and contains no nonzero
rank-one matrix. Thus $z_i,w_i$ are nonzero and can be rescaled to
$z_i=w_i=(a_i,s_i)$. For any $M\in C$ the vector
$(M_{j4}+M_{4j})_{1\le j\le3}$ and the scalar $M_{34}$ depend
linearly on the upper block by (2). Consequently there is a triple
of homogeneous quadratics $B$ and a homogeneous quadratic $P$ with
$$
 B(z_i)=(u_i+v_i) z_i,\qquad P(z_i)=s_i u_i .
$$
Evaluating the linear functional for $B_3$ on $L$ shows that the
quadratic part $B_3(a,0)$ has leading matrix of trace $2$, in
particular it is not zero. All projected points with $s_i\ne0$
are distinct, since setting $s_i=1$ determines $u_i$ from $P$.
At most three labels have $s_i=0$, and no projected point occurs
three times since the corresponding $x_i$ would be collinear.
Thus there are at least nine distinct projective points $z_i$,
at most three on a line.

The vector of cubics $F(z)=z\times B(z)$ vanishes at all those
points. It is not identically zero, as otherwise $B(z)=\ell(z)z$
for a linear form, contrary to $B_3(a,0)\ne0$. Its entries have a
nonconstant common factor. In fact if they did not, two general
linear combinations would be coprime. Their complete intersection
would consist of exactly nine reduced points by Bézout. Hence all
three cubics would lie in the two-dimensional span of those
combinations by the ideal of a reduced complete intersection.
This forces a constant linear relation among the three entries.
Together with $z^\mathsf T F=0$, such a relation forces $F$ to
be a quadratic times $z\times b$ for some constant $b\ne0$.
Indeed a vector satisfying both relations is rationally
proportional to $z\times b$, whose entries are coprime. This
contradicts the assumed absence of a common factor.

The greatest common divisor cannot have degree one, since a line
accounts for at most three points and the residual quadratics
without common factor for at most four. Degree three would give
a nonzero constant vector orthogonal to the variable $z$, which
is impossible. Thus $F=g(z)Az$ for a quadratic $g$ and a nonzero
skew matrix $A$, using $z^\mathsf T F=0$. Consequently
$$
 B(z)=\ell(z) z+g(z)b
$$
for a constant nonzero vector $b$. We have $b_3\ne0$ by the
nonvanishing of $B_3(a,0)$. Every point off $g=0$ therefore
projects to $b$, so at most one label lies off that conic.
At least one must lie off it because $r=6$. But evaluation of $g$
is in the product space $UV$ (use the same upper coordinates
on the two sides), contradicting the absence of a coordinate
vector in Section 1. This finishes the proof.

## Scope

The argument uses no enumeration and only concerns simultaneous
linear general position. In particular it does not exclude rank
four for eight or nine distinct directions, or for sets whose
coplanar quadruples prevent a ten-point restriction as above.
