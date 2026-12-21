# Large rank-one rectangles at rank five

Let $G_{ij}=x_i y_j$ have rank four and sixteen labels over the
algebraic closure of $\mathbb F_3$, diagonal one and off-diagonal
opposite products $-1$. Write $\sigma$ for entrywise 81st power,
call its fixed elements rational, and set $H_{ij}=G_{ij}^\sigma/G_{ij}$.
Then $H_{ij}H_{ji}=1$ including on the diagonal.

**Theorem.** Suppose $\operatorname{rank} H=5$. For arbitrary sets
of individual labels $C\subseteq J$, with $|C|\ge5$ and $|J|\ge9$,
the rectangle $H_{C,J}$ has rank at least two.

The stated sizes count individual labels, with no restriction on
how the omitted labels fall into proportionality classes.
We use the [frame and incidence identities](incidence.md) and
[three-row descent](rational-rows.md). In particular no row class
of $H$ has more than two members. Otherwise dephasing at one member
gives three equal rows of ones in $H$, so the three corresponding
rows of $G$ are rational. This forces the whole array to be rational,
contradicting rank five for $H$.

The [eight-label argument](eight-label-test.md#6-rectangles-without-an-entrywise-rank-assumption) strengthens the column threshold to eight and gives a conclusion without a prescribed rank of $H$.

## 1. The omitted labels

Suppose the rectangle has rank one. Enlarge $J$ maximally for the
given $C$. Dephase $G$ at a chosen $h\in C$ so that row $h$ is
identically one. This induces the same normalization on $H$, with
column $h$ also one by reciprocity. Hence $H_{C,J}$ and $H_{J,C}$
are identically one. The two rectangles of $G$ are rational.

At least one family of factors on $C$ spans by incidence. Transpose
and dephase again if necessary so that the columns span. Choose a
basis among them. This makes all $x_j$ on $J$ rational. The columns
$y_i$ on $C$ are rational as well, by testing on the spanning rows
$x_J$. For $j\in J$ outside the row span of $C$, the diagonal and evaluations on $C$ determine $y_j$ rationally, since $x_C$ has rank at least three. For every $j$ in that row span, the row $x_j$ is a rational linear combination of $x_C$, and consequently every $G_{jl}$ for $l\in J$ is rational. By reciprocity all entries $G_{lj}$ for $l\in J$ are then rational. The spanning rational rows $x_J$ determine $y_j$ as well.

This step only needs three independent rows and spanning columns on $C$, or the reverse. Thus the theorem also holds with four labels in $C$ if at least one of their original factor families spans.

Let $B$ be the complement of $J$. Every dyad $P_b=y_b x_b$ on $B$
must move under $\sigma$. A rational dyad would have rational factors
already, since $y_b=P_b y_h/G_{bh}$ and $x_b=x_h P_b/G_{hb}$, with
$G_{bh}=-1,\ G_{hb}=1$. This would extend the rectangle. The original and conjugate dyads now agree at nine or more positions, so by [nine-dyad reconstruction](nine-common.md) they agree as unordered sets. Thus $\sigma$ permutes the omitted dyads without fixed points. This permutation is even: the determinant of the ordered dyad basis has square $-1$ by the trace Gram and hence is fixed by $\sigma$.

If $B$ were empty, $H$ would have rank one. The possible cycle types of the permutation $\pi$ on $B$ are
$$
 (3),\quad (2,2),\quad (5),\quad (3,3),\quad (2,4),\quad (2,2,3),\quad (7).
$$
The normalization $x_h y_b=1$ gives $y_b^\sigma=y_{\pi(b)}$, whence
$$
 H_{ib}=\frac{x_i y_{\pi(b)}}{x_i y_b}
 \qquad(i\in J,\ b\in B).                                      \tag{1}
$$

## 2. Two affine dimension bounds

Write $p_i=(H_{ib})_{b\in B}$ for $i\in J$, and let $p_i^{-1}$
denote the entrywise reciprocal. Since $H_{J,J}=1$ entrywise, two
rows in $J$ with the same $p_i$ are equal. Hence at least
$\lceil |J|/2\rceil$ distinct points $p_i$ occur. Let $r,s$ be the
affine dimensions of the two respective lists $p_i,p_i^{-1}$.
Both contain the all-ones point at $h$.

Subtracting the all-ones matrix from $H$ gives rank four by the
pivot at $h$. Its principal $J$ block is zero, and its two cross
blocks have ranks $r,s$ by reciprocity. Consequently
$$
                         r+s\le4.                              \tag{2}
$$
Indeed the columns indexed by $J$ span an $s$-space supported on
$B$, while restriction of the full column space to $J$ has rank $r$.

Equation (1) gives $p_{ib}^\sigma=p_{i,\pi(b)}$, and the product of the coordinates around each cycle is one. When $|B|\ge5$, we may assume that the $y_b$ on $B$ span the four-space by incidence, transposing and dephasing again if necessary. This does not change the permutation type or rationality on $J$.

## 3. A three-cycle or two three-cycles

Take one of the three-cycles, say $(123)$. At each $i\in J$ put
$(X,Y,Z)=(x_i y_1,x_i y_2,x_i y_3)$, with all entries nonzero.
The two lists have entries
$$
 p_i|_{(123)}=(Y/X,Z/Y,X/Z),\qquad (p_i^{-1})|_{(123)}=(X/Y,Y/Z,Z/X).
$$
The displayed triples have product one. In the single-cycle case there are at least seven distinct points by Section 2. With two three-cycles there are at least five distinct triples on either cycle: any one projective list $[X:Y:Z]$ accounts for at most two rows by triple independence, since the three independent columns give a projection from a single center.
An affine line contains at most three such points, since the product
of its three linear coordinates cannot be identically one unless
all are constant. Thus (2) forces $r=s=2$. With two cycles each triple projection is therefore an affine isomorphism on the respective affine span. In the two-cycle case there are at least nine distinct full points $p_i$. Indeed an equal pair comes from two original rows spanning a line through the projection centers of both triples. Those centers are distinct since the six columns together span. Thus every such pair lies on the same line, which can contain at most two labels. This also gives at least nine distinct triples.

Two affine plane equations, after clearing denominators, give
$$
 A Y^2 Z+B_1 Z^2 X+C_1 X^2 Y+D XYZ=0,\qquad
 A' X^2 Z+B_1' Y^2 X+C_1' Z^2 Y+D' XYZ=0.                       \tag{3}
$$
All three coefficients $A,B_1,C_1$ are nonzero, and likewise on the reciprocal side. Indeed the three coordinates cycle under Frobenius. Their unique affine relation is taken to a multiple of itself by cubing iterated four times and cyclically shifting the coefficients. Thus a zero coefficient would force all three to vanish.

Each cubic in (3) is irreducible. On each coordinate line its only
zeros are the coordinate vertices. At every such vertex the cubic
is smooth with a coordinate line as tangent, because all three
coefficients of the nonsquarefree monomials are nonzero. Any line
component would meet a coordinate line at a vertex and would have
to equal the tangent there. No coordinate line divides the cubic.
This excludes every possible factorization of a cubic.

The cubics are not proportional and share the three coordinate vertices, so at most six distinct projective points $[X:Y:Z]$ can occur by Bézout. This excludes both cases.

## 4. A transposition together with a longer cycle

Suppose a transposition $(12)$ occurs and another cycle has length at least three. Write $t_i=p_{i1}$, so $p_{i2}=1/t_i$ and $t_i^\sigma=1/t_i$. Each value of $t_i$ occurs at most four times: the condition $(x_i y_2)/(x_i y_1)=t$ puts the row in a plane, and by reciprocity it puts its column in a plane too. Thus there are at least three values. Both affine dimensions in (2) are at least two by projection to the two coordinates $t,1/t$, and hence equal two.

Every coordinate and its reciprocal are consequently linear combinations of $1,t,1/t$ on the list. The parameter determines the entire tuple and has at least five values by Section 2. Thus the product of the two Laurent polynomials giving any coordinate and its reciprocal is identically one, by multiplying the difference by $t^2$ and using the degree bound four. Each coordinate is a monomial of exponent $-1,0$ or $1$, with coefficient one by the point $p_h$. Frobenius therefore takes every coordinate to its reciprocal. By (1) this would give $x_i y_b=x_i y_{\pi^2(b)}$ throughout $J$, contradicting spanning and pair independence on the longer cycle.

## 5. Two transpositions

Now $\pi=(12)(34)$. Put $z_b(x)=x y_b$ and write
$$
 t_i=z_2(x_i)/z_1(x_i),\qquad u_i=z_4(x_i)/z_3(x_i).
$$
Then $p_i=(t_i,1/t_i,u_i,1/u_i)$, and reciprocation merely permutes
coordinates. By (2) the affine dimension is at most two.

Each value of $t_i$ occurs on at most four labels of $J$. Indeed
$t_i=t$ imposes $x_i(y_2-t y_1)=0$, and reciprocity gives
$(x_1-t x_2)y_i=0$. These are genuine planes by pair independence,
so the five-label bound applies. The same holds for $u_i$.
In particular there are at least three distinct $t_i$. The points
$(t_i,1/t_i)$ span an affine plane by the quadratic root bound.
Thus projection to these first two coordinates is an affine
isomorphism on the affine span of the $p_i$. Each of $u_i,1/u_i$
is consequently a Laurent polynomial in $t_i$ with exponents in
$\{-1,0,1\}$. There are at least six distinct $t_i$ since the first
two coordinates now determine the whole point. The product of
the two Laurent polynomials equals one identically: multiplying
the difference by $t^2$ gives degree at most four. The units of
a Laurent polynomial ring are monomials, and $u_i$ is nonconstant.
Thus $u_i$ is a fixed nonzero multiple of either $t_i$ or $1/t_i$.

After interchanging labels $3,4$ if needed, the quadratic
$$
               z_1z_4-c z_2z_3,\qquad c\ne0,
$$
vanishes on all $x_i$ on $J$. By the quadratic frame identity it is a linear
combination of the four squares $z_b^2$. The four forms cannot be
independent. They have rank three, with a unique dependence up to
scale and no zero coefficients. Rescale them to $w_b$ with
$\sum_b w_b=0$. Up to scalar the quadratic becomes
$w_2w_3-c' w_1w_4$. Substituting for $w_4$ shows that its three
mixed coefficients in $w_1,w_2,w_3$ must be equal, since only
$w_4^2$ among the four squares has mixed terms. Hence $c'=1$, and
the quadratic factors as $(w_1+w_2)(w_1+w_3)$. The first plane
fixes $t_i$, so contains at most four labels of $J$, while the
second contains at most six by incidence. These cannot cover
twelve labels. This excludes the two transpositions.

## 6. A single cycle of length five or seven

Use cyclic order on these $m$ omitted labels. Now the $16-m$ tuples $p_i$ are distinct. Their entries recover the full list of evaluations $x_i y_b$ up to scale, hence the projective row $x_i$ since the omitted columns span. An affine line has at most $m$ points of coordinate product one. Therefore $r=s=2$.

Let $\ell_b$ be the coordinate functions on the affine plane spanned by the $p_i$. Every two of their linear parts are independent. Indeed the lists $(p_{ib}-1)_{i\in J}$ represent the linear parts based at the all-ones point. A zero or a proportional pair propagates by the Frobenius shift, forcing linear rank at most one since $m$ is prime. The reciprocal plane has the same property.

The $\ell_b$ span the full three-space of affine linear functions. Otherwise the tuples lie in a two-dimensional vector space and the coordinates there are pairwise nonproportional. Any four distinct projective directions of tuples would then give four independent reciprocal rows: clear the denominators of a relation among the four reciprocal binary linear forms on the dual space. Its numerator has degree at most three and at least $m$ distinct zeros. Evaluating at the root of each form after clearing denominators isolates that coefficient. This contradicts $s=2$, so at most three projective directions occur. For $m=7$ two proportional tuples have proportionality scalar fixed by $\sigma$ by the cyclic shift, and of seventh power one. The scalar is one, since $7$ is coprime to $80$. For $m=5$ there must be exactly three directions since each can account for at most five tuples. The reciprocal tuples then span dimension three by the same binary argument, so their affine plane misses zero and meets each vector line at most once. Both alternatives contradict the counts.

Use homogeneous plane coordinates $X,\ell_1,\ell_2$ with affine
chart $X=1$, and the same symbols for the homogenized forms.
For $3\le b\le m$ affine dimension two on the reciprocal side gives
$$
 1/\ell_b=\alpha_b+\beta_b/\ell_1+\gamma_b/\ell_2
$$
on the given points. Both $\beta_b$ and $\gamma_b$ are nonzero by
pairwise independence of the reciprocal linear parts. Thus
$$
 F_b=\ell_b(\alpha_b\ell_1\ell_2+
       \beta_b X\ell_2+\gamma_b X\ell_1)-X\ell_1\ell_2
$$
vanishes on the points. Each cubic is nonzero by restriction to
$\ell_1=0$. At least two of these cubics are independent. Otherwise
restricting $F_3,F_4$ to $\ell_1=0$ and to $\ell_2=0$ would put
$\ell_1,\ell_2$ in the span of $\ell_3,\ell_4$. The same argument
for $F_3,F_b$ with the other indices would then put all forms in that two-space,
contrary to the full span of the affine forms.

Two independent cubics from this list vanish on all affine tuples and at the two distinct points at infinity $X=\ell_1=0$ and $X=\ell_2=0$. Let $d\le2$ be the degree of their greatest common divisor.

**Five-cycle.** All thirteen points also lie on $D=\prod_b\ell_b-X^5=0$. No line divides $D$, by the product argument and nonzero linear parts. Nor can an irreducible conic divide $D$. On the parametrizing projective line of such a conic the five forms restrict to nonproportional binary quadratics. All their roots would have to belong to the at most two zeros of $X$ on this conic, allowing at most three projective classes of quadratics. Bézout now bounds the common zeros by $5d+(3-d)^2\le11$, a contradiction.

**Seven-cycle.** In this case each affine coordinate and each quotient of two coordinates separates the nine points. Equality of two values of a coordinate propagates by the cyclic shift. Equality for a quotient at two tuples makes their coordinatewise ratios invariant under a nonzero shift. The tuples would therefore be proportional, already excluded.

Any affine line dividing one of the cubics $F_b$ contains at most one of the nine points. Otherwise $\ell_1,\ell_2$ restrict to nonconstant, nonproportional affine polynomials there, by separation. The identity
$$
 1/\ell_b=\alpha_b+\beta_b/\ell_1+\gamma_b/\ell_2
$$
would have two distinct finite poles on the right and at most one on the left. Thus if the gcd consists only of lines, the two cubics share at most $d+(3-d)^2$ of the affine points. For $d=1,2$ this is less than nine, and for $d=0$ Bézout also counts the two points at infinity, giving the contradiction.

Finally suppose the common factor is an irreducible conic. At least eight of the nine affine tuples must lie on it. Repeating the reciprocal-plane identity with any three distinct coordinates, the corresponding cubic vanishes identically on this conic by Bézout. A finite zero of any one $\ell_b$ on the conic must therefore be a zero of at least one member of **every** pair of other coordinates, by clearing denominators. Thus at least six of the seven forms vanish there. They have only fourteen zeros in total counted with multiplicity on the parametrizing line, so there are at most two distinct finite zeros among all of them. At infinity at most two of the forms can vanish anywhere on the conic because their linear parts are pairwise independent. The remaining at least five restrict to binary quadratics with roots supported on at most two points, impossible as in the five-cycle case. This excludes the last cycle type.
