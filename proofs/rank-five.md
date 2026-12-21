# At least ten proportionality classes at rank five

Let $G_{ij}=x_i y_j$ have rank four, sixteen labels, diagonal one
and opposite products $-1$ over the algebraic closure of $\mathbb F_3$.
Write $\sigma=81$ for the entrywise Frobenius power and call its
fixed elements rational. Write
$$
 H_{ij}=G_{ij}^{80}=G_{ij}^\sigma/G_{ij}=u_i v_j.
$$
Assume $H$ has rank five, so $u_i,v_i$ have five coordinates. Its
proportional row and column classes agree by $H_{ij}=1/H_{ji}$.

**Theorem.** If $\operatorname{rank} H=5$, there are at least ten distinct proportionality classes. No five distinct classes are collinear on either side.

[Three-row descent](rational-rows.md) makes every class of size at most two, as otherwise $H$ has rank one. Suppose there are eight or nine classes. Let $D$ be the set of doubled classes. There are either eight doubled classes and no singletons, or seven doubled classes and two singletons. Write $L_i$ for the projective line spanned by the two original rows $x$ on a doubled class $i$. Use the analogous convention for the columns $y$. The [incidence bounds](incidence.md) refer to the original factors $x,y$. The corresponding $H$ points are the directions of the five-dimensional factors $u,v$.

## 1. Excluding a rational rectangle

The [rectangle theorem](large-rectangle.md) excludes a rank-one block $H_{C,J}$ whenever $C\subseteq J$ have at least five and nine individual labels, respectively. It also applies when the omitted labels are all singletons.

In particular no six doubled classes give a rank-one principal block. The seven or eight doubled directions on either side span at least four dimensions. Otherwise their principal block has rank one or three by reciprocity. At rank three restriction preserves distinctness on the three-space, and the [rank-three reduction](eight-or-nine.md#3-plane-sections) leaves at least six doubled classes with rank-one principal block.

## 2. Three doubled classes cannot be collinear

Suppose three doubled classes $C$ have collinear $u$ points. The
principal block there has rank one. After dephasing at one member
their full rows in $H$ have the form $1+c_i t_j$, where $c_i$
is constant within each class and distinct between the three.
The zero group $J_0$ includes $C$ and is a union of classes by
reciprocity. Its complement contains at least five labels by
Section 1. The principal six-label block in $G$ is rational.
At least one side spans four dimensions. If the columns span,
choose a basis of them to make the six rows rational. If the rows
span, choose coordinates making the six columns rational instead.

On the rational side, the three pair lines must be pairwise skew.
Indeed a common point of two of them would be rational. In the
row case, for its representative $a$ and each $j$ outside $J_0$,
we would have
$$
 a y_j^\sigma=(1+c_i t_j)a y_j=(1+c_k t_j)a y_j
$$
for distinct $c_i,c_k$. Thus all those columns lie in the plane
$a y_j=0$. Since $a$ is a combination with nonzero coefficients
of the two row factors in one of the classes, reciprocity places
the corresponding rows in a plane too. This contradicts the
five-label bound. The column case uses the reciprocal scalings
and gives the identical contradiction. Two skew lines already
span four dimensions, so now both sides span. Both can therefore
be made rational at once and the row lines are pairwise skew.

By rational changes of coordinates put the three row lines in the
form $a_i\otimes k^2$ for distinct rational projective points $a_i$
of a projective line, with $k$ the algebraic closure. Indeed take
the first two as complementary two-spaces and the third as the
graph of the identity. Reshape each column $y_j$ into a two-by-two
matrix $M_j$, pairing with those spaces by the rows $a_i M_j$.
For any $j$ outside $J_0$ we have
$$
 a_i M_j^\sigma=(1+c_i t_j)a_i M_j
$$
by rationality on the three lines. If $M_j$ were invertible,
$M_j^\sigma M_j^{-1}$ would have three different eigenvalues.
Thus $M_j=b_j w_j$ has rank one. All $a_i b_j$ are nonzero, and
$w_j^\sigma=\zeta_j w_j$ for some nonzero scalar. Consequently
$$
 d_j(a)=\zeta_j\frac{a b_j^\sigma}{a b_j}
$$
is a nonconstant fractional linear function taking the three
values $1+c_i t_j$ at $a_i$. For two exterior labels $j,h$,
the functions $d_h$ and $1+(t_h/t_j)(d_j-1)$ agree at three
points and hence coincide. Equality of their poles gives $b_h$
proportional to $b_j$, so $d_h$ and $d_j$ are also proportional.
One $c_i$ equals zero by dephasing, so they are equal.

There is thus only one nonzero parameter group. Both groups
have at least five labels and the larger spans both sides of $G$.
Applying [the diagonal projection argument](eight-or-nine.md#1-a-line-and-its-opposite-projection) to all six labels in $C$, on the side where the
smaller group spans, now gives rank at least $2+2+2=6$. Each of
the three eigenvalues accounts for two independent factors.
This proves the contradiction. The same proof applies to the
transpose, whose row quotients again admit dephasing.

In particular no six doubled directions of $H$ on either side span dimension at most three. A rank-three principal block as above would leave five doubled directions with rank-one principal block on deletion of one index. Deleting a single column lowers rank by at most one, so these five row directions lie on a line in the original three-space, contrary to this section.

## 3. No three concurrent original lines

Normalize the two $H$ rows of each doubled class to be equal, using diagonal
similarity. Suppose the $x$ lines on a set $C$ of three or more
doubled classes have a common point represented by $a$. For each such class
write
$$
 a=\sum_{p\in i} c_p x_p,\qquad
 b_i=\sum_{p\in i} c_p x_p^\sigma.
$$
Both coefficients are nonzero: otherwise one original point lies
on the line of another class. On multiplying by a column we obtain
$$
 b_i y_j^\sigma=H_{ij}(a y_j),                         \tag{1}
$$
where $H_{ij}$ uses either representative of the class $i$.

Suppose $a y_j=0$ somewhere. In each class $i\in C$, the quotient
$(x_p y_j)/(x_{p'} y_j)$ is rational since the two rows in $H$ agree.
Thus $c_p/c_{p'}$ is rational and every $b_i$ is proportional to
$a^\sigma$. On the classes $J$ having at least one label with
$a y_j\ne0$, (1) shows that the rectangle $H_{C,J}$ has rank one.
Here $C\subseteq J$ since the principal two-by-two blocks of $G$
are invertible. Every excluded label is outside $C$ and has
$a y_j=0$. On a fixed class $\{p,p'\}$ of $C$, the ratio above
is the same for every excluded label. Reciprocity then fixes
$(x_j y_{p'})/(x_j y_p)$ there as well. All excluded labels are
therefore coplanar on both original sides. There are at most four,
giving at least twelve labels on $J$, contrary to Section 1. This argument also holds
after transposition.

Hence $a y_j\ne0$ everywhere. Formula (1) immediately bounds the
rank of the $H$ rows on $C$ by four. If the rank of the $b_i$ is at least three, each doubled partner class maps to two nonzero proportional vectors under evaluation by the $b_i$ after Frobenius. The one-dimensional common kernel must therefore lie on every cubed partner line. In other words all original partner lines are concurrent. This is impossible by applying the same argument to that entire family. If the point kills a label we get the forbidden rectangle. Otherwise the quotient directions on the doubled classes span at least four dimensions, so the corresponding evaluation map now has zero kernel and cannot give proportional images of a doubled pair. Thus any three concurrent original lines would force three collinear doubled directions of $H$, contrary to Section 2.

## 4. Tensor ranks on the doubled classes

Let $Z,W$ be the spans of the tensors $x_p\otimes u_p$ and $y_p\otimes v_p$, respectively, with $Z_D,W_D$ their restrictions to the doubled classes. The [tensor product factorization](tensor-gap.md#two-tensor-ranks) now has middle dimension twenty, and still gives $G^{[81]}$ of rank four. Hence
$$
 \dim Z+\dim W\le24.
$$

Put $r=\dim\langle u_i:i\in D\rangle$, which is four or five. We show
$$
 r=5\Longrightarrow\dim Z\ge13,\qquad
 r=4\Longrightarrow\dim Z_D\ge11 .
$$
For the first implication suppose $\dim Z\le12$, and for the second suppose $\dim Z_D\le10$. Choose $r$ independent doubled classes as pivots. These already contribute $2r$ tensor dimensions. In the quotient by these tensors each additional doubled class $j$ contributes the image of
$$
 L_j\longrightarrow\bigoplus_{i\text{ pivot}} k^4/L_i,\qquad
 x\longmapsto(a_{ji}x\bmod L_i)_i,\qquad
 u_j=\sum_i a_{ji}u_i,
$$
where $k$ is the ground field and here $L_i$ denotes the two-dimensional vector space. A kernel vector would give three concurrent lines since $j$ uses at least two pivots. Thus the images have dimension two. The rank assumption forces all of them to coincide. Since the lines are distinct, the projections of this common image are nonzero exactly at the pivots used. These pivots are consequently the same for every additional doubled class.

Write $K$ for the size of this common support. The unused pivots are precisely those belonging to every basis of doubled directions. All other doubled directions lie in a $K$-space and any $K$ of them are independent. Indeed the common-support argument works for every basis. A minimal dependent set of at most $K$ among these directions would give an omitted element using fewer than $K$ pivots after extending all but one of its members to a basis. Section 2 excludes $K\le2$. At $K=3$ there are at least six doubled classes in a three-space unless $r=5$ with seven doubled classes. In this last case both singletons lie in the same three-space: each projected tensor must belong to the common image and a singleton row cannot lie on any doubled line by triple independence. Thus the five doubled classes with the two singletons have twelve labels. Their principal rank cannot be one by Section 1. At rank three the restriction is faithful and deletion of one class gives at least four collinear doubled directions, as in Section 2.

Let $K\ge4$. The original lines of the noncompulsory doubled classes are pairwise skew. If two meet, choose one as a pivot $a$, omit the other $b$, and omit also any third such class $c$. This is possible since at least two classes are outside a basis. The quotient images of $b,c$ projected to $k^4/L_a$ coincide. Thus $L_c$ lies in the plane of the two meeting lines. This cannot hold for all $c$ by the six-label plane bound. It follows also that projection of the common two-space to each noncompulsory pivot quotient is injective.

Project the $u$-space of dimension $r$ modulo $r-2$ doubled directions, including all compulsory ones. This kills $2(r-2)$ independent tensor dimensions, leaving rank at most six in $k^4\otimes k^2$. The remaining doubled classes have distinct nonzero projected directions. At $r=5$ any singleton projects nontrivially too: its tensor in the pivot quotient is nonzero by triple independence and belongs to the common two-space. Its components at all noncompulsory pivots are nonzero by injectivity, and the basis can be chosen to contain the directions being removed.

As in [the quadrics argument](tensor-gap.md#quadrics-from-pairs-of-classes), two independent bilinear equations therefore give a nonzero quadric in the original $x$ space. A common factor in the two projection coordinates could lose at most one surviving doubled class, so cannot give zero determinant. The quadric contains the complete lines of all surviving doubled classes, and also the two singleton points if $r=5$ and singletons exist.

Any three of the skew lines determine the quadric uniquely: take two as complementary two-spaces and the third as the graph of the identity. The remaining cross block of the quadratic form must be alternating. There are at least four surviving lines, which can be chosen arbitrarily among the noncompulsory classes. Keeping three fixed and varying the others gives a single quadric through all the noncompulsory original lines. When $r=4$ this covers seven lines. When $r=5$ it covers at least seven lines or six lines and the two singleton points. In every case at least fourteen original rows lie on a nonzero quadric. The frame identity expresses such a quadric as a sum of at most two squares of linear forms with scalar coefficients. It factors over the algebraic closure, but two planes cover at most twelve labels. This proves both asserted bounds.

If $r=4$ there is at least one singleton outside the doubled span, so $\dim Z\ge12$. Applying both implications on each side and using the sum bound gives $r=4$ on both sides, $\dim Z=\dim W=12$, and exactly seven doubled classes.

## 5. Restriction to the doubled labels

The doubled classes give a second, smaller rank bound. On this
restriction the $u$ directions span dimension four, and so do the
$v$ directions. Using bases of the two spans, write the restricted
quotient as $U_0 B V_0$ with $B$ a four-by-four matrix. In these
coordinates $Z_D$ and $W_D$ have dimensions at least eleven each.
The restricted entrywise product is
$$
 G_{D,D}^{[81]}=Z_0(I_4\otimes B)W_0^{\mathsf T}
$$
where $Z_0,W_0$ are the tensor factor matrices with one row per
individual label. The left side has rank four.

The principal quotient block $H_{D,D}$ has projectively distinct
rows on representatives. Otherwise two full quotient rows are
proportional away from the single column label outside the
doubled span of $v$. Indeed exactly one singleton is outside:
two such labels would add two independent tensors on projection
modulo the doubled span, forcing $\dim W\ge13$. The asserted
near-proportionality is impossible by $G^2=G$. With $h,k$ the
two labels and $s$ the exceptional column, dephase at $h$ so
that quotient entries along $k$ are one off $s$, using the
diagonal. Then the $(h,k)$ equation in $G^2=G$ makes
$G_{hs}G_{sk}$ rational too, hence $H_{sk}=1$. This contradicts
distinctness.

The principal rank is therefore four. Rank one violates Section 1,
rank two is impossible by reciprocity and rank three would leave
six classes with rank-one principal block by the rank-three
reduction, again impossible. Thus $B$ is invertible. Applying
the product rank inequality to the restricted factorization gives
$$
 4\ge\dim Z_D+\dim W_D-16\ge11+11-16=6,
$$
a contradiction. This proves the claimed exclusion.

## 6. A line bound at rank five

There is a further restriction on the remaining cases. At rank five no projective line on either side of $H$ contains five distinct classes. Here we no longer suppose there are seven or eight doubled classes.

Suppose the contrary, taking five row representatives $L$. As in [the line argument](eight-or-nine.md#1-a-line-and-its-opposite-projection), the principal block has rank one. After dephasing at one member, the rows on $L$ have the form $1+c_i t_j$ for distinct $c_i$, with $t_j=0$ on $L$. The column span of $v_L$ has dimension at most four, since the rank of the pairing with the two-space of $u_L$ is one. The rows restricted to $L$ have entries $1/(1+c_i t_j)$, so there are at most four values of $t$ by the same Cauchy argument. With at most three values, [the partial product argument](eight-or-nine.md#2-five-distinct-points-on-a-line-are-impossible) applies verbatim. It uses only these rows of $H$, the number of values, and the rank and incidence properties of $G$.

With four values, the column span of $v_L$ has dimension exactly four. Write $p$ for the row factor with $p v_j=t_j$, obtained by differencing two of the rows on $L$ and dividing by the difference of their parameters. Thus $p$ spans the annihilator of $v_L$. If $t_j=t_l=r\ne0$, their rows agree on $L$, so $u_j-u_l=\alpha p$. Testing on columns $j,l$ shows
$$
 H_{lj}=1-\alpha r,\qquad H_{jl}=1+\alpha r .
$$
Reciprocity forces $\alpha=0$. Thus each nonzero group contains at most one class, hence at most two labels. The zero group contains at least ten labels, including $L$. This gives a rank-one rectangle with five rows and at least ten columns, contrary to [the rectangle theorem](large-rectangle.md). Transposing gives the other side.
