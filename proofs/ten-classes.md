# Excluding ten proportionality classes at rank five

Work over $k=\overline{\mathbf F}_3$. As in
[rank-five](rank-five.md), let
$G=(x_p y_j)$ be a rank-four matrix on sixteen labels with diagonal $1$
and opposite off-diagonal products $-1$. Write $\sigma=81$ and
$H_{pj}=G_{pj}^\sigma/G_{pj}=u_p v_j$ with $\operatorname{rank}H=5$.
Suppose $H$ has ten projective row classes. The same classes occur on the
column side by reciprocity. By three-row descent they consist of six doubled
classes $D$ and four singleton labels $F$. Put
$$
 Z=\langle x_p\otimes u_p\rangle,\qquad
 W=\langle y_p\otimes v_p\rangle .
$$

**Proposition.** If $\langle u_i:i\in D\rangle$ has dimension five, then
$\dim Z\ge13$. The transposed assertion holds for $v,W$.

The other doubled span need not have dimension five. Section 8 applies
this result on both sides to exclude ten classes. Together with the
[earlier exclusions](rank-five.md), this forces at least eleven classes.

## 1. Inputs and normalization

We use the following results for the full sixteen labels.

* By [incidence](incidence.md), triples
  of $x$ are independent, as are triples of $y$. Five labels span on at
  least one side and seven span on both. No nonzero quadratic form vanishes
  on fourteen labels on either side. Indeed the quadratic frame identity
  then expresses it as a linear combination of at most two squares, hence
  as a product of two linear forms. Their planes cover at most twelve
  labels. This also applies after Frobenius.
* By the [large rectangle theorem](large-rectangle.md),
  $H[C,J]$ cannot have rank one when $C\subseteq J$, $|C|\ge5$, $|J|\ge9$.
  Sizes here and below count individual labels.
* A reciprocal principal block with diagonal one cannot have rank two.
  At rank three, after collapsing proportional classes **within the block**,
  deleting one resulting class leaves a rank-one principal block by the
  [rank-three reduction](eight-or-nine.md#3-plane-sections).
  Restoring all copies of the surviving classes preserves that rank.
* On either side of $H$ no three doubled directions are collinear. No
  three of the six original pair lines $L_i=\langle x_p:p\in i\rangle$
  are concurrent, and likewise for $Y_i=\langle y_p:p\in i\rangle$.
  These are Sections 2 and 3 of
  [rank-five](rank-five.md), whose
  pertinent hypotheses still hold. More explicitly, on the twelve doubled
  labels either doubled span has dimension at least four. Otherwise the
  principal rank is one or three. At rank three the restriction on the
  side of dimension at most three is injective, so deletion loses only
  two labels, leaving ten of rank one. Both ranks thus contradict the
  rectangle theorem. For Section 2 the zero group of the three putatively
  collinear pairs contains six labels and has at most eight by the rectangle
  theorem, so the other group or groups together have at least eight.
  The two-group contradiction there needs only five in each group and
  seven in the larger. Section 3 uses the rank-four lower bound just
  checked, at least three paired classes, and the same rectangle theorem.
  These observations use the full matrix before any restriction.

Use diagonal similarity to make the two $H$ rows of each pair equal.
Then its two columns are equal too. A further scalar per class in the
row factors, with reciprocal column scaling, is allowed throughout.
All such changes lift to $G$ by taking 80th roots, preserving the
hypotheses and the relevant tensor dimensions.

## 2. A unique dependency

Suppose $\dim Z\le12$ and the doubled $u_i$ span five dimensions.
There is one relation up to scale among the six doubled directions.
Let $I$ be its support, $m=|I|$. Normalize so that $\sum_{i\in I}u_i=0$.
Here $4\le m\le6$ by the absence of collinear triples. The twelve doubled
tensors are independent. Indeed any relation gives
$\sum_{i\in D} z_i\otimes u_i=0$, $z_i\in L_i$, so $z_i=0$ off $I$
and all the $z_i$ on $I$ equal a common vector. Nonconcurrency forces
this vector to vanish and each pair is independent. Thus $\dim Z=12$.

For a singleton $s$, write $u_s=\sum c_{is}u_i$. Expressing
$x_s\otimes u_s$ by doubled tensors and using the same dependency gives
$c_{is}x_s\in L_i$ off $I$ and a vector $a_s$ such that
$$
          a_s+c_{is}x_s\in L_i\quad(i\in I).                     \tag{1}
$$
Off $I$ the coefficients vanish by triple independence. Also $a_s$ is
not proportional to $x_s$, for otherwise all coefficients on $I$ coincide
and $u_s=0$.

If $m=4$, the eight doubled labels on $I$ and four singletons have
$u$-span of dimension three. Their principal rank cannot be one.
At rank three the restriction is injective on their row span and the
classes stay distinct, so deletion leaves at least ten labels of rank
one. This is impossible.

## 3. Five active pairs

Suppose $m=5$. Omit the remaining doubled class $h$, leaving the fourteen
labels $S$ of the active pairs and the singletons. Write
$E=\langle u_i:i\in I\rangle$ of dimension four and $w_j=v_j|_E$ for
**all** sixteen labels. The row tensor rank on $S$ is ten by Section 2.
In the factorization of $G^{[\sigma]}[S,*]$ through the pairing between
$k^4\otimes E$ and its dual, the middle dimension is sixteen. Since
the product has rank four, Sylvester's inequality gives
$$
                 \dim\langle y_j\otimes w_j:j=1,\ldots,16\rangle
                    \le 16+4-10=10 .                            \tag{2}
$$

The rank of $H[S,S]$ is four. Indeed $H[S,*]$ has rank four, and
omitting the two identical columns of $h$ lowers rank by at most one.
If the rank were three, any one proportional class of $H[S,S]$ would
have size at most four, since five proportional rows on $S$ violate
the rectangle theorem. Deleting a class would leave at least ten labels
of rank one. Thus restriction to the columns of $S$ is injective on $E$.
All the projective row classes within $S$ are preserved, hence also the
column classes by reciprocity. In particular the $w_j$ on $S$ still have
nine distinct projective directions. Nor can $w_h=\lambda w_i$ for
$i\in S$. This would give $H_{jh}=\lambda H_{ji}$ for every $j\in S$,
in particular $H_{ih}=\lambda$. Then $H_{hi}=1/\lambda$, extending
the same proportionality to both omitted rows. The full classes of
$h,i$ would coincide.

The five active $w_i$ span four dimensions. Their dimension is the rank
of $H[I,I]$ since the active $u_i$ span $E$ (we use both labels per
class when counting). If it were at most three, rank one is forbidden on
ten labels, and at rank three the five column directions stay distinct
because evaluation on the active $u_i$ is injective on $E^*$. Deletion
of one class would leave a rank-one pairing of four active directions on
each side. The four surviving $u_i$ still span $E$ by the unique
dependency, contradicting distinctness of the remaining $w_i$.

Choose any four independent doubled $w_i$ as pivots. They contribute
eight tensor dimensions. If $w_j=\sum a_{ji} w_i$ is an omitted double,
its image modulo the pivot tensors is the image of
$$
       Y_j\longrightarrow\bigoplus_{i\ \mathrm{pivot}} k^4/Y_i,
         \qquad y\longmapsto(a_{ji} y\bmod Y_i)_i .
$$
This has rank two because at least two coefficients are nonzero and
no three pair lines concur. By (2) both omitted images are the same
two-space. Since all $Y_i$ are distinct, both supports are the same set
of $K$ pivots. The unused pivots are precisely those present in every
doubled basis, by basis exchange. The other $K+2$ doubles have any $K$
directions independent. In fact the argument works for every basis,
and a smaller dependency would allow an omitted direction to use fewer
than $K$ pivots by extending all but one member of a minimal dependency
to a basis. Each singleton tensor lies in the same quotient two-space.
Since $y_s$ belongs to no $Y_i$, its coefficients vanish on the unused
pivots as well.

For $K=2$ or $3$, at least $K+1$ of those $K+2$ doubles lie in $S$.
Together with the four singletons they give at least $2(K+1)+4$ labels
whose principal rank is at most $K$ by the restriction to $E$. For
$K=2$ this gives rank one on ten labels. For $K=3$ rank one is also
excluded, and rank three preserves the distinct column directions of
these classes since the $w$-span has dimension at most three. Deletion
then leaves at least ten labels of rank one. This excludes both cases.

For $K=4$ the six $Y_i$ are pairwise skew. If $Y_a,Y_b$ meet, choose
$a$ as a pivot, omitting $b$ and any third class $c$. The equality of
the two images projected to $k^4/Y_a$ forces $Y_c$ into the plane of
$Y_a,Y_b$. This would place all twelve labels in that plane. Therefore
the common two-space projects injectively onto each pivot quotient.
Every singleton has nonzero quotient image by triple independence,
so it uses all four pivot coefficients in every doubled basis.

Project the $w$-space modulo any two doubled directions. This kills at
least four tensor dimensions, leaving at most six in a space of dimension
eight. The other four doubled directions project to distinct projective
points, and no singleton projects to zero. Two independent vanishing
bilinear forms $A_0(y)t_0+A_1(y)t_1$ and $B_0(y)t_0+B_1(y)t_1$ now
give a quadric $A_0 B_1-A_1 B_0$ through the four surviving lines and
the singletons. It is nonzero. A zero determinant would force either
proportional forms or a common factor in $t$, by unique factorization.
Such a factor vanishes at most at one of the four doubled directions,
placing the other three pairs on the intersection of two distinct
planes, which is impossible. Three skew lines determine a unique
quadric up to scale. In coordinates where they are the two complementary
two-spaces and the graph of the identity, only a skew-symmetric two-by-two
cross block is possible. Keep any three lines and vary the fourth to get
one nonzero quadric through all sixteen labels, a contradiction.

## 4. Six active pairs and the four singletons

Suppose now $m=6$. By (1) each singleton determines a line
$\ell_s=\langle a_s,x_s\rangle$ meeting all six $L_i$. None equals an
$L_i$ by triple independence. Two different such lines cannot meet.
Their plane would contain two singleton labels and therefore at most
two complete $L_i$. Each $L_i$ outside the plane would have to pass
through the intersection of the two lines, impossible for three or more.

Three distinct lines among the $\ell_s$, being skew, would lie on a unique smooth
quadric as in Section 3. Every $L_i$ would then be contained in that
quadric since it meets them in three distinct points. This alone covers
twelve doubled labels and at least three singleton labels. Thus there
are exactly two distinct transversals $A,B$, with two singleton labels
on each by triple independence. Take the four singleton rows as a basis,
the first two $x_s=e_1,x_t=e_2$ on $A$ and the other two on $B$.
For every $i$ there are finite nonzero $q_i,r_i$ with
$$
     L_i=\langle e_1+q_i e_2,\ e_3+r_i e_4\rangle .             \tag{3}
$$
Neither intersection can be a singleton label, and no $q_i$ occurs more
than twice by nonconcurrency. In particular there are at least three
values. Only the first transversal will be needed in the remaining
argument.

## 5. A three-dimensional row space from the trace pairing

Let $T$ be the $k$-linear extension of the assignment $P_p=y_p x_p\mapsto P_p^\sigma$. The
$P_p$ are a basis and $T$ is an isometry for the trace pairing because
their Gram matrix $-I-J$ is fixed. For $p,p'$ in the same doubled class,
$$
                     T(y_p x_{p'})=y_p^\sigma x_{p'}^\sigma .
$$
Indeed the pairing against $P_j$ is $G_{p'j}G_{jp}$, fixed by Frobenius
since $H_{p'j}H_{jp}=1$. Pairing the claimed identity against every
$P_j^\sigma$ therefore verifies it.

Write $e_1+q_i e_2=\sum_{p\in i} d_{ip} x_p$ and define
$b_i=\sum_{p\in i} d_{ip} x_p^\sigma$, using the **same** coefficients.
For every label $j$,
$$
         b_i y_j^\sigma= H_{ij}(e_1 y_j+q_i e_2 y_j).           \tag{4}
$$
Write $U_i=Y_i^\sigma$. The tensors $U_i\otimes b_i$ and the two
dyads $P_s^\sigma,P_t^\sigma$ lie in a space of dimension at most eight:
all their preimages under $T$ belong to $k^4\otimes A$. In particular
$$
  \dim\sum_i U_i\otimes b_i\le8,\qquad
  \dim\langle b_i:i\in D\rangle\le3 .                            \tag{5}
$$
For the second assertion, four independent rows would already contribute
eight tensor dimensions. Projecting another $U_j\otimes b_j$ onto any
nonzero coefficient of $b_j$ in this basis would force $U_j$ equal to
a pivot line. All $b_i$ are nonzero by pair independence.

Let $\mathcal B\subset k^6$ be the column space of the matrix with
rows $b_i$. Call a doubled class $j$ full if $Y_j\to k^2$ given by
$y\mapsto(e_1 y,e_2 y)$ has rank two. At least two classes are full.
To see this, put $R=[y_s,y_t]$. For any nonfull class $j$, the map
$x\mapsto xR$ on $L_j$ also has rank one by reciprocating the four
nonzero off-diagonal entries and transposing. For $x=x_A+x_B$ in the
direct sum $A\oplus B$, consider
$$
                   Q(x)=\det\binom{x_A R}{x_B R}.
$$
This quadric contains $A,B$ and the whole of every nonfull $L_j$
by (3). It is nonzero because the map on $A$ has invertible two-label
principal matrix, whereas the map on $B$ is nonzero. Five nonfull pairs
would cover fourteen labels, proving the assertion.

Take two full classes $j,k$ and let $f=(H_{ij})_{i\in D}$,
$g=(H_{ik})_{i\in D}$. They are independent since the doubled $u_i$
span the entire five-space and the two $v$ directions are distinct.
Equation (4), applied to both partners of each class, gives
$$
 f,\ qf,\ g,\ qg\in\mathcal B,\qquad \sum_i f_i=\sum_i g_i=0.   \tag{6}
$$
Products with $q$ are componentwise. The sums use the normalized
dependency of Section 2.

## 6. The exceptional two indices

By (5) and (6) there are affine polynomials $P,R_1$ of degree at most
one, not both zero, for which
$$
                 P(q_i)f_i+R_1(q_i)g_i=0\qquad(i\in D).
$$
Neither polynomial can be zero since all entries are nonzero and there
are at least three values. Suppose first they are proportional. A
nonzero vector $d=f-\gamma g$ is then supported on the indices of
one $q$ value. By (6) it must have exactly two nonzero entries, at
indices $a,b$. The other four indices have at least two distinct values
of $q$. Thus $\mathcal B$ has basis $f,qf,d$, and in coordinates
on their span the $b_i$ are $(f_i,q_i f_i,d_i)$. The four regular rows
lie in a two-dimensional vector space, and the two exceptional rows
project nontrivially modulo that space. The exceptional tensors contribute
at least $\dim(U_a+U_b)\ge3$ in the quotient.

The four regular tensors of pairs contribute at least six dimensions
before taking that quotient. If the four values fall into two pairs,
each direction contributes at least three. With multiplicities $2,1,1$
take the repeated direction and a single direction as pivots. These
contribute at least five, and the other single projects nontrivially on
the second axis with a different $U_i$, adding at least one. With four
distinct values choose two skew $U_i$ as pivots. Such a pair exists,
since four pairwise meeting lines without three concurrent would be
coplanar, contrary to the eight labels. A third pair adds two dimensions
because its two pivot coefficients are nonzero and the two pivot lines
are skew. This proves the claimed lower bound, contradicting (5).

## 7. The conic case

If $P,R_1$ are independent, there are nonzero weights $\lambda_i$
with $(f_i,g_i)=\lambda_i(R_1(q_i),-P(q_i))$. Thus (6) spans precisely
the weighted evaluations of quadratics, which have dimension three.
After basis change and individual rescaling we may therefore write
$$
                          b_i=(1,q_i,q_i^2)
$$
in their three-space. Any three different directions are independent.

First the six $q_i$ must be distinct.

* Three values of multiplicity two contribute at least nine dimensions.
* With multiplicities $2,2,1,1$, take the two repeated directions and
  one single as pivots. They contribute at least eight, and the other
  single has nonzero coefficient at the first single, with a different
  $U_i$, adding at least one.
* With multiplicities $2,1,1,1,1$, take three single directions as
  pivots. Their contribution is six. The repeated direction has all
  three coefficients nonzero, so the map from the sum of its two
  $U_i$ to the quotient by the pivot tensors is injective. Its kernel
  would lie on all three pivot lines. It contributes at least three.

All three alternatives contradict (5). Now for any three pivot pairs,
every other pair has a two-dimensional quotient image by nonconcurrency
and its three nonzero coefficients. Hence equality holds in (5) for
the tensor dimension and all quotient images coincide. The lines
$U_i$ are pairwise skew. Indeed if $U_a,U_b$ meet, choose $a$ as a
pivot omitting $b$ and any third class $c$. Projecting to $k^4/U_a$
places every such $U_c$ in the plane of $U_a,U_b$, a contradiction.

Choose coordinates making three lines the two complementary two-spaces
and the graph of the identity, in that order. Normalize their conic
parameters to $0,\infty,1$ by a projective change of parameter. This
acts linearly on quadratic monomials in two homogeneous coordinates,
so the tensor relations are preserved. Write $b_\infty=(0,0,1)$.
Each further $U_j$ is the graph of a map $A_j:k^2\to k^2$ with finite
parameter $q_j\ne0,1$ in the new coordinates. The expansion
$$
           b(q)=(1-q)b(0)+(q^2-q)b_\infty+q b(1)
$$
gives its quotient image, in the three pivot quotients, as
$$
 \{((1-q_j)A_j e,\ (q_j^2-q_j)e,\ q_j(A_j-I)e):e\in k^2\}.
$$
The second coordinate parametrizes this space bijectively. Equality
of the images forces $-A_j/q_j$ and $(A_j-I)/(q_j-1)$ each to be
constant across the remaining classes. Comparing two distinct parameters
gives $A_j=q_j I$.

Consequently the six tensor spaces lie in the following eight-dimensional
space of matrices with two blocks of two rows, in the chosen three-space
of row factors:
$$
        \left\{\begin{pmatrix}
              z_0& z_1& z_2\\
              z_1& z_2& z_3
             \end{pmatrix}:z_i\in k^2\right\}.
$$
They span it, since their span has dimension eight. The earlier bound
including $P_s^\sigma,P_t^\sigma$ puts those two dyads in this very
space as well. If a nonzero dyad $(e,h)^{\mathsf T}\otimes(a,b,c)$
lies here, the equations $a h=b e$ and $b h=c e$ force $e,h$ to be
linearly dependent. Indeed independence would force $a=b=c=0$.
This gives the nonzero quadric $\det[e,h]=0$ on all twelve doubled
column labels after Frobenius and on $y_s^\sigma,y_t^\sigma$. Fourteen
labels are impossible by Section 1. This proves the proposition.

## 8. Consequence for ten classes

**Corollary.** A rank-five $H$ cannot have exactly ten classes.

We record the four-dimensional consequence of the pivot argument in
Section 3. Suppose the six doubled $u_i$ have span $E$ of dimension
four. Their doubled tensor span $Z_D$ has dimension at least ten, by
taking four pivot pairs and one omitted pair, using nonconcurrency.
If $\dim Z_D=10$, it is impossible to have two singleton tensors
$x_s\otimes u_s$ in $Z_D$. Indeed their directions would necessarily
lie in $E$. Use the four-pivot argument of Section 3 on these six
doubles and the two singletons, with $u,x$ in place of $w,y$.
The directions here are already distinct in the original full
factorization. Again $K+2$ noncompulsory doubles and both singletons
lie in a $K$-space. This time **all** the $K+2$ doubles are available
for the principal rank bound, since the four-space $E$ is a subspace
of the full row factor space. They and the two singletons give
$2(K+2)+2$ labels. At $K=2$ this gives ten labels of rank one. At
$K=3$ rank three would preserve the row directions and deletion leaves
at least ten of rank one. At $K=4$ the same skew-line and quadric
argument covers twelve doubled labels and the two singleton labels.
Each case is impossible. The transposed statement holds as well.

Suppose $\dim Z\le11$. By the proposition, the doubled span has
dimension four. At least one singleton direction lies outside $E$,
since the full rank is five. Two such singletons give two independent
tensors modulo $k^4\otimes E$, by pair independence of $x$ and nonzero
projection of the directions. Hence exactly one lies outside, the
dimension of $Z_D$ is ten, and all three remaining singleton tensors
lie in $Z_D$. Indeed the entire one-dimensional quotient $Z/Z_D$
maps injectively under projection modulo $E$. This contradicts the
preceding paragraph. Thus $\dim Z\ge12$, and also $\dim W\ge12$.
The rank-four product through dimension twenty gives
$\dim Z+\dim W\le24$, so both dimensions equal twelve, and both
doubled spans have dimension four by the proposition.

Each side has exactly one singleton direction outside its doubled
span. If two or more lay outside on the row side, three would already
give three independent tensors modulo $E$ by triple independence.
With exactly two, $\dim Z_D=10$ and $Z/Z_D$ maps injectively modulo
$E$; both remaining singleton tensors would lie in $Z_D$, again
impossible. The argument on the column side is identical. This step
does not assert that every internal singleton tensor lies in $Z_D$
when just one singleton direction lies outside.

Let $S_0$ consist of all labels simultaneously in the doubled spans
on both sides. All twelve doubled labels belong to $S_0$, together
with at least two singletons. The row and column directions indexed
by $S_0$ span their respective four-spaces. Their pairing has rank
at least $4+4-5=3$. At rank three, each proportional class within the
principal block $H[S_0,S_0]$ has at most four labels by the rectangle
theorem. The rank-three reduction leaves at least ten labels of rank
one, impossible. Thus the pairing has rank four.

The restricted product $G^{[\sigma]}[S_0,S_0]$ now factors through
a **nondegenerate** sixteen-dimensional tensor pairing. Both restricted
tensor ranks are unchanged when computed in these smaller ambient
spaces. Sylvester's inequality gives
$$
     \dim Z_{S_0}+\dim W_{S_0}\le 16+4=20 .
$$
Each term is at least ten by the doubled pairs, hence both equal ten.
In particular $Z_{S_0}=Z_D$ contains two singleton tensors, the final
contradiction.

Together with the earlier rank-five exclusion of eight and nine classes,
this raises the necessary class count to eleven. The argument here leaves
eleven or more classes at rank five and the higher-rank cases open.
