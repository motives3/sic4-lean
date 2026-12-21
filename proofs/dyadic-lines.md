# Incidence bounds for a proposed dyadic lift

Use the notation and hypotheses of [Rank and repeated points](dyadic-pivots.md). We work on the reduction $G_{ij}=f_i x_j$. A point means a distinct projective column, equivalently a distinct projective row or a distinct dyad $P_i=x_i f_i$. A label counts one occurrence. All ranks are over the residue field.

**Proposition.** No projective line contains four distinct points on either side. Every five distinct points span the four-space on each side.

We use two observations from the [moment identities](dyadic-pivots.md#moment-identities-on-reduction).

* If the dyad spans on several groups of labels form a direct sum, the number of labels in each group is divisible by four. Indeed the indicator of each group is an evaluation of a linear functional, obtained by using trace on that group and zero elsewhere. Its sum and its second elementary symmetric function vanish.
* On such a group of length $n$ and dyad rank $s$ we have $n\ge2s$. The space of evaluations supported on that group has dimension $s$ and is orthogonal to itself by the tensor identity.

We will also use the [rank-three description](dyadic-pivots.md#the-two-parts-in-rank-three) on principal subsets. For diagonal one and reciprocal off-diagonal entries in characteristic two, the rank is one or at least three. In rank three, after a unit gauge there is a nonempty class of identical rows and columns, all of whose entries are one. On its complement the entries have the form $z_i/z_j$. This description was derived using only the reduced rank.

## Contacts on a line

Suppose four or more distinct projective columns lie on a line. Mark one of them so its row and column are all ones. Choose coordinates with that point $e_0$, its row $e_0^*$ and the other points on the line of the form $e_0+t e_1$. All columns have first coordinate one and all rows have first entry one. Let $c_j=f_j e_1$. By reciprocity the row at $t$ takes the value

$$
f(t)x_j=(1+c_jt)^{-1}.
$$

On the line all $c$'s vanish. Indeed the principal submatrix has rank at most two and hence one, and has been marked there. Thus $f(t)e_1=0$. The functions on the right evaluated on the line have matrix rank $\min(m,r)$, where $m$ is the number of distinct points on the line and $r$ the number of distinct $c_j$. For any square submatrix on distinct parameters, a linear relation multiplied by the common denominator gives a polynomial of degree less than the size of the submatrix. It must vanish, and the coefficients vanish by partial fractions. This argument includes the constant function for $c=0$.

Since all rows on the line kill $e_1$, $r\le3$. Since all rows together span, $r\ge2$.

### Three values

The common kernel of the rows on the line is exactly $k e_1$. Two columns with equal $c$ therefore differ by a multiple $h e_1$. For a nonzero common value $c$, the two opposite entries are both $1+ch$, whose square can equal one only when $h=0$. The zero class consists of the line itself. The other classes each have just one distinct point, say $b$ and $d$. The column images modulo $k e_1$ of the three classes are independent by the same Cauchy matrix. Thus each class indicator is a linear evaluation on columns, hence also on dyads since $P_j e_0=x_j$. Both $b$ and $d$ have multiplicity four by the indicator test and the copy bound.

The triangle value on $bd$ through the line point $t$ is

$$
G_{bd}\frac{1+c_d t}{1+c_b t}.
$$

These values are distinct. Discard the at most one value equal to one. Any two remaining points, together with $b,d$, form an invertible principal quartet. Indeed all four triangle values differ from one, the other two by $c_b,c_d\ne0$, so the [quartet determinant](dyadic-pivots.md) is nonzero. The repeated-point test forces any two of at least three distinct values to be reciprocal, a contradiction.

### Two values

Rescale $e_1$ so the nonzero value is one. Let $A$ be the zero class and $B$ the other class. The line rows span a plane. Take $e_3$ to complete $e_1$ to a basis of their common kernel, and $e_2=x_b-e_0$ for one $b\in B$. Every column and row now have the forms

$$
 x_j=(1,s_j,c_j,y_j)^{\mathsf T},\qquad f_j=(1,c_j,p_j,z_j).
$$

For $i\in A$ we have $y_i z_i=0$. If some $y_i\ne0$, reciprocity with $i$ forces every $z_j=0$ on $A$. Otherwise all $y_i=0$ on $A$. In either case $G[A,A]=J$. The line itself has at least four distinct columns, and its rows span a plane. After transposing if necessary we can arrange that all columns in $A$ lie on a line. In the transposed case, the rows on the original line give at least four distinct collinear columns, with the same partition: for a nonzero original parameter $t$, the original row $f(t)$ takes values $1$ on $A$ and $(1+t)^{-1}$ on $B$. We can therefore choose the displayed coordinates anew.

We now have $G_{ij}=\lambda_i$ for $i\in A,j\in B$, with $\lambda_i=(1+s_i)^{-1}$ different for distinct points of $A$. The reverse entries are $\lambda_i^{-1}$. On $B$ we have $p_i=s_i+y_i z_i$. If two $y$'s agree, reciprocity gives $(1+s_i+s_j)^2=1$ and the columns coincide. If two $z$'s agree, the dual argument gives equal rows. Thus for different points in $B$,

$$
G_{ij}+G_{ji}=(y_i+y_j)(z_i+z_j)\ne0.
$$

In particular their entry differs from one. Any two distinct points from each of $A,B$ give an invertible quartet, since the four triangle products all differ from one. There are at least two distinct points in $B$ since together the columns span dimension four.

## The last partition

The columns in $B$ span at most three dimensions. If its principal block has rank three, the rows and columns there both span dimension three. The rank-three description partitions $B$ into one point $b$ and a set $D$ with a principal block of rank one. Indeed the class with identical restricted columns is a single point since the restricted evaluation is injective on the column span of $B$. The same holds on the row side. The set $D$ has at least two distinct points and its columns and rows each span exactly two dimensions: appending the contacts with $b$ to a rank-one block gives at most two.

The dyad spans of $A,D,\{b\}$ are independent. The first two column spans are complementary by the quartet test. The dyad of $b$ is outside their dyad sum: apply a functional killing the columns of $A$ and nonzero on $x_b$. It would express $f_b$ in the row span on $D$, which has dimension two and cannot contain it. For the existence of this functional, the quartet test with $b$ and a member of $D$ suffices.

Any three distinct dyads are independent. In fact a linear relation with $h$ nonzero coefficients forces the corresponding column and row ranks to sum to at most $h$ by the rank inequality for a matrix product. Both ranks are at least two on two or more distinct points. Hence $A$ has at least eight labels by the two moment tests. If $D$ contains at least three distinct points, it too has at least eight. If there are two, their independent dyads can be separated individually, giving at least four copies of each. This leaves no room for $b$.

The block on $B$ must therefore have rank one. Its column and row spans have dimension two by the constant contacts with $A$ in the chosen gauge. The two column spans for $A,B$ are complementary, so the two dyad spans are independent. As before both groups must have at least eight labels, hence exactly eight each. If $B$ has only two distinct points, both occur four times. In a quartet with two distinct members of $A$, the two triangle values on the edge joining the points of $B$ coincide and differ from one. They cannot be reciprocal in characteristic two. Thus $B$ has at least three distinct points.

Make the block on $B$ all ones by diagonal similarity. Both rectangles remain rank one. The two factors of the forward rectangle have at least three distinct values each, since identical values would give identical columns or rows. This contradicts the [two-block lemma](dyadic-blocks.md). The proof for four collinear rows follows by transposition.

## Spanning by five points

Suppose five different columns span at most three dimensions. If their principal block has rank one, the sum of column and row ranks is at most five by the product rank inequality in dimension four. Both ranks are at least three by the line bound. Otherwise the principal rank is three, so the columns on these five labels are identified faithfully by the restricted rows. The rank-three description gives a singleton and four remaining columns with restricted rank at most two after appending the singleton row. This again contradicts the line bound. Transposition proves the other assertion.
