# A triple in the pure quadrangle of slope three quarters

Assume the setup and conclusion of [the four-class calculation](dyadic-four.md), with $\rho=3/4$ and cyclic order $A,B,C,D$. Suppose $|A|=3$. The following conclusion is independent of the residue field size.

**Theorem.** Every label has a constant weight of contact with the three labels of $A$. In a unit gauge with internal residue $J$ on $A$, the sixteen column profiles on $A$, taken up to scale after extracting their common weight, consist of two points, each occurring eight times. The points can be written as $1=(1,1,1)^{\mathsf T}$ and $\chi=(1,\omega,\omega^2)^{\mathsf T}$ with $\omega$ a primitive cube root of unity.

## 1. Uniformity of the weights

The class of size three has weights $w_i=r_i v_i$ proportional to the three distinct cube roots, by the two divided moments on $W_0$. The two adjacent column profiles on $A$ are $r$ on $B$ and $1/v$ on $D$. One of these is constant after setting the internal residue to $J$. Their ratio is $w$. Thus the other profile is $\chi$ up to scaling and ordering. The two profiles give at least six copies of $1$ and at least three copies of $\chi$, including the three internal columns. For each fixed $c\in C$, the positive and negative contact groups in $A$ cannot have size one by Section 2 of the four-class calculation. Thus the contacts have constant weight for this $c$ as well.

Fix an exterior label $x$. Its weights $w_{xa_j}$ have the profile in the same Section 1. Their maximum and minimum are independent of the representatives. Indeed, take the four-cycle pivot $V$ and write
$$
 T_{xi}=T[x,V]\,T[V,V]^{-1}T[V,i].
$$
The vector multiplying $T[x,V]$ is integral and reduces to a nonzero multiple of the corresponding coordinate vector, since $\pi^3 T[V,V]$ is a unit pivot with monomial reduction. Thus the maximum over the chosen representatives is already the maximum over the whole core. Transposition gives the minimum. The classes attaining these extrema are fixed, since they are distinguished by fractional parts and these are unchanged within a class. In the shorter profile each fractional part gives just one value between the extrema. In the longer profile the two inner entries have offsets $1/2,3/4$ from the minimum and likewise have no alternatives in the range. This proves uniformity for every class.

## 2. The profile moments

Dephase at a member of $A$ over the original field. The contacts with $A$ then have weight zero and its internal entries still reduce to one. The column profiles change only by projective scalars, as explained in [the gauge argument](dyadic-slopes.md#exact-and-divided-moments). Thus the divisions below use the original unramified ring.

For each label $z$ let $p_z$ denote its reduced column profile on $A$, and put $Q_z=(p_z(i)/p_z(j))_{i,j\in A}$. This is precisely the reduction of $(T_{iz}T_{zj})_{i,j\in A}$, since $q$ reduces to one. The sixteen evaluations $(\ell(Q_z))_z$ of any linear functional satisfy
$$
 \sum_z\ell(Q_z)=0,\qquad e_2\bigl((\ell(Q_z))_z\bigr)=0,\qquad
 \sum_z\ell(Q_z)\ell'(Q_z)=0.                            \tag{1}
$$
In fact the exact moments of Section 2 in the four-class calculation have integral coefficients at scale one here, since every endpoint lies in $A$ and all the individual paths are units. The first and second sums before reduction have valuation at least two. This justifies division by two in the elementary sum.

Let $m_0\ge6$ and $m_1\ge3$ count the copies of the profiles $1,\chi$. Call all other labels exceptional, of total number $h\le7$. Write $d$ for the dimension of the span of the $Q_z$ modulo $\langle Q(1),Q(\chi)\rangle$. Linear forms vanishing on these two matrices give an evaluation code $U$ on the $h$ exceptional labels of dimension $d$. It is self-orthogonal, has zero sum and vanishing $e_2$ by (1).

We claim $d\le2$. Otherwise $d=3$ and $h=6$ or $7$. When $h=6$, self-duality puts the constant vector in $U$, contradicting $\binom62=1$ in the residue field. When $h=7$, $U^\perp$ consists of $U$ and the constant direction. Take a linear functional with values $1,0$ on $Q(1),Q(\chi)$. Its restriction to the exceptional labels belongs to $U^\perp$. Its sum is zero as $m_0=6$, so this restriction lies in $U$. Its $e_2$ is thus zero, contradicting (1) on the full list by the same binomial coefficient.

Consequently the profile matrices span dimension at most four.

## 3. Edge tests

We use [the two- and three-value tests](dyadic-edges.md). A pair with exactly two residues must split the labels into two sets of eight. For three distinct residues $1,\zeta,b$ with multiplicities $8,4,4$, the tests force $b=\zeta^{-1}$ and $\zeta+1/\zeta\ne1$. This excludes a primitive cube root $\zeta$.

## 4. Few profile directions

Any three distinct profile matrices are linearly independent. Indeed a dependence of $k$ distinct rank-one matrices with all coefficients nonzero forces the sum of their column and row ranks to be at most $k$, by the rank inequality applied to the product with the invertible diagonal of coefficients. Both ranks are at least two for two or more distinct profiles.

No four distinct profiles including $1,\chi$ can be dependent. Such a dependence would put their columns and reciprocal rows each on the respective lines spanned by $1,\chi$ and $1,\chi^{-1}$. These two requirements permit only the two given profiles. Indeed $(a+b t)(c+d/t)=1$ at the three distinct coordinates of $\chi$, so the quadratic obtained by clearing $t$ vanishes identically. Thus $bc=ad=0$ and $ac+bd=1$.

If the matrices of distinct profiles are independent, their indicators are evaluations, so all counts are multiples of four by (1). There can be at most three profiles since $m_0\ge6$. With three the counts must be $8,4,4$. A third profile differing from $\chi$ gives a pair on which its ratio differs from that of $\chi$. Ratio one there gives a forbidden $12+4$ split. Any other distinct ratio contradicts the three-value test. Hence only $1,\chi$ occur and by the two-value test they have multiplicity eight each.

## 5. More than four profiles

Suppose there are at least five distinct profiles. Choose any three exceptional directions. Together with the two original directions their matrices are dependent by Section 2.

First rule out a dependence on only four of these directions. The four must include exactly one original direction. Divide all profiles by that direction coordinatewise, which conjugates the matrices diagonally and preserves (1). The four columns lie on a line and so do their reciprocals by the rank inequality. On a line through $1$, write a second point as $u$. If its three coordinates are distinct, the same cleared quadratic argument as before permits at most two points. Thus some pair of coordinates agree throughout the line. The four column vectors span the two-space $U_0$ defined by that equality, as do their reciprocals. The remaining original profile $\chi$ or $\chi^{-1}$ and its reciprocal are both outside $U_0$.

The four matrices on this line span dimension three. Together with the remaining original matrix they exhaust the available dimension four. In bases extending $U_0$ by that remaining column and row, these spans lie in complementary diagonal blocks. A rank-one matrix in their sum is therefore in one block. The remaining original point is the only one outside the family with the repeated coordinate. The two-value test on the repeated pair forces this point and the family to have eight labels each.

There are at least three copies of the original direction in that family. On its eight labels write $t$ for the ratio of the third coordinate to the repeated one. The lists of $t$ and $1/t$ have vanishing sum and $e_2$, by (1) and the eight equal contributions removed. Their monic root polynomial thus has the form
$$
 X^8+aX^5+bX^4+cX^3+d.
$$
A nonzero triple root forces $c=0$ by the second Hasse derivative and then $a=0$ by the first. All multiplicities are multiples of four, contrary to at least four distinct directions in this family.

The chosen five matrices therefore have a dependence using all five. Their column and row ranks sum to at most five, so all five columns, or all five reciprocal rows, lie on a common line. In the former case the line is $\langle 1,\chi\rangle$, and in the latter the reciprocal line is $\langle 1,\chi^{-1}\rangle$. No exceptional profile can meet both conditions. Varying the chosen three exceptions thus gives the same choice for every exception. If necessary transpose $T$ and reverse the class order, replacing $\chi$ by its reciprocal, so all column profiles are on the direct line. This operation preserves the hypotheses and the sizes of the two known groups.

The resulting rank-one matrices form a rational normal cubic. Indeed write $p(t)=1+t\chi$ with $p(\infty)=\chi$. Their coordinates span the functions $1$ and the three functions $1/(1+t\chi_i)$, as follows by taking ratios of two distinct coordinates. Multiplying by the product of the three denominators gives all homogeneous cubics after homogenization, since the four functions are independent by their distinct simple poles. No allowed parameter is a pole. Thus the tensor squares of these matrices at any seven or fewer distinct parameters are independent, by degree-six interpolation including the point at infinity. Similarly any four or fewer distinct matrices themselves are independent.

By (1) the sum of the tensor squares vanishes. The number of distinct profiles with odd multiplicity is either zero or at least eight. If zero, the exceptional directions have at least six labels between them, whence $m_0=6$, $m_1=4$ and exactly three exceptions of multiplicity two. The $e_2$ test in (1) on even multiplicities makes the sum of the four matrices with multiplicity two modulo four zero, contradicting their independence. Thus at least eight profiles have odd multiplicity. There are at least six distinct exceptional profiles. If there are just six, $h$ cannot be seven, since five exceptional singles and one double leave too few odd profiles. Consequently all exceptions are singletons and $m_0+m_1\le10$.

## 6. The opposite contacts exclude the line

There is at most one extra occurrence of a known profile beyond the six or more required by $A$ and its constant neighbor, and the three or more required by its varying neighbor. In particular on $C$ all profiles are distinct, with at least two exceptional. Keep the notation $A,B,C,D$ after the possible reversal. With internal residue $J$ on $A$, the outgoing factor $r$ and the incoming factor $v$ on $A$ can be scaled to have either
$$
(r,v)=(\chi,1)\quad\text{or}\quad(r,v)=(1,\chi^{-1}).
$$

For an exceptional $c\in C$, write its profile as $p=1+t\chi$ with $t\ne0$. If $w_{ic}=-1/2$ throughout $A$, the restriction of $R_1$ to $A$ is proportional to $r_i/p_i$. Its dot product with $W_0$ would force
$$
 0=\sum_i \frac{r_i^2 v_i}{1+t\chi_i}
  =\sum_i \frac{\chi_i^2}{1+t\chi_i}
  =\frac{t}{1+t^3},
$$
where both choices for $r,v$ use $\chi_i^{-1}=\chi_i^2$. The denominator is nonzero and the last identity follows by summing the three geometric numerators. Thus all exceptional columns have weight $+1/2$ from $A$.

Make a gauge leaving $A$ fixed, with target offsets $-3/4$ on $B$, $3/4$ on $D$ and $-w_{ic}$ on each $c\in C$. This adds the target offset and subtracts the source offset from each weight. The contacts with $A$ are units. A positive column in $C$ now has weight one from $B$ and two to $D$, and a negative one has weight two from $B$ and one to $D$.

Suppose a negative column $c_*$ exists. Use $T_{bc_*}$ as a scalar pivot, for fixed $b\in B$, subtracting the interpolant
$$
 R=T-T[:,c_*]\,T_{bc_*}^{-1}T[b,:].
$$
The rank of $R$ is at most three. On rows $A,C$ and columns $A,C_+$, where $C_+$ contains all positive columns, the entries of $T$ and the correction are integral. Indeed the column at $c_*$ has pole weight at most one on these rows, and row $b$ has weight at most one on these columns. For the corner $C\times C_+$ this only yields weight at most zero for the correction, which still suffices for integrality. The blocks $A\times A,A\times C_+,C\times A$ are unchanged on reduction. The last of these has rank three: its rows are reciprocal profiles on the line, multiplied by nonzero scalars, and any three are independent by quadratic interpolation after clearing the three factors. The three columns at $A$ span the whole reduced matrix, yet restrict on $A$ to constants. This contradicts a nonconstant column in the unchanged $A\times C_+$ block.

All columns on $C$ are therefore positive. Normalize the internal $C$ residue to $J$. In the rectangle on $A,C$, the $A\times C$ residue has rank two and the reciprocal $C\times A$ residue rank three. On $C$ one of the incoming and outgoing factors is constant by [the four-class calculation](dyadic-four.md).

* If the incoming factor is constant, pivot on $T_{bc_*}$ for any $b\in B,c_*\in C$. The pole has weight one and all entries of the pivot column on the rectangle are units. The correction leaves $C\times A$ unchanged, subtracts rank at most one from $A\times C$, and makes $C\times C$ zero on reduction, because $T_{bc}/T_{bc_*}$ reduces to one on $C$. Thus the two off-diagonal ranks are at least three and one.
* If the outgoing factor is constant, pivot on $T_{c_*d}$ for any $d\in D$. This time the weight is two and the pivot row is a unit row on the rectangle. The correction leaves $A\times C$ unchanged, subtracts rank at most one from $C\times A$ and again makes $C\times C$ zero on reduction. Both off-diagonal ranks are at least two.

The rank of a block matrix with one zero diagonal block is at least the sum of its two off-diagonal ranks. Either case contradicts the Schur rank bound three. This proves the theorem.
