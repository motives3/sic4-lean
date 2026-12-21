# Two residue values on an integral dyadic edge

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$. Suppose $q^2=5$ and $T$ is a sixteen-label rank-at-most-four array over its fraction field, diagonal $q$, reciprocal off the diagonal. No integrality of $T$ as a whole is assumed. Fix distinct labels $i,c$ and write
$$
 y_x=q T_{ix}T_{xc}/T_{ic},\qquad y'_x=q T_{cx}T_{xi}/T_{ci}.
$$
These quantities are gauge invariant. Assume every $y_x$ is a unit. The normalized edge values have
$$
 y_i=y_c=y'_i=y'_c=5,\qquad y_x y'_x=5 \quad(x\ne i,c),
 \qquad \sum y_x=20,\quad\sum y_x^2=40
$$
with the same moments for the primed list. Indeed $T^2=4qT$ and $\sum_x T_{ix}^2T_{xc}^2=8T_{ic}^2$ by the trace basis identities over the fraction field.

**Lemma.** Suppose the edge values have just two distinct residues, $1$ on $Y$ and $\chi\ne1$ on $X$. Then $|X|=|Y|=8$. Pick any unit lift $u$ of $\chi$ and put
$$
 a_x=(y_x-1)/2\quad(x\in Y),\qquad b_x=(y_x-u)/2\quad(x\in X).
$$
Write $A=e_2(\bar a)$ and $B=e_2(\bar b)$ in the residue field, where $e_2$ is the sum of all unordered products of two different positions. Then
$$
 A+\frac{\chi^2+\chi+1}{\chi^3}B=\chi+\chi^{-1}. \tag{1}
$$
In fact $A=1$ and $B=\chi^2$, so both groups have second elementary sum one on taking **logarithmic** first deviations. In particular a $4+12$ split is impossible without further assumptions. An $8+8$ split is impossible if the two parts are each constant modulo four.

**Proof.** The first moment forces both counts even. The second elementary sum $(20^2-40)/2$ is even. If the two counts were $2\bmod4$, its residue would be $1+\chi^2\ne0$. Thus both counts are multiples of four.

For the reversed list choose the lift $u^{-1}$. On $Y$ we have $\bar a'=\bar a$, including the two endpoints. On $X$ we have $\bar b'=\chi^{-2}\bar b$. Comparing the two first moments modulo four gives
$$
 \sum \bar a+\sum\bar b=0,\qquad
 \sum \bar a+\chi^{-2}\sum\bar b=0.
$$
Both sums vanish separately. So do the sums of their squares on reduction. Expanding the second moment modulo eight gives $|Y|+|X|u^2=0\bmod8$. This forces both counts to be divisible by eight and hence equal to eight.

Let $s=\overline{(\sum a)/2}$ and $t=\overline{(\sum b)/2}$. The first moment divided by four gives $s+t=1$. The sum of the squares of the $a_x$, divided by two and reduced, equals $A$, since $\sum a$ is even. The same relation holds on $X$. Expanding the second moment modulo sixteen and dividing by eight now gives
$$
 1=1+\chi^2+s+\chi t+A+B,\qquad
 (1+\chi)(s+\chi)=A+B.
$$
For each nonendpoint of $Y$, $y'_x=5/(1+2a_x)$ implies $a'_x=-a_x+2(1+a_x^2)\bmod4$. At the two endpoints $a'_x=2=-a_x\bmod4$. There are six nonendpoints of $Y$ and their reduced squares sum to zero. Consequently $s'=s$. The reversed equation is therefore
$$
 (1+\chi^{-1})(s+\chi^{-1})=A+\chi^{-4}B .
$$
For $x\in X$,
$$
 b'_x=-b_x/u^2+2(1/u+b_x^2/u^3)\pmod4.
$$
Since $|X|=8$ and $\sum \bar b_x^2=0$, this gives $t'=\chi^{-2}t$. But $t'=1+s'=1+s=t$. Hence $t=0$ and $s=1$. The last two displayed moment identities then give $A+B=1+\chi^2$ and $A+\chi^{-4}B=1+\chi^{-2}$, so $B=\chi^2$ and $A=1$.

Equation (1) follows immediately. The argument works for every lift $u$. If each group is constant modulo four, take $u$ equal to one of the values on $X$. The endpoints force the common value on $Y$ to be one modulo four. Thus $A=B=0$, contradicting (1).

The [Lean proof](../lean/Sic4/DyadicTwoEdge.lean) now derives the counts and logarithmic sums from the original matrix. The [incidence theorem](dyadic-incidence.md) shows that the partition is shared by any two binary edges with a common vertex.

## Three residue values

Suppose now that the sixteen normalized edge values are units with exactly three distinct residues. Then their multiplicities are $8,4,4$, and writing $r$ for the eightfold residue and $s,t$ for the other two, we have
$$
 st=r^2.
$$
Moreover write $z=s/r$, $u=z+1/z$. Then $u\ne1$, and the following three reduced sums of logarithmic first deviations are forced:
$$
 \left(\sum_{y_x\mapsto v}\overline{(y_x/\tilde v-1)/2}\right)_{v=r,s,t}
   =\frac{1}{1+u}\,(u^2,u,u).
 \tag{2}
$$
The lifts $\tilde v$ may be arbitrary units lifting the three values.

To prove this, the first and second elementary sums show all multiplicities are multiples of four. Indeed the number of odd multiplicities is even, and if exactly two were odd the first moment would imply equality of the two corresponding values. Repeating this argument on the halves by the second elementary sum gives the result. Take variables $a,b$ for the two fourfold values divided by the eightfold one, so the normalized list has residues $1,a,b$ with $a,b$ distinct and different from one. The two moment pairs after dividing by a unit and reversing are still multiples of four in the first moment and of eight in the second.

Put $x=(1,a,b)$ and let $d_i$ be the sum of the reduced first deviations in class $x_i$, using additive deviations of the normalized list. The corresponding logarithmic sum in (2) is $d_i/x_i$. Because the class sizes are even this is independent of the lifts. The two first moments modulo four give
$$
 \sum d_i=0,\qquad \sum d_i/x_i^2=0.
$$
The two second moments modulo eight give
$$
 \sum x_i d_i=(a+b)^2,\qquad \sum d_i/x_i^3=(1/a+1/b)^2
$$
since the sum of reduced squared deviations on either list is zero. In deriving these equations the two exceptional endpoints of the reverse list agree modulo four with inverses, and the same is true of all other terms.

Thus $d_i=\lambda x_i^2(x_j+x_k)^2$ for the complementary indices $j,k$. Put $\Delta=(1+a)(1+b)(a+b)$. Substituting in the last two equations gives
$$
 \lambda\Delta(a+b+ab)=(a+b)^2,\qquad
 \lambda\Delta(1+a+b)/(ab)=(a+b)^2/(ab)^2 .
$$
Eliminating $\lambda$ gives $(a+b)(1+ab)=0$. Hence $b=1/a$, $u=a+b\ne1$, $\Delta=u^2$ and $\lambda=1/(1+u)$. This proves (2).

**A three-profile obstruction.** Let $C$ be a set of labels with all internal entries units. Suppose that for each of the sixteen columns its contacts on $C$ are proportional, by a scalar in the fraction field, to a list of units. Consider the resulting projective residue columns on $C$. If there are precisely three distinct profiles, the sixteen columns are divided among them with multiplicities $8,4,4$. In this case $C$ is separated into only two classes by the ratios of the profiles. In particular no pair of profiles can have a ratio taking three or more distinct values on $C$.

Indeed each pair of labels on $C$ either gives three distinct residues of the normalized list, two, or one. Any pair giving two separates a single profile of multiplicity eight by the two-value lemma. If no pair gave three distinct values, at least two different profiles would have to be isolated in this manner, impossible. Thus the group sizes are $8,4,4$. Divide the three profiles coordinatewise by the first, eightfold profile, leaving $(1,z_i,w_i)$ at each $i\in C$. A pair $i,j$ has three distinct values exactly when $z_i/w_i\ne z_j/w_j$. In fact a pair with just two values must isolate the eightfold profile. The three-value calculation then gives $z_iw_i=z_jw_j$ at every pair with three distinct values. The graph of these latter pairs is connected since at least two classes of $z_i/w_i$ occur. Thus $z_i w_i$ is constant throughout, and we may choose $w_i=1/z_i$. A pair which differs on the profiles therefore has three distinct values.

For each of the three profile groups the logarithmic sums in (2) add along directed edges. To see this, choose a unit representative of each contact vector on $C$ and lift its residue profile consistently at all labels. A logarithmic first deviation of $y_x$ is a difference of the two contact deviations plus an edge-dependent scalar from $q/T_{ij}$ and the chosen lifts. This scalar disappears on summing over the even group size. The endpoint correction also disappears since $q^2=5\equiv1\bmod4$. Thus the sum of the first and second entries on the right of (2), namely $u(z_i/z_j)=z_i/z_j+z_j/z_i$, is additive. If three distinct $z_i$ occurred we could normalize them to $1,x,y$ and get
$$
 u(x/y)=u(x)+u(y)\quad\Longleftrightarrow\quad (x+y)(1+x)(1+y)=0.
$$
This is impossible, proving the claim.

## Direct obstruction for two profiles on a common block

Let $C$ be a principal set of labels with all internal entries units. Suppose that every column has contacts on $C$ of a common valuation, allowed to depend on the column. On removing this common scale and reducing, suppose that **exactly two** projective columns occur. The internal block has rank one on reduction, because it has rank at most two and is reciprocal with diagonal one over the residue field in characteristic two. In fact any triangle product $t\ne1$ would give determinant $t+t^{-1}\ne0$ on that triangle. Make the internal reduction all ones. Write $\mathbf1$ on $Y$ and $\chi$ on $X$ for the two projective column profiles, so $Y\supseteq C$ and all sixteen labels occur in these two groups. The group sizes are both eight by the two-value lemma.

**Proposition.** The profile $\chi$ has exactly two distinct values.

**Proof.** Suppose there are at least three. For each exterior column $x$, scale that column and its opposite row reciprocally so that all entries on $C$ are units and the reduced column is exactly its assigned vector. For an internal column the residues are already one. On $C$ use the matrices $H^x_{ij}=T_{ix}T_{xj}$. Their reductions are $J$ and $Z_{ij}=\chi_i/\chi_j$. Fix a unit lift of each $\chi_i$ and take ratios to lift $Z$. Since even at a diagonal label $q^2=5\equiv1\bmod4$, the first deviations of $H^x$ from the assigned lift, divided by two and reduced, have the form
$$
 d_i(x)+d_j(x)\quad(x\in Y),\qquad
 Z_{ij}(d_i(x)+d_j(x))\quad(x\in X).
$$
Here $d_i(x)$ is the logarithmic first deviation of $T_{ix}$ from its assigned value.

The two displayed spaces of matrices are independent modulo $\langle J,Z\rangle$. Indeed an equality
$$
 p_i+p_j+Z_{ij}(w_i+w_j)=a+b Z_{ij}
$$
implies $w_i+w_j=b$ whenever $\chi_i\ne\chi_j$, by comparing the transposed entries. Three different values force $b=0$, so $w$ is constant. The diagonal then gives $a=0$ and $p$ is constant.

For a fixed pair $i,j$ and one chosen group, take a linear functional annihilating $J,Z$ and the other group's deviation space and returning $d_i+d_j$ on the chosen deviation space. Lift it to a linear functional $\ell$ over $O$ killing the chosen lifts of $J,Z$ exactly. A unit two-minor of the two vectorized matrices suffices for the correction. Then $(\ell(H^x)/2\bmod2)_x$ is exactly the selected deviation vector extended by zero to the other group.

All these vectors are mutually orthogonal for the dot product. Indeed the full polarized moment is
$$
 \sum_x H^x_{ij}H^x_{kl}=4(T_{ij}T_{kl}+T_{il}T_{kj}).
$$
Contracting with any two lifted functionals, dividing by four and reducing gives zero since all internal entries reduce to one. Thus on each group the quantity $e_2((d_i(x)+d_j(x))_x)$ is additive along edges. In characteristic two the polar form of $e_2$ is the dot product plus the product of the sums. Each sum vanishes since self-orthogonality implies its square is zero. Shifting every deviation in a group by a common scalar leaves $e_2$ unchanged because the group has size eight, the sum is zero, and $\binom82$ is even. This also covers the normalizer $q/T_{ij}$ in the edge list.

On any three labels with distinct values of $\chi$, the two-value lemma above says this additive quantity is one on all three edges. This contradicts $1+1=0$ in the residue field and proves the assertion.

## Consequence for a varying regular class with few exterior labels

Suppose a cyclic three-class leading configuration has a class $C$ whose internal entries reduce to one and whose two incident rank-one full rectangles have, on $C$, one constant and one varying contact profile $\chi$ with at least three distinct values. Assume that **each exterior label has uniform contact valuation on $C$**. With at most four exterior labels this configuration is impossible.

Indeed the critical labels already give the two projective profiles $\mathbf1,\chi$. All sixteen restricted dyads on $C$ are integral and their reductions are reciprocal matrices $Z(p)_{ij}=p_i/p_j$ for the various contact profiles $p$. Their linear and polarized second sums vanish on reduction by the trace basis identities with integral internal contacts. Every linear evaluation of these matrices has vanishing second elementary sum as well, by dividing the squared first sum minus the sum of squares by two before reduction. These assertions count labels with multiplicity.

Any three distinct such dyads are independent by the rank inequality for a matrix product: a dependence with all coefficients nonzero on $m$ terms forces the ranks of the columns $p$ and rows $p^{-1}$ to sum to at most $m$, while both ranks are at least two on two or more distinct profiles. Any four containing $\mathbf1,\chi$ are also independent. Otherwise both ranks are two, so another profile has the form $a+b\chi$ with inverse $d+e/\chi$. Multiplying and equating to one on three distinct entries forces a polynomial of degree at most two to vanish identically, giving $ae=bd=0$ and $ad+be=1$. Only the original two profiles then occur.

Let $h$ count the distinct profiles of odd multiplicity. The linear evaluation space on those profiles is self-orthogonal by the tensor identity, so its dimension is at most $h/2$. Here $h$ is even and at most six. For $h=2,4$ the three-dyad independence test (or its two-dyad version) gives a contradiction. For $h=6$ both critical profiles occur in this set, contradicting four-dyad independence. Hence all multiplicities are even. There can therefore be at most two additional profiles, so all distinct dyads are independent. Evaluating with the indicator of each profile forces each multiplicity divisible by four by the second elementary sum identity. At most one further profile remains. Both the two-profile and the three-profile obstructions just proved forbid three different values of the original $\chi$.

This last consequence does not exclude contacts whose valuations vary within $C$, or the situation with five or more exterior labels.
