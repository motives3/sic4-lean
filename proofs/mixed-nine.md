# An obstruction from six doubletons at a regular mark

Work in the characteristic-three array at a [normalized regular mark](marked-identities.md). On the other fifteen labels write the row and column factors as
$(-1,u,x,c)$ and $(1,h,y,v)^{\mathsf T}$, and write $m$ for summation with multiplicity. We use the frame identities, the two third-moment tables and the [incidence bounds](incidence.md) (independence on triples, spanning on seven labels, and no five labels planar on both sides).

**Proposition.** Suppose some pair has multiplicity nonzero in the field and the fifteen pairs satisfy
$$
 F=u^3+\lambda v^3-\alpha-\beta u-\gamma v-\delta uv=0,
 \qquad \lambda\delta\ne0.
$$
Then there are at least ten distinct endpoint pairs. This does not exclude the reference model, whose pairs are five triples. The lemma below also applies without a specified cubic when the stated fiber and mean conditions hold.

## A lemma on the odd parts

Assume there are six doubletons and three singletons, no line contains four distinct pairs, and the fiber means of $x,y$ have the respective forms
$$
 x_0+B u,\qquad y_0+D v.
$$
These assumptions are incompatible with the marked array.

Make the dual change
$$
 x\mapsto x-Bu,\qquad y\mapsto y-Dv,\qquad
 h\mapsto h+B(y-Dv),\qquad c\mapsto c+D x
$$
with all expressions on the right in the old variables. The product $uh+xy+cv$ is unchanged. The new $x,y$ have constant means. Since every centered odd monomial sums to zero within each fiber,
$$
 0=m((x-x_0)^2(y-y_0))=-2x_0,\qquad
 0=m((y-y_0)^2(x-x_0))=-2y_0.
$$
Here we used $m(xy)=1$, vanishing first and pure second moments, and vanishing mixed third moments, all preserved by the dual change. Thus $x,y$ vanish at singletons and have opposite signs at the two members of each doubleton.

Use one position per doubleton. Write $X,Y,H,C$ for the four six-vectors of half differences of $x,y,h,c$ respectively, in any common choice of order within each pair. The functions $u,v$ below denote their restrictions to those six positions. Equip this space with the nondegenerate pairing $2\sum_{j=1}^6 f_j g_j$. This is the pairing of the corresponding functions which change sign within each doubleton and vanish at all singletons. Products involving one such function may be computed against the odd part of the other factor.

The first four vectors
$$
 X,\quad Y,\quad Xv,\quad Yu
$$
are independent. Indeed $x,y$ are a hyperbolic pair, perpendicular to the mixed products, and the mixed products form a nine-dimensional basis of their span by the mixed fourth moments. The last two span a totally isotropic plane $W$ by the same fourth moments. The perpendicular of these four vectors in the six-space is exactly $W$.

Each of $H,C,uH,vC$ is in that perpendicular. For $H,C$, use vanishing second moments against $X,Y$ and mixed third moments against $Xv,Yu$. For $uH,vC$ use mixed third moments against $X,Y$, and the four mixed fourth moments on $uhxv, u^2hy, cxv^2, cuyv$, all zero. Also $uH+vC=0$ by subtracting the two diagonal equations, since $xy$ is even.

First suppose $H,C$ independent, so they span $W$. Write
$$
 uH=eH+fC=-vC .
$$
No position has $(H,C)=(0,0)$. Otherwise $Xv=Yu=0$ there as well. If $v$ or $u$ is nonzero this gives an identical pair of rows or columns, contrary to the opposite products. If $u=v=0$, the diagonal gives $XY=-1$, and the two internal off-diagonal entries are zero. Hence the determinant vanishes at all six positions,
$$
 uv+fu-ev=0 .
$$
We have $ef\ne0$. Otherwise one of the two lines in this equation is a zero axis and contains at most two doubletons (include the mark and use spanning on seven labels). The other line contains at most three. It follows that every $u,v$ is nonzero, since $(0,0)$ is impossible as above. Write $H=vL,\ C=-uL$ pointwise. Then $Xv,Yu\in\langle H,C\rangle$ gives
$$
 X,Y\in\langle L,H,C\rangle
$$
by $u/v=(e-u)/f$ and $v/u=(v+f)/e$. This contradicts the independence of $X,Y,Xv,Yu$.

If $H=tC$ with $t\ne0$ and $C\ne0$, its support lies on $v=-tu$ and has size at most three. The $v$ values there are distinct. Both $C$ and $vC$ lie in $W$, so the three sums of $v^j C^2$ for $j=0,1,2$ vanish. Vandermonde inversion contradicts $C\ne0$. If instead $H=0$, the support of $C$ is on $v=0$ and has size at most two. There $u$ is nonzero, and writing $C=aXv+bYu$ gives $C=bYu$ on its support. For $C\ne0$, $b$ is nonzero. Orthogonality to $C,Y$ gives zero sums of $C^2,C^2/u$, again impossible. The case $C=0$ follows by interchanging the sides.

We are left with $H=C=0$. On each doubleton the opposite off-diagonal entries both equal $1+XY$ by the diagonal. Thus $1+XY\in i\mathbb F_3$ for a fixed $i^2=-1$. Since six is zero in the field,
$$
 1=m(xy)=2\sum_{j=1}^6 X_jY_j\in i\mathbb F_3 ,
$$
a contradiction. This proves the lemma.

## Nine active points

Call a pair active when its multiplicity is not divisible by three. We now assume $F$ is the mixed cubic above. Its only possible linear factor would be $u+\rho v+$ constant, $\rho^3=\lambda$, ruled out by the nonzero quadratic term after substitution. In particular no line contains four pairs. At least one pair is active by hypothesis.

Let $n$ be the number of active pairs. Their nonzero weights give a relation on evaluations of cubics since all moments of degree at most three vanish. If $n\le8$, add further points on $F$ to make nine. Two independent cubics modulo $F$ pass through these nine points by the evaluation relation, and one nonzero combination would also pass through a tenth, contradicting Bézout. Hence $n\ge9$.

When $n=9$ the points form the transverse affine complete intersection of $F$ with another cubic $Q$ by the same argument. Quadratics have rank six. With the nondegenerate pairing weighted by the nine active multiplicities, their perpendicular is precisely $\langle1,u,v\rangle$. Therefore the three classes $u^2,uv,v^2$ modulo the affine functions have nonsingular Gram matrix
$$
 \begin{pmatrix}a&b&0\\ b&0&c'\\0&c'&d\end{pmatrix},\qquad
 (a,b,c',d)=(m(u^4),m(u^3v),m(uv^3),m(v^4)).
$$
The entries follow from $m(u^2v^2)=0$.

First let the nine active points account for all fifteen labels. Both fiber means of $x,y$ are affine in $u,v$ by the perpendicular calculation. If $bc'\ne0$ then $m(xuv^2)=m(yu^2v)=0$ give the aligned means in the lemma. Every fiber has size at most four, since five labels with common $u,v$ are planar on both sides. If there is a quadruple, there are at least five singletons. Their rows are planar by the formula for $x$, and their columns by the one for $y$, impossible. Otherwise there are six doubletons and three singletons, ruled out by the lemma.

## A vanishing off-diagonal fourth moment

We continue to assume nine active points accounting for all fifteen labels. Assume $c'=0$ after exchanging sides if necessary. Under exchange replace $u,v$ by $-v,-u$ respectively, and similarly reverse and negate the middle and outer coordinates. This preserves the displayed endpoint contraction signs and the mixed-cubic form. Then $a=0$ by pairing $F$ with $u$, and $b,d\ne0$ by nonsingularity. Pairing with $v,u^3$ gives $b+\lambda d=0$ and $\gamma=0$, using $m(u^4v)=0$ and the cubed second moments.

Choose $Q$ modulo $F$ with no $u^3$ term. Pairing with $u,v$ first kills the $u^2v$ coefficient and then the $v^3$ coefficient. Normalize the remaining cubic coefficient to one. Pairing with $u^2,uv,v^2$, using
$$
 m(u^4 v)=m(uv^4)=0,\qquad m(u^3v^2)=a,\quad m(u^2v^3)=-d ,
$$
gives
$$
 Q=uv^2-u^2/\lambda+E u+F_0 v+G .
$$
Consequently the Jacobian on the nine points is
$$
 J=F_u Q_v-F_v Q_u=\beta uv-\beta F_0+\delta(G-Eu).
$$

The value of $J$ multiplied by the point's multiplicity in the field is a nonzero constant on this intersection. To see this, fix a point $(r,s)$ and write the differences of $F,Q$ from their values there as successive divided differences in $u,v$. The determinant of the resulting two-by-two matrix is $J(r,s)$ at that point and zero at the other eight. It has total degree at most four in $u,v,r,s$. In summing with multiplicities, only terms of degree four in $u,v$ can survive, hence the answer is constant in $r,s$. Transversality gives nonvanishing.

The numbers of positive and negative weights sum to nine and agree modulo three. At least six points therefore have the same weight. If $\beta\ne0$, on these six we have $uv=\eta u+\xi$ for constants $\eta,\xi$. Substitution in $Q$ gives a second quadratic relation with nonzero $u^2$ coefficient and no $uv$ term. Two independent quadratics through six points on an irreducible cubic are impossible: a combination through a seventh would contradict Bézout. If $\beta=0$, a linear function equal on six points must be constant, so all weights agree. They cannot all be negative with fifteen labels. All positive weights give two quadruples and seven singletons. Since $b\ne0$, the mean of $y$ is affine in $v$ alone by $m(yu^2v)=0$. Seven singleton columns are planar, again impossible. This completes the exclusion of exactly nine distinct pairs.

The proof separates the assumptions on the support from the use of the mixed cubic. In particular, if the nine active points are the entire support, no conic contains them and $bc'\ne0$, the aligned-means argument applies even without a prescribed cubic, provided no line contains four of the points.
