# The two outer coordinates are determined by the four inner ones

**Theorem.** Work at a [normalized regular mark](marked-identities.md) on the additive branch with a nonzero endpoint fourth moment. Suppose the four columns of values $u,x,y,v$ on the fifteen exterior labels are given. Then the Gram array is determined up to a permutation within fibers of the four given functions. In fact the only possible ambiguity is one transposition. The outer functions are determined up to this ambiguity and the simultaneous shear
$h\mapsto h+t v,\ c\mapsto c-t u$.

The proof needs only the indicated low moments, the incidence bounds and the additive parametrization with all multiplicities at most two. It works after a common change of the middle coordinates in either realization, provided the moment equations used below still hold.

## Comparing two completions

Write $G_{ij}=-1+u_i h_j+x_i y_j+c_i v_j$ for exterior indices. The diagonal equations in two completions imply
$$
 h'_i-h_i=v_i r_i,\qquad c'_i-c_i=-u_i r_i
$$
for some scalar $r_i$ whenever $(u_i,v_i)\ne(0,0)$. Call this set of indices $I$. At most two labels are omitted, so $|I|\ge13$. On $I$ we have

$$
 G'_{ij}-G_{ij}=u_i v_j(r_j-r_i).
$$

If $u_i=0$ at some index of $I$, row $i$ is unchanged on $I$, so the opposite products force $r_j=r_i$ whenever $u_j\ne0$. All indices with $u=0$ therefore have the same value as well. The argument for $v_i=0$ is dual. There is a nonzero value of each endpoint by the first moments with $h,c$. We may henceforth suppose $u_i v_i\ne0$ throughout $I$.

## Moment restrictions on the changes

Use $u=ke(T^3+bT-a)$, $v=kb(T^3+eT-a)$, with $b=e+1$, $keb\ne0$. In particular $T$ and $T^3-a$ span the same space as $u,v$. A missing index occurs only at $T=a=0$. For every monomial $F$ of degree two or three in $u,v$,
$$
 \sum_{i\in I} F_i=\sum_{i\in I} r_i F_i=0. \tag{1}
$$
The first equality uses the vanishing moments. For the second, replace one factor $v$ by $h'-h$, or one factor $u$ by $c-c'$, and use the identical second and third moments in the two completions. Omitted labels contribute zero since at least one endpoint factor remains. If $a\ne0$, there are no omitted labels and the same argument works in degree one.

Thus (1) holds for the following powers of $T$, by expanding products of $T,T^3-a$:
* for $a=0$, powers $2,3,4,5,6,7$;
* for $a\ne0$, all powers $0$ through $7$, since $T^3-(T^3-a)=a$.

In the first case $T_i\ne0$ on $I$, and in either case the parameters have multiplicity at most two. In particular $r$ cannot take exactly two values. Otherwise on the smaller class (of size at most seven) the listed power sums vanish. For $a=0$ the sum of first powers also vanishes by cubing. Vandermonde inversion on the distinct parameters forces every multiplicity there to be zero in the field. For $a=0$ use positive powers starting at one, which is valid since no parameter is zero.

## An alternating form on six coordinates

For $i,j\in I$ write $H_{ij}=G_{ij}/(u_i v_j)$. Opposite products are preserved, so for $r_i\ne r_j$ the two values $H_{ij},H_{ji}$ are exchanged. Indeed
$(H_{ij}+r_j-r_i)(H_{ji}+r_i-r_j)=H_{ij}H_{ji}$ gives $H_{ij}-H_{ji}=r_i-r_j$.
Consequently
$$
 K_{ij}=H_{ij}-H_{ji}-r_i+r_j
$$
is zero between different classes of $r$. It is the alternating Gram matrix of
$$
 z_i=(1,\ 1/u_i,\ 1/v_i,\ x_i/u_i,\ y_i/v_i,\ c_i/u_i-h_i/v_i-r_i).
$$
In order from coordinate one through six the form is
$z_6 z'_1-z_1 z'_6-z_2 z'_3+z_3 z'_2+z_4 z'_5-z_5 z'_4$.
It is nondegenerate. The first five coordinate functions are independent. Indeed multiplying by $uv$ gives $uv,v,u,xv,uy$, independent in the [marked basis](marked-identities.md) of six linear and nine mixed functions. These five all vanish at omitted labels. The basis assertion follows directly from the hyperbolic pairing of the six linear functions, their orthogonality to the mixed functions and the invertible mixed trace pairing.

The $z_i$ span either the six-space or a hyperplane. In the latter case the restricted alternating form has a one-dimensional radical. Modulo the radical the different classes span mutually orthogonal subspaces in a nondegenerate space. Their sum is direct and each is nondegenerate, since a vector in one class orthogonal to that class is orthogonal to the entire span. Call a class positive if its image is nonzero. Its image has dimension at least two.

Suppose $r$ is nonconstant, so there are at least three classes. In dimension six there must be exactly three classes of dimension two. In each, both triples $(1,1/u,x/u)$ and $(1,1/v,y/v)$ satisfy a nontrivial linear relation. Thus both rows and columns lie in planes, giving at most four labels per class by [incidence](incidence.md), fewer than thirteen in total.

## The hyperplane case

Here the quotient has dimension four. Labels in the radical all have the same $z_i$ because their first coordinate is one. They have identical $u,v,x,y$ and constitute a set $J$ of at most two labels. Remove them for the class count, leaving one or two positive classes. At least one radical label exists because there were at least three values of $r$.

If there are two positive classes with values $d_1,d_2$, let $B$ be the smaller one, with value $d_1$. Put $t=T_j$ for $j\in J$. By (1),
$$
 \sum_{i\in B} T_i^k=\mu t^k,\qquad
 \mu=\sum_{j\in J}\frac{d_2-r_j}{d_1-d_2}
 \tag{2}
$$
for all the indicated exponents. When $a=0$, the equations at $2,6$ imply $\mu^3=\mu$, since $t\ne0$. Cubing then gives (2) also at $1$.

If $|B|\le6$, Vandermonde inversion on the parameters in $B$ together with $t$ shows that every parameter of $B$ is $t$. This is impossible since a positive class needs at least two labels and $t$ already occurs in $J$. Otherwise $|B|=7$, there are fourteen nonradical labels and just one radical label $j$. For $a\ne0$ the eight moments through degree seven still give the contradiction. For $a=0$ we have $\mu^3=\mu$ and $r_j$ differs from both class values. Thus $\mu$ is neither zero nor $-1$, so $\mu=1$. Now (2) holds at degree zero as well since $7=1$ in the field, and the same argument applies.

There remains just one positive class. Subtract its common value from all $r_i$ by an outer shear. There are exactly two radical labels $i,j$, since at least three distinct classes were required. By (1) with $F=uv$ we have $r_i+r_j=0$. Denote their common endpoints by $u,v$. Equality of the last coordinates of $z_i,z_j$ and the original diagonal equations give
$$
 r_i-r_j=2(h_j-h_i)/v.
$$
Hence $h'_i=h_j,\ h'_j=h_i$ and likewise for $c$. This is the transposition in the statement.

Finally, after aligning the labels on $I$ and applying a shear if necessary, the values off $I$ are fixed by the moments of $h,xh$ and $c,yc$. Indeed at the origin $xy=-1$, and two origin labels cannot have the same $x$ or the same $y$, since their opposite entries would both be one. This completes the proof.

The Lean [local lemmas](../lean/Sic4/OuterSwitch.lean) check the switch identity, the positive-power Vandermonde test and the single exceptional coefficient. The argument combining them with the alternating form is given above.
