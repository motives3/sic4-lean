# An oriented triangle with a pole of order at least three

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$ and fraction field $K$. Write $v(2)=1$. Suppose $q^2=5$ and $T$ is a sixteen-by-sixteen matrix over $K$ with rank at most four, diagonal $q$, and reciprocal opposite entries off the diagonal.

**Theorem.** There are distinct labels $a,b,c$ with
$$
 v(T_{ab}T_{bc}T_{ca})\le-3.
$$

In a four-dimensional complex SIC these products are the normalized oriented triple traces $5\sqrt5\,\operatorname{tr}(P_aP_bP_c)$. Apply the result separately at each unramified dyadic place of the oriented field. Neither the place nor the three labels need be invariant under conjugation. No assumption on the symmetry group of the lines enters the proof. At a prescribed mark the [earlier result](dyadic-slopes.md) guarantees a pole, with no order-three assertion.

## Reduction to a critical quadrangle

Give each edge weight $w_{ij}=-v(T_{ij})$. Triangle weights are integers. Suppose they are all at most two. Splitting a quadrangle along a chord gives a sum of two triangle weights, hence at most four. The [cycle-mean bound](dyadic-slopes.md) gives $\rho\ge1$ and a shortest critical cycle of length at most four. It follows that $\rho=1$ and such a cycle has length four. All four of its forward triangles have weight two, by using both chords. The [chord calculation](../lean/Sic4/DyadicChord.lean) also shows that the two opposite chords have weight zero in a balanced gauge.

Use the strict gauge and the four-class lemma from the cycle-mean proof. Its cyclic classes $A,B,C,D$ have size at least three. In this gauge every forward edge between successive classes has weight one. The core potentials differ by integers, since one can follow critical paths. We can translate them simultaneously to be integral. All internal and opposite edges in the core have integral weight of absolute value strictly below one, hence zero. The same description holds for any choice of one label in each class. In particular any quadrangle of weight four in the original matrix runs through these classes in cyclic order.

## Why the contact argument works at slope one

In the balanced core multiply **both the rows and the columns** of $B\cup D$ by two. With $E=A\cup C$ first, the reduced matrix has the form
$$
 \begin{pmatrix} G_E&M\\N&0\end{pmatrix}.
$$
Each of $M,N$ consists of two disjoint rank-one forward links and has rank two. This is the same block equation as in [the half-slope argument](dyadic-half.md#the-four-classes). There the scaling used only columns after a change of gauge. In either case $G_E(\ker N)\subseteq\operatorname{im}M$. The corresponding statement for $B\cup D$ follows by rotating the classes.

Consequently, in a class $A$ the internal entries reduce to one after an internal unit gauge, and at least one of the neighboring column profiles is constant. The profiles are the outgoing factor $r$ and the reciprocal $v^{-1}$ of the incoming factor. Their ratio $\chi=rv$ has zero sum and zero second elementary sum. Both opposite rectangles on $A,C$ have reduced rank at most two. If the first has rank two its column space contains $r$, and if the second has rank two its row space contains $v^{\mathsf T}$. These implications use only the displayed block inclusion, as explained in the half-slope proof.

For an exterior point $x$, take one representative from each class to form a pivot $V$. Put $z_i=w_{x i}$ for $i\in V$. All these numbers are in $(-1,1)$ and congruent modulo one. The pivot $2T[V,V]$ is integral with monomial invertible reduction. Thus
$$
 q=T[x,V]\,T[V,V]^{-1}T[V,x]
$$
has valuation at least $1-\max z_i+\min z_i$. Since $q$ is a unit the spread is at least one. It is therefore exactly one and the four entries occupy two levels. If the representative of $A$ is at the higher level, interpolation
$$
 T[x,A]=T[x,V]\,(2T[V,V])^{-1}(2T[V,A])
$$
after removing the largest weight gives a nonzero row on reduction, as witnessed by the representative itself. The rightmost factor has just the preceding class row nonzero, proportional to $v^{\mathsf T}$ with full support. This proves uniform weight on $A$ and the column profile $v^{-1}$. At the lower level the transpose gives the other profile, $r$. This step uses only the extreme values for the four representatives and does not assume uniformity in advance.

The comparisons of levels can be made in a finite extension. For divided moments on a class, dephase at one of its members in the original field. Every column then has unit contacts with that class. Its projective residue profile in the internal all-ones gauge is unchanged. This returns all divisions by two to the unramified ring.

## Forcing four constant quartets

Consider a class of size three or four. If $\chi$ varies it takes at least three values by the two elementary sums. Its two known neighboring profiles differ in at least three coordinate ratios. One is constant and occurs at least six times, counting the internal labels and one neighboring class. Only the opposite class can contribute other profiles.

There are at most two projective profiles from that opposite class. Indeed if it supplies three, both opposite rectangles have rank two. Divide all their columns on $A$ by the first of the three profiles, multiplying the reciprocal rows by the same vector coordinatewise. We obtain spans $\langle1,z\rangle$ and $\langle1,z^{-1}\rangle$ for a nonconstant $z$. A third profile and its reciprocal give
$$
 (a+bz)(c+d/z)=1,\qquad abcd\ne0 .
$$
Thus $z$ takes at most two values. Products of members of the two spaces are constant on the same two parts, contradicting the presence of the two factors with product $\chi$.

The [profile dyads](dyadic-edges.md#consequence-for-a-varying-regular-class-with-few-exterior-labels) on these at most four profiles are independent. Evaluating with the individual indicators shows that every multiplicity is divisible by four. Since one is at least six, at most three distinct profiles remain. Both the [two-profile](dyadic-edges.md#direct-obstruction-for-two-profiles-on-a-common-block) and [three-profile](dyadic-edges.md#three-residue-values) tests exclude a ratio with three distinct entries. This proves that $\chi$ is constant on every class of size at most four. A constant list has length divisible by four. No class has size three, so the four classes all have size four and there are no exterior labels.

For two different members of $A$, twelve of their sixteen normalized edge values now reduce to one. The other four values have zero sum and zero second elementary sum, and their reciprocals have zero sum by reversing the edge. Thus their monic root polynomial is $X^4+c$ in characteristic two. They coincide. If this value differed from one, it would give a forbidden split into twelve and four. All columns on $A$ therefore have the constant profile. This argument applies to every class.

## The contradiction in the original entries

Take any quadrangle $a,b,c,d$ of weight four with $a\in A$. For each of the other three members $i$ of $A$ and each $j\in\{b,c,d\}$ the unit $T_{ai}T_{ij}T_{ja}$ reduces to one. This is exactly the [quartet profile condition](../lean/Sic4/DyadicProfile.lean) in the original entries. The triangles $abc,acd,abd$ each have weight two. Dephasing at $a$ makes the three forward contacts on $b,c,d$ have pole order two. In the [seven-label obstruction](dyadic-seven.md) take $\alpha=\beta=\gamma=\delta=4$. It gives a contradiction.

The [Lean implication](../lean/Targets.lean) named `order_three_from_geometry` takes the earlier cycle bound and the quartet profile condition as hypotheses. It uses the two properties of a local realization that reduction detects units and a weight-zero field element has an integral lift with nonzero residue. The extraction of the four classes and the profile argument above are written proofs. The order-three bound leaves both higher poles and ramified dyadic places to consider.
