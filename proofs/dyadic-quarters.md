# Exclusion of the dyadic slope three quarters

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$, and write $v(2)=1$. Let $T$ be a matrix of size sixteen over its fraction field, of rank at most four, with diagonal $q$, $q^2=5$, and opposite off-diagonal products one. The pole weight of an entry is the negative of its valuation. Diagonal similarity adds target offsets and subtracts source offsets.

**Theorem.** The maximum cycle mean of the pole weights cannot equal $3/4$.

We use [the profile forms at slope three quarters](dyadic-four.md), [the triple computation](dyadic-triple.md), and the [two-profile and three-profile obstructions](dyadic-edges.md). The last local argument below applies at arbitrary integral pole weights and only needs seven labels. No bound on the residue degree is required.

## 1. Four classes of size four

If the maximum cycle mean is $3/4$, every critical cycle has length divisible by four because its weight is integral before the gauge change. In particular there is no critical triangle. A shortest critical cycle has length at most four by the monomial leading pivot. Thus the hypotheses of [the four-class calculation](dyadic-four.md) hold. Each class has at least three labels. Its internal entries are units with rank-one reduction. In an internal unit gauge making this reduction all ones, the two neighboring contact profiles include the constant column. Their coordinatewise ratio is the class weight vector $w$ up to a common factor or inversion.

A class of size three would have exactly two projective residue profiles over the sixteen columns, one constant and one taking three different values, by [the triple argument](dyadic-triple.md). This is ruled out by the direct obstruction for two profiles in [the edge calculation](dyadic-edges.md). All four classes therefore have size four and there are no exterior labels.

Call a class regular here if each of the sixteen columns has constant contact weight throughout that class. By the last assertion of [the four-class calculation](dyadic-four.md), at least three classes are regular. Indeed a failure requires variation within a column of an opposite rectangle, and such variation forces a single sign throughout the other opposite rectangle. Within the first rectangle row and column variation cannot coexist. Regularity refers only to the weights.

## 2. A regular class has one contact profile

Dephase at a member of $A$ over the original field. The contacts with $A$ then have weight zero and its internal entries still reduce to one. The column profiles change only by projective scalars, as explained in [the gauge argument](dyadic-slopes.md#exact-and-divided-moments). Thus the divisions below use the original unramified ring.

Fix a regular class $A$. Use a unit gauge making the internal residue $J$. For each label $x$, scale its contact column on $A$ to units and call the reduced column $p_x$. Put
$$
 Q_x=(p_x(i)/p_x(j))_{i,j\in A}.
$$
The reduction of $(T_{ix}T_{xj})_{i,j\in A}$ is $Q_x$. Every linear evaluation $z_x=\ell(Q_x)$ satisfies
$$
 \sum z_x=e_2(z)=0,\qquad \sum z_x z'_x=0
$$
for any second evaluation $z'$. These are the divided and polarized moments on the integral contacts, as in Section 2 of [the triple argument](dyadic-triple.md).

There are at most two known profiles on the twelve labels of $A$ and its two neighbors. They include the constant column. Thus at most six distinct profiles occur in total. If $w$ is nonconstant its four values are distinct. Indeed one repeated value and $\sum w_i=0$ would force two pairs, and then $e_2(w)=0$ would make both pairs equal.

Any three distinct profile matrices are linearly independent. In fact a linear relation on $k$ terms with nonzero coefficients forces the sum of column rank and reciprocal row rank to be at most $k$, and each is at least two on two or more distinct profiles. Any four containing both the constant profile and a profile $\chi$ with at least three distinct coordinates are also independent. Otherwise both ranks would be two, putting a third column in the span of $1,\chi$ and its reciprocal in the span of $1,\chi^{-1}$. The identity $(a+bt)(c+d/t)=1$ at the coordinates of $\chi$ holds identically after clearing the denominator, allowing only the two given profiles.

Let $h$ count those distinct profiles whose multiplicities are odd. Their evaluation code is self-orthogonal, by deleting even contributions from the polarized moment. Its dimension is at most $h/2$. For $h=2,4$ this contradicts the preceding rank bounds. For $h=6$ all six profiles must occur with odd multiplicity. There must then be two distinct known profiles on the twelve labels and one new profile for each of the other four. The nonconstant known profile has four different coordinates by the assertion on $w$. The rank is at least four, again impossible. Thus all multiplicities are even.

At most two additional profiles can now occur on the opposite class. The same independence argument shows that all distinct profile matrices are linearly independent. Their individual indicator vectors are evaluations, so each multiplicity is divisible by four by the $e_2$ test. There are at most three profiles. If $w$ is nonconstant, the two known profiles differ by a ratio taking four distinct values, excluded in both the two-profile and three-profile cases by [the dyadic edge tests](dyadic-edges.md).

If $w$ is constant, the original twelve labels have just the constant profile. A second profile would have multiplicity four. On a pair where its contact ratio is nontrivial, this gives a $12+4$ split, again impossible. Hence **every regular class has just the constant contact profile**.

## 3. A seven-label obstruction at integral weights

The [marked Schur proof](dyadic-seven.md) also gives this result without the internal residue assumption. Its [Lean theorem](../lean/Sic4/DyadicSeven.lean) uses the three pole denominators.

This lemma needs neither the critical graph nor any of the moment conditions.

Suppose four labels $A$ and three other labels $b,c,d$ admit a gauge with internal entries of $A$ reducing to one. All contacts from $A$ to $b,c,d$ are units whose reductions on $A$ are individually constant. Let
$$
 p=-v(T_{bc}),\qquad s=-v(T_{cd}),\qquad r=-v(T_{bd}).
$$
Suppose $p,s,r$ are positive integers and $p+s-r\ge2$. Then the seven-by-seven matrix cannot have rank at most four.

**Proof.** Fix $a\in A$, put $A'=A\setminus\{a\}$ and make all entries from and to $a$ exactly one off the diagonal by a unit gauge. This preserves the hypotheses and puts all contacts with $A$ equal to one on reduction. Write $I=(b,c)$, $J_0=(c,d)$ and
$$
 H=T[I,J_0]=
 \begin{pmatrix}T_{bc}&T_{bd}\\q&T_{cd}\end{pmatrix},
 \qquad
 S=T[:,J_0]H^{-1}T[I,:],\qquad R=T-S.
$$
The determinant of $H$ has valuation $-p-s$. The entry valuations in its inverse, indexed by rows $c,d$ and columns $b,c$, are
$$
 \begin{pmatrix}p&p+s-r\\p+s&s\end{pmatrix}.
$$
Consequently $H^{-1}$ is even, and its off-diagonal positions in the displayed order vanish modulo four. Also $R$ has rank at most two by Schur complementation. The block of $S$ on rows $(d,A)$ and columns $(b,A)$ is even, since $T[d,J_0]$ and $T[I,b]$ are integral and all contacts with $A$ are units. In particular
$$
 L=R[(d,a),(b,a)]\equiv\begin{pmatrix}0&1\\1&1\end{pmatrix}\pmod 2
$$
is a unit pivot of $R$.

For $i,j\in A'$ put $r_i=e_i^{\mathsf T}-q^{-1} e_a^{\mathsf T}$ and $s_j=r_j^{\mathsf T}$. Define $F_{ij}=q r_i T s_j=qT_{ij}-1$. The row $r_iT[:,J_0]$ and the column $T[I,:]s_j$ are even. For $t=b,c,d$ the first deviations coincide:
$$
 f_i(t)=\overline{r_i T[:,t]/2}=\overline{T[t,:]s_i/2}.
$$
Indeed $T_{it}$ and $T_{ti}$ are reciprocal units reducing to one and their difference is divisible by four. Thus
$$
 r_i S s_j\in8O,\qquad r_i S[:,a],\ S[a,:]s_j\in4O .
$$
We have $r_i T[:,a]=T[a,:]s_j=0$ exactly. Define
$$
 V_i=r_i R[:,b]/2,\quad W_i=r_i R[:,a]/4,\qquad
 \binom{X_j}{Y_j}=\frac12 L^{-1}\binom{R[d,:]s_j}{R[a,:]s_j}.
$$
All these quantities are integral. The same estimates give
$$
 \overline V_i=f_i(b),\qquad \overline X_j=\overline Y_j=f_j(d).
$$
For the latter use the first column $(1,1)^{\mathsf T}$ of the reduced inverse of $L$. Interpolation at $L$ yields the exact expression
$$
 D_{ij}:=F_{ij}/4
 =q\left(V_iX_j+2W_iY_j+r_i S s_j/4\right).
$$
In particular $D$ is integral. Because $q^2=5$ and opposite entries are reciprocal,
$$
 D_{ii}=1,\qquad D_{ij}+D_{ji}+4D_{ij}D_{ji}=1\quad(i\ne j).
$$

Write $h=\overline V$ and $k=\overline X$. Then $\overline D=h k^{\mathsf T}$, $h_i k_i=1$ and $h_i/h_j+h_j/h_i=1$ for distinct $i,j$. Thus the three entries of $h$ are distinct scaled cube roots, as are those of $k$, so
$$
 \sum h_i=\sum k_i=0.
$$
Sum the exact expression for $D$ over all nine positions. The sum of $V_i X_j$ belongs to $4O$ because both factor sums are even. That of $2W_iY_j$ belongs to $4O$ since $\overline Y=k$. To handle the remaining term, the reduction of $(r_i S s_j/8)_{ij}$ is of the form
$$
 \lambda f(c) f(b)^{\mathsf T}+\mu f(d) f(c)^{\mathsf T}
$$
by the two possible nonzero positions of $H^{-1}/2$ on reduction. Its total sum vanishes since $f(b)=h$ and $f(d)=k$. Hence $\sum_{i,j}D_{ij}\equiv0\bmod4$. But the three diagonal entries and three unordered off-diagonal sums give $\sum_{i,j}D_{ij}\equiv6\bmod4$. This contradiction proves the lemma.

## 4. Choosing the seven labels

Some regular class $A$ admits representatives $(b,c,d)$ of its three following classes with $w_{bd}=-1/2$ in the balanced gauge. To see this, choose a pair of opposite classes both regular, possible since at most one class fails regularity. Their other two classes serve as $B,D$. Choose any $b,d$ in these classes, then rotate the naming by two steps if necessary to give $w_{bd}<0$.

By regularity $w_{ic}=x\in\{1/2,-1/2\}$ throughout $A$. Center the gauge on $A$, using target offsets $-3/4,-x,3/4$ at $b,c,d$ respectively. This makes the contacts with $A$ units, and Section 2 gives the constant projective residues required by the lemma. The resulting pole weights are
$$
 p=3/2-x,\qquad s=3/2+x,\qquad r=3/2+w_{bd}=1.
$$
In particular $p,s$ are one and two in some order, and $p+s-r=2$.

These gauge offsets only describe the weights. The matrix used for the lemma can be taken over the original unramified field. Dephase precisely at $a\in A$ there, making all incident off-diagonal entries one. Each remaining off-diagonal entry then equals the corresponding directed triangle product, invariant under every gauge, so this gives the same centered and marked matrix as above. The lemma applies and excludes the slope.

## 5. Range of the local test

For any pure quadrangle of slope $\rho>0$, the same argument works if some class contains four labels with internal residue $J$ and constant contact profiles to representatives of the other three classes. Assume the three sets of contacts have constant weight on these four labels and write $x$ for their weight toward the opposite representative. With $y$ the weight from the following representative to the preceding one, the centered integers are $2\rho-x,2\rho+x,2\rho+y$. They are positive. Thus $2\rho-y\ge2$ suffices for exclusion. For $\rho\ge1$ this last inequality is automatic if the opposite weights have absolute value strictly below $\rho$. The remaining issue at larger slopes is to force the requisite internal residue and contact conditions.

## 6. A uniform pivot bound for arbitrary slopes

We use the [third Smith bound](dyadic-height.md) and give the local calculation below.

The following local advance does not presume internal integrality, rank preservation inside a class, or uniform opposite contacts. Consider any pure critical quadrangle with full critical rectangles and no other critical edge. Write $M$ for the largest absolute pole weight over all edges between the two opposite pairs of classes. Thus $M<\rho$. Rotate the classes so that some $b\in B,d\in D$ satisfy $w_{bd}=-M$. Then on the whole preceding class $A$ the following hold.

* All internal entries are units. Their residue has rank one, with a constant neighboring profile after an internal gauge making the internal residue $J$.
* The third Smith valuation of the internal block is at least $2\rho-M$, which is a positive integer.
* If $2\rho-M\ge3$, then $|A|\le4$. If $2\rho-M\ge4$, then $|A|=3$. In particular the latter holds whenever $\rho\ge3$.

Choose any $c\in C$ and let $x_i=w_{ic}$ for $i\in A$. Keep $A,C$ fixed and shift the target offsets on $B,D$ by $-\rho,\rho$ respectively. The contacts of $A$ with $b,d$ then have weight zero. Use the same Schur block $H=T[(b,c),(c,d)]$ as in Section 3. Its three relevant pole weights are $2\rho,2\rho,2\rho-M$ and the four inverse entries have valuations
$$
 \begin{pmatrix} 2\rho&2\rho+M\\4\rho&2\rho\end{pmatrix}.
$$
Each entry of the column at $c$ on $(d,A)$ has weight at most $M$, as does each entry of the row at $c$ on $(b,A)$. The column at $d$ and row at $b$ there have weight zero. Consequently the Schur correction $S$ on this entire bordered block has valuation at least
$$
 l=2\rho-M>\rho .
$$
Here $l$ is integral because it equals the weight of the triangle $a,b,d$ for any $a\in A$. These calculations may use the extended field for the gauges. The contacts meeting $A$ from $b,d$ and the internal entries in $A$ can all be centered over the initial unramified field, since within a critical class potential offsets differ by integers, and the contacts in question then have weight zero. In the correction the offsets at the eliminated indices cancel. One can thus take the bordered block and its Schur correction over the initial field.

Suppose $i,j\in A$ with $T_{ij}$ a pole. In the minor of $R=T-S$ with rows $d,i,j$ and columns $b,i,j$, the coefficient of $R_{ij}$ is a unit. Indeed $R_{db}$ has valuation at least $l$ and $R_{ji}$ is integral, while $R_{di},R_{jb}$ are units. No other entry is a pole. This contradicts rank at most two of $R$. Hence the internal entries are units. Their reduction has rank at most two, therefore one by the reciprocal triangle test. In the gauge with residue $J$ the reduction of $R$ on the bordered block is of the form
$$
 \begin{pmatrix}0&v^{\mathsf T}\\ r&J\end{pmatrix}.
$$
Its rank bound requires $r$ or $v$ constant, as is seen by a three-minor using two unequal values of each. The same profile then works through its entire neighboring class by the critical rank-one property.

The block $T[A,A]$ agrees modulo $2^l$ with an integral matrix of rank at most two. The latter factors integrally through two coordinates by Smith reduction. This proves the claimed lower bound on the third Smith valuation. For completeness, suppose there are at least four labels. Dephasing at one of them internally, elimination at that marker reduces the question to the second Smith valuation of the block $F=qT-1$ on the remaining labels, with the subtraction entrywise. Its diagonal is four and its off-diagonal entries satisfy $F_{ij}+F_{ji}+F_{ij}F_{ji}=4$. It is even and $F/2$ reduces to an alternating matrix. If $l\ge3$, this alternating matrix has rank at most one, so $D=F/4$ is integral and has reduced rank at most one. The diagonal of $D$ is one, forcing rank exactly one. As in Section 3, opposite entries add to one on reduction, so the entries of any rank-one column factor are pairwise distinct and all their ratios are cube roots. There are at most three such entries. Hence $|A|\le4$. If $l\ge4$ and $|A|=4$, the three-by-three matrix $D$ factors through one coordinate modulo four. Its reduction has column and row factors summing to zero, so the total sum is divisible by four. Yet the three diagonal entries and three unordered off-diagonal sums give six modulo four. This excludes $|A|=4$ and proves the assertion.

The bound selects one class by a maximal opposite chord. No claim is made that its other contacts are uniform. Without this uniformity the two-profile argument from Sections 1 and 2 cannot simply be repeated.
