# A rank-two link at a dyadic pole of denominator three

Let $v(2)=1$ on a discrete valuation field of mixed characteristic $(0,2)$ with uniformizer $2$. Suppose $T$ has sixteen labels, rank at most four, diagonal $q$, $q^2=5$, and opposite off-diagonal products one. Assume a pole and write the maximal cycle mean as $\rho=d/3$ where $d$ is a positive integer prime to three. Use a strict critical gauge, so the extremal arcs and only those arcs occur on cycles attaining the mean. All arguments below concern the single cyclic component and allow arbitrary lower-order labels outside it.

Every extremal cycle has length divisible by three, since its original cycle weight is integral. A shortest cycle has length at most four by the monomial pivot argument. Thus there is a directed triangle. Paths from one fixed vertex give well-defined lengths modulo three, and every extremal arc goes through the three classes cyclically. The ranks of the three rectangular leading blocks add to at most four. Here we consider the case of total rank four and name the rank-two block $A\to B$. The other two blocks $B\to C\to A$ are full of rank one since they have no zero row or column.

**Theorem.** No such leading rank-four matrix occurs. Eliminating the rank-two rectangle leaves a rank-two interpolant. At a single mark in the opposite class its first two divided blocks distinguish two cases. A varying profile contradicts the two-profile theorem, and a constant one gives a contradiction modulo sixteen.

## Integer gauge and the rank-two remainder

In the strict gauge any two potential offsets within a class differ by an integer, by following an extremal path and using the path length modulo three. Change the gauge by classes to make all links $B\to C$ and $C\to A$ units, leaving the full extremal weight $d$ on $A\to B$. All resulting weights on these classes are integers, so this normalization is possible in the original valuation field. All $A\to B$ weights belong to $(\rho,d]$ and the weight is exactly $d$ at the nonzero positions of the rank-two matrix
$$
 M=2^d T[A,B]\bmod 2 .
$$
Indeed, the balanced weights before moving by $2\rho$ were at least $-\rho$, with equality impossible because there is no extremal reverse link. Internal weights have absolute value strictly less than $\rho$. For $d=1$ all internal blocks are integral.

Choose two rows $I\subset A$ and two columns $J\subset B$ giving a nonzero minor of $M$. Write $H=T[I,J]$, $H^{-1}=2^d W$ with $W$ integral invertible, and
$$
 R=T-T[:,J]H^{-1}T[I,:].
$$
Then $\operatorname{rank}R\le2$. Pick $a\in I$ such that $T[I,a]$ is integral and $b\in J$ such that $T[b,J]$ is integral. This is possible separately by reciprocity in each pair. The correction on rows $\{b\}\cup C$ and columns $\{a\}\cup C$ is divisible by $2^d$. Thus $R_{ba}$ is even, while $R_{bi}$ and $R_{ia}$ are units for all $i\in C$.

If $T_{ij}$ is a pole for $i,j\in C$, then $R_{ij}$ is a pole of that same order, $R_{ji}$ is even and the diagonals $R_{ii},R_{jj}$ are units. In the minor with rows $b,i,j$ and columns $a,i,j$ only $R_{bi}R_{ij}R_{ja}$ has negative valuation. This contradicts rank at most two. Hence the internal entries of $C$ are units.

The residue $T[C,C]\bmod2$ has rank at most two. A reciprocal array of diagonal one in characteristic two has rank one or at least three, since a triangle of product $t\ne1$ has determinant $t+t^{-1}\ne0$ and all triangles of product one allow an all-ones gauge. Make this block all ones on reduction. Now
$$
 \overline R[\{b\}\cup C,\{a\}\cup C]
 =\begin{pmatrix}0&l^\mathsf T\\ r&\mathbf1\mathbf1^\mathsf T\end{pmatrix}.
$$
If both $l,r$ vary, two unequal values of each give a nonzero three-minor. Up to transposition with interchange of $A,B$ we may take $l$ constant. By the rank-one links we can scale $A,B$ so that
$$
 T_{bi}\equiv T_{ib}\equiv1,\qquad T_{ia}\equiv\chi_i,\qquad T_{ai}\equiv\chi_i^{-1}\pmod2
$$
for **every** $b\in B$, $a\in A$ and $i\in C$. We allow $\chi$ constant provisionally. The first and divided second moments in [the moment argument](dyadic-slopes.md#exact-and-divided-moments) give
$$
 \sum_{i\in C}\chi_i=e_2(\chi)=0
$$
by using intermediates on a path $B\to C\to A$ in the strict gauge. In particular $|C|\ge3$.

## Dividing at a mark

Fix any $c\in C$, rescale the $A$ links to set $\chi_c=1$, and mark it internally so $T_{ic}=T_{ci}=1$ for $i\in C'=C\setminus\{c\}$. This preserves the residue profiles. Put $U_i=\chi_i+\chi_c$, $V_i=\chi_i^{-1}+\chi_c^{-1}$ and define rows and columns
$$
 r_i=e_i^\mathsf T-q^{-1}e_c^\mathsf T,\qquad s_j=r_j^\mathsf T .
$$
Then $F_{ij}=q r_iTs_j=qT_{ij}-1$ on $C'$. Thus $F$ is even with diagonal four and $F_{ij}+F_{ji}+F_{ij}F_{ji}=4$ off the diagonal. In particular $F/2\bmod2$ is alternating.

Using the same pivot $H$, we have $r_iT[:,J]\equiv0\bmod2$ and $T[I,:]s_j\equiv V_j\mathbf1\bmod2$. Consequently
$$
 r_i(T-R)s_j\in 2^{d+1}O,\qquad r_i R[:,c]\in2^{d+1}O,\qquad r_iR[:,a]\equiv U_i\bmod2.
$$
Here $r_iT[:,c]=0$ exactly. For any admissible $b$ as above the matrix $L=R[(b,c),(a,c)]$ is a unit pivot of $R$ with reduction $\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$. Write
$$
 \binom{x_j}{y_j}=L^{-1}R[(b,c),:]s_j .
$$
Both entries are even since the input column is even. The rank bound gives
$$
 r_iRs_j=(r_iR[:,a])x_j+(r_iR[:,c])y_j.
$$
Thus $F/2\bmod2=U\,\overline{(x/2)}^\mathsf T$. Its alternating rank is at most one, so $F$ is divisible by four.

Suppose first $U\ne0$. Then $x$ is divisible by four. The matrix $D=F/4\bmod2$ has diagonal one and
$$
 D+D^\mathsf T=I+J.
$$
For $d\ge2$ interpolation already gives $D=U z^\mathsf T$. For $d=1$ the correction from $T-R$ gives
$$
 D=U z^\mathsf T+wV^\mathsf T,\qquad
 w_i=\overline{(r_iT[:,J]/2)}\,\overline W\,\mathbf1 .
$$
In either case $D_{ii}=1$ forces $U_i\ne0$, since $U_i=0$ would also give $V_i=0$. Thus the value $\chi_c$ occurs only once.

## The constant branch

Suppose $U=0$, so $V=0$. The displayed formulas give $r_iR[:,a]$ and $x_j$ both even, while $r_i(T-R)s_j$ is in $2^{d+2}O$. Hence $D=F/4\bmod2$ has rank at most one. Since its diagonal is one, its entries are unit ratios. For each distinct pair the two ratios sum to one by the reciprocal identity for $F$. Thus the column factor has at most three entries, all distinct and all scaled cube roots. As the constant profile has length divisible by four, $|C|=4$. The sums of the three entries on each side of the rank-one factorization of $D$ are zero.

The integral matrix $F/4$ on the three positions has diagonal one and each opposite off-diagonal pair has sum congruent to one modulo four. Thus its entries sum to six modulo four. On the other hand the term $q(r_i R[:,a]/2)(x_j/2)$ has total sum divisible by four since both factor sums are even. For $d\ge2$ the other two terms are zero modulo four after division by four, already a contradiction.

For $d=1$ the four relevant labels in $I,J$ have integral internal contacts. Both choices of $a\in I$ and $b\in J$ are admissible. Put
$$
 h_i=\overline{r_i R[:,a]/2},\qquad k_j=\overline{x_j/2}.
$$
The first vector is also the reduction of $r_iT[:,a]/2$. The second is the reduction of $T[b,:]s_j/2$, because the correction has valuation at least two, $T[c,:]s_j=0$, and the first row of the inverse pivot reduces to $(1,1)$. The same calculation gives $\overline{y_j/2}=k_j$. For every choice of $a,b$ these vectors have product $h k^{\mathsf T}=D$. Hence their sums vanish for every such choice.

The term $q(r_iR[:,c])y_j/4$ therefore has total sum divisible by four since $r_iR[:,c]$ is divisible by four and $\sum y_j$ is too. By reciprocity the reductions of $r_iT[:,b]/2$ and $T[b,:]s_i/2$ agree, as do the analogous expressions for $a$. The correction
$$
 r_i(T-R)s_j/8=(r_iT[:,J]/2) W (T[I,:]s_j/2)
$$
thus has total sum zero on reduction. These three terms account for all of $F/4$, contradicting the sum six modulo four.

## Contacts from all outside labels

Here $\chi$ is nonconstant and $|C|\ge3$. The following consequence uses the full matrix without discarding lower-order labels. For each exterior label $x$ away from the three classes, the entries $T_{ix}$ with $i\in C$ have a common valuation. Up to their common scale their reduced profile is either the constant vector or $\chi$.

Indeed assign an offset at $x$ so the balanced weights in the centered gauge satisfy
$$
 0<w_{Ax}<2\rho,\qquad -2\rho<w_{Bx}<0,\qquad -\rho<w_{Cx}<\rho.
$$
Fractional offsets are only bookkeeping. In $R[C,x]$ the correction term has valuation strictly larger than $\rho$, as does the analogous correction in $R[x,C]$. The two columns $R[C,a],R[C,c]$ reduce to $\chi,\mathbf1$. Thus the leading coefficient vector of $T[C,x]$ is in their span, because $R$ has rank two and these columns remain independent on reduction. However the two rows $R[b,C],R[c,C]$ are equal on reduction. To control the reciprocal profile, use the exact pivot formula
$$
 R[x,C]=(R_{xa},R_{xc})L^{-1}R[(b,c),C].
$$
In this formula $v(R_{xa})>0$ and $R_{xc}=T_{xc}$ up to a term of valuation $>\rho$. In fact $v(R_{xa})>0$ follows from $w_{xa}<0$, $w_{xB}<2\rho$ and boundedness of $T[I,a]$. If $T_{xc}$ has nonpositive valuation the leading row is consequently constant and nonzero. If $T_{cx}$ has negative valuation the corresponding column formula applies instead. Namely $v(R_{bx})>0$ and $R_{cx}=T_{cx}$ up to a term of valuation $>\rho$. As $L$ reduces to $\left(\begin{smallmatrix}0&1\\\chi_c&1\end{smallmatrix}\right)$, its inverse then makes the leading column proportional to $\chi$. In either case all coordinates are nonzero after the common scaling. This proves the assertion (the pivot notation in the preceding sections used $\chi_c=1$, obtained by rescaling the links to $A$ for each mark).

## Exclusion of the rank-two rectangle

All columns have uniform valuation on $C$. Dephase at $c$ over the original field as in the [gauge argument](dyadic-slopes.md#exact-and-divided-moments). The internal reduction on $C$ is $J$ and the two projective profiles are the all-ones vector and $\chi$. By [the two-profile obstruction](dyadic-edges.md#direct-obstruction-for-two-profiles-on-a-common-block), $\chi$ takes exactly two different values. Since $\chi_c$ occurs only once, their nonzero sum with multiplicities cannot vanish in characteristic two. This contradiction proves the theorem.
