# Descent from a rank-two Frobenius difference in any gauge

Work over the algebraic closure of $\mathbb F_3$, and call elements of $\mathbb F_{81}$ rational. Write $\sigma$ for the 81st power. Let $G$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$.

**Theorem.** A diagonal conjugate of $G$ is rational if and only if in some diagonal gauge
$$
 \operatorname{rank}(G^\sigma-G)\le2 .
$$
Here the power is entrywise. In particular, if this rank bound holds after dephasing a single row to ones, the dephased array itself is rational.

A rational gauge gives rank zero. Conversely, if $G^\sigma$ and $G$ are diagonally similar, their dephasings at any one label agree, proving the assertion. This distinction matters because one nonrational rescaling of a label of a rational array can give a difference supported on a row and a column, of rank two.

The proof uses the [frame and incidence identities](incidence.md) and [three-row descent](rational-rows.md). In particular $G^2=G$. For two rank factorizations $G_{ij}=x_i y_j$ and $G^\sigma_{ij}=x'_i y'_j$, the map taking the ordered basis $P_i=y_i x_i$ to $P'_i=y'_i x'_i$ is a trace isometry of determinant one. Indeed the matrix of the dyad basis has determinant in $\mathbb F_9^*$ by the trace Gram, and changing the four-dimensional factorization acts by conjugation, also of determinant one. The corresponding change on the sixteen coordinate functions of the dyads has the same determinant and preserves the ordinary sum pairing by the tensor identity
$$
 \sum_i (P_i)^a_b(P_i)^c_d=-\delta^a_b\delta^c_d-\delta^a_d\delta^c_b. \tag{1}
$$

## 1. Comparing the two projections

For idempotents $G,G'$ the kernel of their difference is the direct sum of the common image and the common kernel. Indeed subtract their common value on a kernel vector to obtain a vector killed by both. For $G'=G^\sigma$ it follows that
$$
 \operatorname{rank}(G'-G)=(4-\dim U)+(4-\dim V),
$$
where $U,V$ are the intersections of the column spaces and of the row spaces respectively. If one summand vanishes and the rank of the difference is at most two, [the one-sided argument](pure-side.md) gives equality. A rank-one difference is also excluded directly by its zero diagonal and symmetric zero pattern. It remains to obtain a rational gauge in the case of two three-dimensional intersections.

Their natural pairing has rank two or three, since each is a hyperplane in a pair of perfectly paired four-spaces. Choose dual bases for a nondegenerate part of this pairing and extend them to dual bases of the full spaces for each matrix separately. This indeed factors the two matrices since an idempotent is determined by its image and kernel.

## 2. A degenerate common pairing

Here the factorizations have the form
$$
 x_i=(a_i,t_i,f_i),\quad y_i=(b_i,e_i,d_i)^\mathsf T,\qquad
 x'_i=(a_i,t'_i,f_i),\quad y'_i=(b_i,e_i,d'_i)^\mathsf T.
$$
The first two coordinates use the common dual pair. The two radical functions $f,e$ are the respective third directions in the intersections, completed by $d,t$ or $d',t'$. The set $A$ of labels where $e=f=0$ has size at most three: a fourth would form a principal block of rank at most two, excluded in the [five-label argument](incidence.md#five-labels-cannot-be-planar-on-both-sides). For each remaining label there is a scalar $h_i$ with
$$
 t'_i-t_i=f_i h_i,\qquad d'_i-d_i=-e_i h_i
$$
by the diagonal. Thus $G'_{ij}-G_{ij}=f_i e_j(h_i-h_j)$ on the remaining labels. A one-sided zero forces all these $h_i$ to agree by the opposite products, since each of $e,f$ has at most six zeros and we can compare every one-sided zero to every label with neither coordinate zero.

If both factors are nonzero outside $A$, the singular-block argument of [three-row descent](rational-rows.md#singular-principal-triple) applies with primes in place of $\sigma$. In detail, use the determinant-one isometry of coordinate functions in (1). It fixes $1,b a,e a,f b,e f$, a ten-space whose radical is the five-space spanned by $e a,f b,e f$. It fixes $D=te-fd$ modulo this radical since $D$ represents the one-dimensional nondegenerate quotient of the orthogonal complement. Thus $S=et'-fd$ is congruent to $D$ modulo this radical. Indeed $D^\prime-D=2(S-D)$ also on $A$, where all three functions vanish. As in that argument, $z_i=(e_i a_i,f_i b_i,e_i f_i,S_i)$ span six dimensions, their tensor-square sum equals the tensor square of the last coordinate vector, and their distinct $h$-classes are symplectically orthogonal. Their direct sum therefore has the last coordinate vector in one class, which must be the only class since every exterior $e_i f_i$ is nonzero.

Subtract the common value of $h_i$ by the shear of the primed factors. Then $G,G'$ have identical factors outside $A$. In particular their dyads agree there. On $A$ the spans of the primed and original dyads agree by subtraction in (1), since the contraction image of a sum of independent tensor squares is the span. For $k\le4$ a linear combination of $k$ original dyads with all coefficients nonzero has rank at least $2\min(k,3)-k$ by triple independence and the product rank inequality. Thus the only rank-one lines on this span are the original ones. Trace one identifies the scales, so the remaining dyads are permuted, and the permutation is even. For any distinct $i,j\in A$ with equal projected dyads $b_i a_i=b_j a_j$, we would have $(a_i b_j)(a_j b_i)=1$ by the diagonal. This contradicts reciprocity, since $e=f=0$ on $A$. The permutation therefore fixes every dyad, so the two arrays are diagonally similar.

## 3. A nondegenerate common pairing

Write $x_i=(a_i,t_i)$, $y_i=(b_i,d_i)^\mathsf T$ using the common three-dimensional dual pair, and likewise with primes on the last coordinates. Let $Z_i=b_i a_i$, $p_i=t_i d_i=t'_i d'_i$.

Since $G'-G=t'd'-td$ has rank two, both pairs $t,t'$ and $d,d'$ are independent. If $(t_i,t'_i)=(0,0)$ then row $i$ of the difference vanishes. By reciprocity so does its column, giving $d_i=d'_i=0$. The converse follows the same way. Call this set of labels $A$. It has size at most four by simultaneous planarity. On the other labels $B$ there is a nonzero $\rho_i$ with
$$
 (d_i,d'_i)=\rho_i(t'_i,t_i).
$$
At most one label has $a_i=b_i=0$, since the original rows are pairwise independent. Such a label has a fixed dyad supported on the last coordinate. Omit it when forming classes, but include it in counts of exceptions below. We group the other labels in $B$ by $[t_i:t'_i]$ in the projective line, allowing zero or infinite ratios.

The dyad isometry fixes the ten-space of block diagonal matrices pointwise. Indeed both diagonal blocks of the dyads agree, which by the trace pairing fixes the test matrices supported on those blocks. Thus there is an isometry $T$ of determinant one on the off-diagonal six-space, with pairing matrix $J$ interchanging the two three-blocks, taking
$$
 w_i=(d_i a_i,t_i b_i)\ \longmapsto\ (d'_i a_i,t'_i b_i).
$$
By (1),
$$
 \sum_{i\in B}w_i=0,\qquad \sum_{i\in B} w_i w_i^\mathsf T=-J,\qquad
 \sum_{i\in B} t_i t'_i \rho_i b_i a_i=-I_3.
$$
In particular the $w_i$ span. Now let $R$ be spanned by $z_i=(\rho_i a_i,b_i)$ for $i\in B$. The distinct classes are orthogonal for the alternating form $\omega((u,v),(l,b))=u b-l v$. Indeed the difference of the two symmetric pairings on $w_i,w_j$ and their images is
$$
 (t'_i t_j-t_i t'_j)(\rho_i a_i b_j-\rho_j a_j b_i).
$$
If $(l,b),(l',b')$ are in $R^{\perp_\omega}$, then $\rho_i a_i b=l b_i$. Hence $-l'b=\sum_i t_i t'_i(l'b_i)(l b_i)$ is symmetric in the two vectors. Thus $R^{\perp_\omega}$ is isotropic and $\dim R\ge3$.

Choose $c\ne0$ such that $t'_i+c t_i\ne0$ for every $i\in B$, possible over the algebraic closure. With block coordinates $(u,v)$ form
$$
 S(u,v)=\big(u+c(T(u,v))_1,\ (T(u,v))_2+c v\big).
$$
It sends $w_i$ to $(t'_i+c t_i)z_i$, so its image is $R$. Its kernel consists of the $(-1)$-eigenvectors of the determinant-one isometry $D=\operatorname{diag}(c I,c^{-1}I)T$. The dimension of this eigenspace is even. To see it, on the orthogonal sum with pairing $J\oplus(-J)$, the graphs of $D$ and $-I$ are maximal isotropic six-spaces, carried to each other by the isometry $(u,v)\mapsto(u,-Dv)$ of determinant one. In general two maximal isotropic $m$-spaces with intersection of dimension $k$ can be carried to each other only by an isometry of determinant $(-1)^{m-k}$. In split coordinates a stabilizer has determinant one by its triangular blocks. Using it to align the intersection and remove a skew graph as in [three-row descent](rational-rows.md#nonsingular-principal-triple) leaves precisely $m-k$ hyperbolic axis swaps. This proves $\dim R=4$ or $6$.

If $\dim R=4$, the radical has dimension two, and only one class has nonzero image in the symplectic quotient. All other classes have both three-block projections spanning at most two dimensions, so at most four labels altogether by simultaneous planarity, even including the omitted label with zero projections. Indeed adjoining the last coordinate increases each projected dimension by at most one.

If $\dim R=6$, the class spans form a direct sum of nondegenerate even-dimensional spaces, as do the spans of the $w_i$ under the invertible change $S$. The latter are mutually $J$-orthogonal since the inverse metric is a sum of tensors internal to the summands. Within each such class the $w_i$ sum to zero. Consequently each has at least three labels and the two projections of its $z_i$ span at least two dimensions each by triple independence. For any two classes there are $i,j$ across them with $a_i b_j\ne0$. Combining the two orthogonalities gives $t'_i t_j+t_i t'_j=0$. Hence if there is more than one class, there are just two classes with finite nonzero opposite ratios. One has dimension two and contains at most four labels even counting a possible zero projection, by simultaneous planarity. If there is a single nonzero class, only the possible zero projection needs to be set aside.

In either case, outside at most four exceptions one ratio is common on $B$. It is finite and nonzero since each of $t,t'$ vanishes at most six times. Rescale the last primed coordinate reciprocally to make this ratio one. The factors then agree off the exceptional set, including on $A$. Every exceptional label with nonzero projected pair has a changed dyad, since both last coordinates change and at least one of the two off-diagonal blocks detects the change.

## 4. Rational coordinates for the exceptional pairs

As in Section 2, the exceptional dyads are permuted evenly. A moved label cannot have $a_i=0$ since any matching row would then have to be on the unique last axis, and likewise for $b_i=0$. On a nontrivial cycle the nonzero projected blocks $b_i a_i$ therefore agree. Three such labels would have proportional projected rows and violate triple independence. Thus if the permutation is nontrivial, it consists of two exchanges on all four exceptions. This also excludes the omitted pure last-axis dyad, which would have been fixed. If the permutation is trivial the arrays are diagonally similar and we are done.

All factors outside the two exchanges agree. Their common principal block is rational of rank four by incidence, so by one simultaneous basis change in the two arrays we can make those common factors rational. Testing on them now gives $x'_i=x_i^\sigma$ and $y'_i=y_i^\sigma$ for all indices.

To recover the splitting over the rational field, consider each exchange $P_i^\sigma=P_j$, $P_j^\sigma=P_i$. The difference $P_i-P_j$ is negated by $\sigma$, hence has rational column and row spaces. In the original splitting these two planes are spanned respectively by the last column axis and $b_i$, and by the last row axis and $a_i$. Indeed the diagonal blocks cancel, and both off-diagonal differences are nonzero because the difference has rank two by pair independence. The projected columns for the two pairs are independent by triple independence, as are the projected rows. Intersecting the two column planes and the two row planes respectively therefore gives rational last axes. These axes pair nontrivially. Choose a rational basis respecting the splitting, using the kernel of the last row for the first three columns. This changes neither the agreement of projected factors nor the ratios of the last coordinates.

Consequently $a_i,b_i$ are rational. Within each exchanged pair we can use reciprocal rational rescalings to make the two projected rows equal and hence also the two projected columns. Now $\sigma$ exchanges the individual row and column factors, since the nonzero projections fix their scales. The last coordinates of a moved label are both nonzero, since otherwise the respective difference would vanish. The labels of $A$ give complete rational rows and columns. For every other label outside the exchanges, the last coordinates are also nonzero by agreement of the factors and the definition of $A$.

Number the pairs $1,2$ and use one label from each. Set
$$
 Z_{ij}=a_i b_j,\quad z_i=Z_{ii}=1-p_i,\quad r_i=t'_i/t_i,\quad
 W_i=1+p_i z_i,\quad c_i=p_i/(t_i t'_i).
$$
These are scalar entries, distinct from the matrices $Z_i$ above. The two-pair calculation of [three-row descent](rational-rows.md#two-exceptional-pairs) now gives
$$
 z_i\ne0,\quad r_i^\sigma=1/r_i,\quad
 r_i+1/r_i=2+1/(p_i z_i),\qquad c_1 Z_{12}+c_2 Z_{21}=0.
$$
Indeed the first equations follow by internal reciprocity, the last by trace orthogonality of the differences. In dimension four for $R$ the exceptions are in the radical, giving $c_1 Z_{12}-c_2 Z_{21}=0$ as $\rho_i=c_i$. Thus $Z_{12}=Z_{21}=0$, $p_1p_2=-1$ and $W_2=-W_1/p_1^2$. The discriminant for $r_i$ is $W_i/(p_i z_i)^2$, so both $W_i$ are nonsquares or both ratios are $-1$. In dimension six the two ratios are $-1$ already.

If both ratios are $-1$, then $p_i^2-p_i-1=0$. Averaging reciprocity between the pairs over both signs gives $Z_{12}Z_{21}+p_1p_2=-1$. If $p_1\ne p_2$, once again $Z_{12}=Z_{21}=0$ by trace orthogonality. For the case $p_1=p_2=p$ only, rescale both members of each pair together over the algebraic closure so their last row coordinates are $\pm1$ and last column coordinates $\pm p$. Reciprocity with each ordinary label $h\in B$ outside the pairs gives
$$
 p t_h Z_{ih}+d_h Z_{hi}=0,\qquad Z_{ih}Z_{hi}+p p_h=-1.
$$
Thus $Z_{1h}=\pm Z_{2h}$ and $Z_{h1}=\pm Z_{h2}$ with the same sign. The projected rows of the two pairs are independent by triple independence, and likewise their projected columns. Hence each sign group is planar on both sides and has at most four labels. This forces $|A|\ge4$ and gives rationality in this gauge by three-row descent.

## 5. A pivot among the ordinary labels

In the two remaining cases $p_2=-1/p_1$ and $Z_{12}=Z_{21}=0$. Both $W_i$ are nonsquares, or both are zero. Rescale the rows of each pair together by a nonzero rational scalar and their columns reciprocally. For nonsquares we can impose $t_i+t'_i=1$, since the sum is rational and nonzero. The ratio equation then gives $c_i=W_i/z_i$. For opposite ratios take $\tau^2$ equal to a fixed nonsquare in the rational field. As $t_i^\sigma=-t_i$, the ratio $t_i/\tau$ is rational, and we can impose $t_i=\tau$, giving $c_i=-p_i/\tau^2$. Choose the first two axes along the resulting $b_i$, and the third in the common kernel of the two projected rows. Thus $b_i=e_i$ and $a_i=z_i e_i^\mathsf T$ for each pair.

For an ordinary label $h\in B$ outside the exchanges, normalize $t_h=1$, $d_h=q\in\mathbb F_{81}^*$. Put $X_i=Z_{ih}$ and $Y_i=Z_{hi}$. The two equations against pair $i$ are
$$
 1+p_i q+X_i Y_i+t_i qY_i+d_i X_i=0
$$
and its primed version. Subtract them, using $d_i-d_i'=-c_i(t_i-t'_i)$, and substitute back to get
$$
 qY_i=c_i X_i,\qquad 1+p_i q+X_iY_i+\epsilon qY_i=0,
$$
where $\epsilon=1$ for nonsquares and is zero for opposite ratios. There are at most two choices per pair for each $q$. The row and column of $h$ now have the form
$$
 (Y_1,Y_2,U,1),\qquad (X_1/z_1,X_2/z_2,V,q)^\mathsf T,\qquad
 UV=R=1-q-\sum_i X_iY_i/z_i.
$$

There are at least eight ordinary labels, since $|A|\le4$. At most two have $U=0$, since the four exchanged rows already have third coordinate zero and any seven rows span. The same bound holds for $V=0$. Choose an ordinary pivot with $R_0\ne0$ and scale the third axis to make $V_0=1$, $U_0=R_0$. Write $\alpha=\sum_i Y_i X_{i,0}/z_i+q_0$ and $\beta=\sum_i Y_{i,0} X_i/z_i+q$. Any further ordinary label satisfies
$$
 w=\alpha+U\ne0,\qquad \beta+R_0 V=-1/w .
$$
Thus the 80 possible $w$ give every candidate, retaining only those satisfying $UV=R$.

The [finite check](../checks/single_defect.py) takes every unordered pair $\{p_1,-1/p_1\}$ satisfying the branch conditions, and every admissible pivot. It joins two further candidates when their opposite products are $-1$. Any seven other ordinary labels form a clique and survive repeated deletion of vertices of degree below six. The counts are

| Branch | Pivots over all pairs | Total vertices | Largest graph | Largest remaining graph |
| --- | ---: | ---: | ---: | ---: |
| Nonsquare | 1592 | 127156 | 161 | 0 |
| Opposite ratios | 80 | 5760 | 80 | 0 |

Neither exceptional branch survives. This proves descent. The [Lean lemmas](../lean/Sic4/FrobeniusDefect.lean) cover the class pairing, the opposite ratio implication, the two scalar constraints and uniqueness for a fixed pivot product. The geometric reductions and finite check are separate.
