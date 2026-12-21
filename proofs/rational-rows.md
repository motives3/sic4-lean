# Three rational rows force the whole array over the same field of 81 elements

Let $G_{ij}=x_i y_j$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Here $x_i$ are rows and $y_i$ columns. In this note *rational* means defined over $\mathbb F_{81}$, and $\sigma$ is the 81st power.

**Theorem.** If three complete rows are rational in the same diagonal gauge, every entry in that gauge is rational. The principal block on the three indices may be singular.

We use the [frame and incidence identities](incidence.md). In particular $P_i=y_i x_i$ form a basis, $\sum P_i=I$, and
$$
 \sum_i (P_i)^a_b(P_i)^c_d=-\delta^a_b\delta^c_d-\delta^a_d\delta^c_b .
 \tag{1}
$$
The linear map taking the ordered basis $P_i$ to $P_i^\sigma$ preserves trace products and has determinant one. Indeed the square of the basis determinant in matrix units belongs to $\mathbb F_3^*$ by the trace Gram, so that determinant belongs to $\mathbb F_9^*$ and is fixed. The same argument applies to the coordinate functions of the dyads as a basis of the functions on labels, with their ordinary dot product. The three columns corresponding to the rational rows are rational by reciprocity.

## Singular principal triple

Use the first two anchor columns as the first two basis vectors. Their principal minor is invertible. Subtract their combination from the third column to get the fourth basis vector, killed by the first two rows and hence also by the third. Complete the basis with a third vector on which the three anchor rows take values $0,0,1$. This uses independence of triples. Write
$$
 x_i=(a_i,t_i,f_i),\qquad y_i=(b_i,e_i,d_i)^\mathsf T
$$
with a two-dimensional first block. The variables $a,b,e,f$ are rational by construction, and $e=f=0$ on the anchors, where $t,d$ are rational too. No further label has $e=f=0$, since four such labels would give a principal block of rank at most two, excluded in the [five-label argument](incidence.md#five-labels-cannot-be-planar-on-both-sides).

On each exterior label the diagonal gives
$$
 t_i^\sigma-t_i=f_i h_i,\qquad d_i^\sigma-d_i=-e_i h_i
$$
for a unique $h_i$. Then $G_{ij}^\sigma-G_{ij}=f_i e_j(h_i-h_j)$. If one of $f_i,e_i$ vanishes, reciprocity against labels with both factors nonzero gives equality of all $h_i$. Such labels exist since either coordinate can vanish on at most six labels. Suppose henceforth that both factors are nonzero off the anchors. Extend $h$ by zero on the anchors.

In the space of functions on labels put $U=e a,\ V=f b,\ W=e f$ and let $N$ be the span of their five coordinates. The ten independent functions $1,b a,U,V,W$ span a space $L$ with radical $N$. Indeed the five coordinates of $N$ annihilate all ten by (1). After projecting off the constant, the four two-by-two entries have pairing $-\operatorname{tr}(XY)+\operatorname{tr}(X)\operatorname{tr}(Y)$, which is nonsingular. Independence also follows by writing the constant as the sum of the four diagonal coordinates.

The isometry of coordinate functions fixes $L$ pointwise. It acts trivially on the quotient by $L+L^\perp=N^\perp$ by duality, hence also on the line $L^\perp/N$ by determinant one. By (1), $D=te-fd$ lies in $L^\perp$ and has norm one. Thus $D^\sigma-D=2Wh\in N$. Set $S=e t^\sigma-fd=D+Wh$. The six coordinates of $z_i=(U_i,V_i,W_i,S_i)$ are independent, zero on the anchors, and
$$
 \sum_i z_i z_i^\mathsf T=l l^\mathsf T,\qquad l=(0,0,0,0,0,1)^\mathsf T.
$$
Distinct $h$-classes are orthogonal under the nonsingular alternating form
$$
 \omega(z_i,z_j)=U_i V_j-U_j V_i+S_iW_j-W_i S_j.
$$
Indeed $G_{ij}/(f_i e_j)$ and the reverse value have fixed product. Their changes under $\sigma$ are nonzero and opposite, so the two values are exchanged. Clearing the denominators gives the displayed orthogonality.

The class spans are a direct sum of nondegenerate spaces since they span the whole six-space and are mutually orthogonal. The rank-one tensor identity forces $l$ into just one summand, since two nonzero components would yield a nonzero cross term. But $\omega(z_i,l)=-W_i\ne0$ on every exterior label. There is only one class, which proves rationality.

## Nonsingular principal triple

Take the three anchor columns as the first three basis vectors and complete with a vector killed by their rows. Write $x_i=(a_i,t_i)$, $y_i=(b_i,d_i)^\mathsf T$. The first blocks are rational, as is $p_i=t_i d_i=1-a_i b_i$. If $t_i=0,\ d_i\ne0$, its entire row is rational, hence all $t_jd_i$ are rational. After fixing $d_i$ as scale all $t_j$ are rational. For $t_j\ne0$ recover $d_j$ by $p_j$ and for $t_j=0$ by reciprocity against a nonzero $t$. The reverse case is dual.

Thus we may assume that $t_i,d_i$ vanish together on $A$ and are both nonzero on $B$, with $3\le |A|\le4$ by incidence. Set
$$
 Z_i=b_i a_i,\quad U_i=d_i a_i,\quad V_i=t_i b_i,\quad w_i=(U_i,V_i),\quad
 \lambda_i=t_i^\sigma/t_i,\quad w'_i=(U_i,\lambda_i V_i)
$$
on $B$, extending $w,w'$ by zero on $A$. With $J$ the matrix exchanging the two three-blocks, (1) gives
$$
 \sum w_i=0,\qquad \sum w_i w_i^\mathsf T=-J,\qquad
 \sum V_i U_i=-I_3.
$$
The dyad isometry fixes the block diagonal ten-space pointwise, because the two diagonal blocks of every dyad are fixed. Its restriction $T$ to the off-diagonal six-space preserves $J$, has determinant one, and maps $w_i$ to $(\lambda_i^{-1}U_i,\lambda_i V_i)$.

Let $R$ be the span of the $w'_i$. The subspaces corresponding to distinct values of $\lambda$ are orthogonal under the alternating form $\omega((u,v),(l,b))=u b-l v$. Indeed preservation of $J$ gives $\lambda_j U_i V_j=\lambda_i U_j V_i$ for distinct classes. Also $R^{\perp_\omega}$ is isotropic. Its members satisfy $U_i b=\lambda_i l V_i$, so for two such vectors
$$
 -l' b=\sum_i(U_i b)(l' V_i)=\sum_{i\in B}\lambda_i(l V_i)(l' V_i),
$$
symmetric in the vectors. Thus $\dim R\ge3$.

The codimension of $R$ is even. The $w_i$ span, and the map to $w'_i$ is $(u,v)\mapsto(u,T_{21}u+T_{22}v)$. Its nullity $k$ equals the intersection dimension of $T(0\oplus V_3)$ with the first coordinate three-space, where $V_3$ denotes the second three-space over the ground field. To see the parity, a $J$-isometry stabilizing the first three-space has determinant one by its triangular blocks. Such maps put the intersection on the first $k$ axes, and the second projection on the complementary axes. Modulo the intersection, the remaining vectors are the graph of a skew map, removable by a triangular isometry. The resulting space is obtained from the second three-space by $k$ coordinate swaps. Its stabilizer before the swaps also has determinant one. Thus $\det T=(-1)^k$.

If $\dim R=4$, its radical has dimension two. In the symplectic quotient just one class has nonzero image. The other classes altogether project on both sides to dimension at most two, so their full rows and columns are each planar. There are at most four such labels.

If $\dim R=6$, the class spans are a direct sum of nondegenerate even-dimensional spaces. The same direct sum holds for the $w_i$, since the map to the $w'_i$ is invertible. These summands are mutually $J$-orthogonal since the inverse metric is a sum of tensors internal to the summands. Within each class $\sum w_i=0$, so it has at least three labels. Its two projections have dimension at least two by triple independence. For two distinct classes there is therefore some nonzero $U_i V_j$ across them. Combining $U_i V_j+U_j V_i=0$ with the alternating orthogonality gives $\lambda_j=-\lambda_i$. There are at most two classes. If there are two, one has dimension two and hence at most four labels by simultaneous planarity.

In both cases make the common value on all but at most four labels equal to one by rescaling the last basis vector, using an 80th root. The remaining argument rules out exceptions.

## Two exceptional pairs

On the exceptional positions $\sum P_i\otimes P_i$ is fixed by $\sigma$ by subtraction from (1). Its contraction image is the dyad span on these positions. A combination of $k$ dyads with all coefficients nonzero has rank at least $2\min(k,3)-k$ for $k\le4$ by triple independence and the product rank inequality. Thus the only rank-one lines in the span are the original ones. Frobenius permutes them and trace one fixes the scale. The permutation is even by the basis determinant. A cycle has length at most two since the projected blocks $Z_i$ agree along it, so three full rows would be dependent. As all exceptional labels move, the only nonempty possibility is two exchanged pairs.

Use the same rational projected factors within each pair, dephasing the first anchor entry to one. For each of the two pairs use a single index $i=1,2$ and let $t_i,t'_i=t_i^\sigma$ be its two last row coordinates. Put
$$
 Z_{ij}=a_i b_j,\quad z_i=Z_{ii}=1-p_i,\quad r_i=t'_i/t_i,\quad c_i=p_i/(t_i t'_i).
$$
Here $Z_{ij}$ is scalar. Within a pair $(z_i+p_i r_i)(z_i+p_i/r_i)=-1$, so $z_i\ne0$ and
$$
 r_i+1/r_i=2+1/(p_i z_i),\qquad r_i^\sigma=1/r_i.
$$
The two differences of dyads on the pairs are trace-orthogonal, giving $c_1 Z_{12}+c_2 Z_{21}=0$ after dividing out $t_i-t'_i$. In dimension four for $R$, the exceptional vectors lie in the radical. Their alternating pairing gives $c_1 Z_{12}-c_2 Z_{21}=0$, hence $Z_{12}=Z_{21}=0$ and $p_1p_2=-1$.

Write $W_i=1+p_i z_i$. The discriminant for $r_i$ is $W_i/(p_i z_i)^2$. If $W_i$ is a square, including zero, $r_i$ is rational and therefore $-1$, giving $W_i=0$. In the four-dimensional case $W_2=-W_1/p_1^2$. In the six-dimensional case both ratios are $-1$ already. Thus either both $W_i$ are nonsquares with $Z_{12}=Z_{21}=0$, or both ratios are $-1$. In the latter case averaging the opposite products between the two pairs gives $Z_{12}Z_{21}+p_1p_2=-1$. If $p_1\ne p_2$, they are the two roots of $p^2-p-1=0$, whence $Z_{12}=Z_{21}=0$ by trace orthogonality.

For an ordinary label $h\in B$ write $l=Z_{ih} Z_{hi}$ and $c=p_i p_h$. Subtracting the reciprocity equations for the two members of pair $i$ gives
$$
 d_h Z_{hi}=c_i t_h Z_{ih},\qquad
 (1+l+c)^2=\frac{W_i}{W_i-1}\, c l .
$$
For the second identity use $1+l+c=-(t_i+t'_i)d_h Z_{hi}$. The two $Z$ entries vanish together. If $r_i=-1$ and they are nonzero, $cl$ is a nonsquare. Indeed $cl=-(p_i t_h Z_{ih}/t_i)^2$ and the element being squared is negated by $\sigma$, while $-1$ is a square in the base field.

## Finite projection check

Normalize the anchor block and every exterior anchor column to
$$
 H=\begin{pmatrix}1&1&1\\-1&1&t\\-1&-1/t&1\end{pmatrix},\qquad
 B_j=(1,x_j,y_j)^\mathsf T.
$$
Then $a_i=(-1,-1/x_i,-1/y_i)$ and $b_j=H^{-1}B_j$. Thus $Z_{ij}$ is obtained by a rational matrix product. The [checker](../checks/rational_rows.py) takes the 78 nonsingular anchors and all $80^2$ choices for each projection. For nonsquare $W_i$ it finds pairs by solving $Z_{12}=0$ for one coordinate and imposing the reverse equation and $p_1p_2=-1$. In the other case it takes all pairs with $W_1=W_2=0$ satisfying the necessary product and vanishing conditions above. In both cases each possible ordinary projection with $p_h\ne0$ is tested against both pairs.

| Pair type | 0 surviving projections | 1 | 2 | 3 | 4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Both nonsquare | 792 | 576 | 216 | 48 | 0 |
| Both ratios $-1$ | 5922 | 1728 | 552 | 144 | 24 |

Each projection accounts for at most two labels by triple independence. There must be at least eight ordinary labels in $B$. Hence only the last column could work, with each surviving projection occurring twice. But then the last diagonal of $\sum_i P_i=I$ requires twice the sum of the six projected $p$ values to equal one. On the 24 remaining pairs it equals one of two elements outside the prime field (encodings 4 and 7, twelve times each, in [the field implementation](../checks/field81.py)). This contradiction finishes the proof.
