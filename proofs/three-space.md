# Descent from any rational hyperplane of the residual space

Use [two-anchor coordinates](two-anchor-recovery.md) for a rank-four array $G$ on sixteen labels over $\overline{\mathbb F}_3$, with diagonal one and off-diagonal opposite products $-1$. Dephase at $h$ and write $J$ for the fourteen labels outside $h,k$. Put $\lambda_i=G_{ik}$ and $z_i=1/\lambda_i$ on $J$. The residual four-space $R$ has the nondegenerate ordinary dot product. Its orthogonal projection $P$ satisfies
$$
 P_{ii}=\lambda_i^2-\lambda_i-1,\qquad
 (zr,s)=(z^2r,s)=-(r,s)\quad(r,s\in R).
 \tag{1}
$$
In particular no nonzero vector of $R$ is supported on just one level of $\lambda$. Indeed choose $s$ pairing nontrivially with it. The common value of $z$ on its support would have to be $-1$ and have square $-1$.

**Theorem.** Suppose $\lambda$ has entries in $\mathbb F_q$, where $q$ is a power of three. If $R$ contains a three-space $S$ defined over $\mathbb F_q$, then the entire dephased $G$ is defined over $\mathbb F_{q^2}$. The restriction of the dot product to $S$ may be singular.

The [edge theorem](edge-field.md) rules out $\lambda\in\mathbb F_9^{14}$ altogether. The descent result is useful over larger fields. Its hypothesis asks for three independent vectors over the specified subfield in $R$. Dimension three of an intersection with just one Frobenius image would be a different hypothesis.

## 1. Two principal blocks

Let $\tau$ be the $q^2$-power Frobenius. Once $P^\tau=P$, the [field consequence of two-anchor recovery](two-anchor-recovery.md#6-descent) gives $G^\tau=G$ because $\mathbb F_{q^2}$ contains a square root of $-1$.

If $S$ is nondegenerate, write $P=P_S+tt^{\mathsf T}$ with $t$ a unit vector in the remaining line of $R$. The projection $P_S$ is over $\mathbb F_q$. By the diagonal in (1), every $t_i^2$ lies in $\mathbb F_q$, proving $P^\tau=P$.

Otherwise the radical of $S$ is a line, since $S$ is a hyperplane of the nondegenerate $R$. Choose a generator $f$ and a complementary two-space $S_0$ in $S$, both over $\mathbb F_q$. The restriction to $S_0$ is nondegenerate. In $R\cap S_0^\perp$ take $t$ with $(f,t)=1$ and $(t,t)=0$ by subtracting a multiple of $f$. Then
$$
 P=P_{S_0}+ft^{\mathsf T}+tf^{\mathsf T}.
 \tag{2}
$$
For $i$ in $A=\operatorname{supp}f$ the diagonal determines $t_i$ over $\mathbb F_q$. On $B=J\setminus A$ the last two terms of (2) vanish on the principal block. Thus both $P_{A,A}$ and $P_{B,B}$ are defined over $\mathbb F_q$.

On each of these blocks the opposite entries $\lambda_jG_{ij}$ and $\lambda_iG_{ji}$ for $i\ne j$ have sum $2(1+\lambda_i+\lambda_j-\lambda_i\lambda_j)-P_{ij}$ and product $-\lambda_i\lambda_j$. They are fixed by $\tau$. The entries involving an anchor are already over $\mathbb F_q$.

## 2. Frobenius acts by a small permutation

Include both anchors with the larger block, obtaining at least nine labels. Their principal array has rank four by [incidence](incidence.md), since both factors have rank four. It has a rank factorization over $\mathbb F_{q^2}$, so by a common change of basis in the full factorization $G_{ij}=x_i y_j$ we may take the factors on these labels over that field.

The array of dyads $y_i x_i$ and its image under $\tau$ share these nine or more dyads. By [nine common dyads](nine-common.md) they are equal as sets. Dephasing removes the individual scales since $x_h y_i=1$ for every label. Hence $G^\tau$ is obtained by a simultaneous permutation $\pi$ on the smaller block alone, preserving $\lambda$. The permutation has even sign: the determinant of the ordered dyad basis has square $-1$ and is fixed by $\tau$ [as in the orientation argument](two-anchor-recovery.md#6-descent).

Suppose $\pi$ is nonidentity. Take a power $\gamma$ of $\tau$ inducing a permutation $\nu$ of prime order. Since each level has [size at most four](edge-levels.md), this prime is two or three. The smaller principal block is fixed entrywise by $\gamma$, so $\nu$ acts on that block as a symmetry. Also $G^\gamma\ne G$ since some dyad moves in the chosen coordinates and the fixed factors span. Consequently $R^\gamma=\nu R\ne R$ by two-anchor recovery, using the permutation matrix acting on functions. In particular
$$
 S=R\cap\nu R
$$
by rationality and dimension.

## 3. No three-cycle

On three cyclically permuted labels the common $\lambda$ makes the residual matrix $L_{ij}=u_i w_j^{\mathsf T}$ circulant, since it is obtained from the principal array by a constant scaling and shift. The three $u_i$ span dimension two by independence of the rows $(-1,\lambda_i,u_i)$, and likewise for the $w_i$. Thus this circulant has rank two. Its determinant is the cube of its row sum in characteristic three, so the sum vanishes. The $u_i$ span, hence $\sum w_i=0$ on this triple. The corresponding three $y_i$ now sum to zero since their other coordinates are constant, a contradiction.

## 4. No involution

An even involution moving at most seven labels swaps exactly two pairs. Its negative eigenspace has basis $d_1,d_2$, the two coordinate differences, each of norm squared two. Denote the two corresponding values of $z$ by $z_1,z_2$. Any nonzero odd vector $a=a_1d_1+a_2d_2$ in $R$ must have both coefficients nonzero and $z_1\ne z_2$ by (1). Thus no nonzero odd vector $b$ can satisfy both $(a,b)=(za,b)=0$. These equations separate $a_1b_1$ and $a_2b_2$.

Now $S=R\cap\nu R$ is $\nu$-stable and its radical line is stable. If $\nu f=-f$, take $a=b=f$ in the preceding observation, using (1) and isotropy. Thus $\nu f=f$. From (2) we have
$$
 \nu P\nu-P=P^\gamma-P=fb^{\mathsf T}+bf^{\mathsf T},\qquad b=t^\gamma-t\ne0 .
$$
Conjugating by $\nu$ negates the difference, so $\nu b=-b$: the map $v\mapsto fv^{\mathsf T}+vf^{\mathsf T}$ is injective by inspection of a diagonal and a row where $f$ is nonzero. Moreover $b$ is orthogonal to $S$ and $zS$. Indeed $t,t^\gamma$ both pair to one with $f$ and annihilate $S_0$, and (1) holds on both $R$ and $R^\gamma$.

It remains to exhibit a nonzero odd vector in $S$. Since $d_1\perp f$ and $Pf=f$, we have $Pd_1\in R\cap f^\perp=S$. For the first swapped pair $i,j$ the symmetry on the smaller block gives $G_{ij}=G_{ji}=g$ with $g^2=-1$. The projection formula $P=-L-L^{\mathsf T}$ yields
$$
 d_1^{\mathsf T}P d_1=-2\lambda_i(2-2g)\ne0 .
$$
Therefore $a=Pd_1-\nu Pd_1$ lies in $S$, is odd and pairs nontrivially with $d_1$. This contradicts the two weighted equations for $a,b$. Hence $\pi$ is the identity and $G^\tau=G$.

## 5. A single intersection suffices to find a rational quartet

Here is a different conclusion requiring less subspace information. Let $\sigma$ be the $q$-power Frobenius, with $q$ a power of nine, and suppose $\lambda$ has entries in $\mathbb F_q$.

**Proposition.** If $\dim(R\cap R^\sigma)\ge3$, then some two exterior labels $i\ne j$ have $G_{ij}\in\mathbb F_q$. In particular the principal block on $h,k,i,j$ is over $\mathbb F_q$. No stability of the intersection is required.

For $d=\dim(R\cap R^\sigma)$ put $\Delta=P^\sigma-P$. The kernel of the difference of projections is the direct sum of the common image and the common kernel: subtract the common projected value. Thus $\operatorname{rank}\Delta=2(4-d)\le2$. This symmetric matrix has zero diagonal by (1). Partition $J$ into two parts on which both principal blocks of $\Delta$ vanish. For $\Delta=0$ any partition works. Otherwise choose $\Delta_{rs}\ne0$. Its two columns span, and for all $i,j$
$$
 \Delta_{rs}\Delta_{ij}=\Delta_{ir}\Delta_{sj}+\Delta_{is}\Delta_{rj}.
$$
On the diagonal this gives $\Delta_{ir}\Delta_{is}=0$. Separate the indices with $\Delta_{ir}=0$ from the others.

Suppose there is no such rational entry. Within either block the quadratic in Section 1 has coefficients in $\mathbb F_q$ and no rational root, so $\sigma$ exchanges the two roots at every pair. In particular $G^\sigma$ agrees on both principal blocks, including the anchors, with the [companion](two-anchor-recovery.md): its exterior entries are $\lambda_iG_{ji}/\lambda_j$. This formula follows by dividing the exchanged root by $\lambda_j$.

As in Section 2, align the rank factorizations using the larger block with both anchors. Nine common dyads imply that $G^\sigma$ is a simultaneous permutation of the companion on the smaller block, preserving $\lambda$. This permutation is **odd**. The determinant of the ordered dyad basis is fixed by $\sigma$ because its square is $-1$, whereas the companion negates it. The smaller principal block of the companion is itself invariant under the permutation by entrywise agreement there.

An odd permutation has an even cycle. A half-turn on that cycle interchanges two opposite labels, so the two opposite entries of the companion there agree. Their square is $-1$ and both lie in $\mathbb F_q$. This contradicts the assumed absence of rational exterior entries, proving the proposition.

Thus when $\lambda$ has entries in $\mathbb F_q$ but every exterior off-diagonal entry lies outside $\mathbb F_q$, the intersection has dimension at most two.

[Lean](../lean/Sic4/ThreeSpace.lean) checks the block cancellation, odd-factor identity, two-weight obstruction, circulant determinant implication, swapped-pair norm, pivot partition and exchange of roots. The geometric reduction and permutation argument above are written proofs.
