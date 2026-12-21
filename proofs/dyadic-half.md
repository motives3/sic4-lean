# Opposite classes at dyadic slope one half

Use the [cycle-mean conventions](dyadic-slopes.md). We show that $\rho=1/2$ is impossible. The argument ends on eight labels, the union of two opposite classes.

## The four classes

The critical cycles have even length. The four-class lemma gives the cyclic order $A,B,C,D$. Every internal or opposite weight in the balanced gauge is zero, since it is integral and has absolute value less than $1/2$. For any exterior label $x$, the weights from $x$ to $A,C$ are all equal, and so are those to $B,D$. Indeed within either parity the differences are integral of absolute value less than one. The two values differ by $1/2$.

Put $E=A\cup C$ and $O'=B\cup D$. On the core place weight one on $A\to B,C\to D$ and zero on the two other forward blocks. Multiply the columns of $O'$ by two. The integral reduction is
$$
 \begin{pmatrix} G_E&M\\ N&0 \end{pmatrix}.
$$
Here $M,N$ each have rank two with one rank-one link at each incident class. Their ranks already sum to four. It follows that $G_E(\ker N)\subseteq\operatorname{im} M$, by projecting the column space onto the lower coordinates. Equivalently $G_E$ is a sum of a matrix with columns in $\operatorname{im}M$ and a matrix with rows in the row space of $N$. The same statement holds on $O'$ by rotation.

Write $r$ for the outgoing column factor and $v$ for the incoming row factor on $A$. Each of the blocks from $A$ to $A,C$ has the form $r h^{\mathsf T}+\ell v_Y^{\mathsf T}$ with $Y$ the target class. In particular $G_A$ has rank at most two and hence one by the reciprocal triangle test. Make it $J$ by a unit gauge. Then $r$ or $v$ is constant, by passing to the two quotient spaces by these factors. The two neighboring column profiles on $A$ are $r$ and $v^{-1}$, with entrywise inversion. Their ratio $w=rv$ has zero sum and zero second elementary sum by the divided moments.

Each exterior label also has one of the two neighboring profiles on $A$. Take a critical four-cycle pivot $V$ and multiply the balanced matrix by a scalar of valuation $1/2$. The pivot is invertible on reduction. If the weight from $x$ to $A$ is the larger of its two weights, use
$$
 T[x,A]=T[x,V]\,T[V,V]^{-1}T[V,A].
$$
After scaling the first row to have maximum weight zero, the last two factors have integral product with reduced rows proportional to $v^{\mathsf T}$. The left side after scaling has all entries units, and reciprocity gives the profile $v^{-1}$. If the weight is the smaller one, transpose and use the incoming contacts at $x$, giving $r$.

## All four classes have size four

If $A$ has size three, the coordinates of $w$ are distinct. After the normalization of $G_A$ there are two known profiles, one constant and one taking three different values. Only $C$ can supply others. We claim the $C$ columns on $A$ have at most two projective profiles.

Indeed both $G_{AC}$ and $G_{CA}$ have rank at most two. If there are three distinct profiles both ranks are two, and the column space of $G_{AC}$ contains $r$, while the row space of $G_{CA}$ contains $v^{\mathsf T}$. Divide the profiles by the first of them and multiply the reciprocal rows by the same vector. The resulting two spaces are spanned respectively by $1,z$ and $1,z^{-1}$ for a nonconstant $z$. A third profile and its reciprocal would be $a+bz$ and $c+d/z$ with all four coefficients nonzero. Their product equals one, so $z$ takes at most two values by clearing the denominator. The product of any member of one space with a member of the other is then constant on the same two parts. This contradicts the three different values of $rv$.

Thus there are at most four profiles in all. Their dyads are independent by the [four-dyad test](dyadic-edges.md#consequence-for-a-varying-regular-class-with-few-exterior-labels), so each multiplicity is divisible by four. The constant profile occurs at least six times, from $A$ and one neighbor. There are at most three profiles. Both the two- and three-profile obstructions forbid three distinct values of a ratio. This eliminates every class of size three.

Thus the sizes are all four and there are no exterior labels. The class calculation in [Section 2 of the three-quarters proof](dyadic-quarters.md#2-a-regular-class-has-one-contact-profile) applies to each of the four classes. It uses only uniform weight for each column on the class, the internal block $J$, a constant neighboring profile and the two moments of $w$. Consequently every contact column on each class is constant on reduction after its common scale is removed.

## A nonzero sum forced by the four-cycle

Choose $a,b,c,d$ in the four classes. Dephase at $a$ over the original field. Every contact on $A$ now consists of units reducing to one. The weights on $b\to c,c\to d,b\to d$ are all one. In particular the matrix $K$ on the four representatives with rows $b,c$ multiplied by two has reduction
$$
 \begin{pmatrix}
 1&1&1&1\\0&0&u&t\\0&0&0&v\\1&0&0&1
 \end{pmatrix},\qquad uv\ne0 .
$$
For $i\in A'=A\setminus\{a\}$ put $l_i=e_i^{\mathsf T}-q^{-1}e_a^{\mathsf T}$ and
$$
 X_{iz}=l_i T[:,z]/2,\qquad Y_{iz}=T[z,:]l_i^{\mathsf T}/2
 \quad (z=b,c,d).
$$
They are integral with equal residues, since reciprocal units reducing to one are equal modulo four. Their coordinates at $a$, if included, are zero. Interpolation gives
$$
 D_{ij}=\frac{qT_{ij}-1}{4}
 =q (0,X_{ib},X_{ic},X_{id}) K^{-1}
       (0,2Y_{jb},2Y_{jc},Y_{jd})^{\mathsf T}.
$$
The last column of the inverse reduces to $(1,1,0,0)^{\mathsf T}$. Hence $\bar D=h k^{\mathsf T}$ with $h_i=\bar X_{ib}$ and $k_i=\bar X_{id}$. The diagonal is one and each opposite off-diagonal pair adds to one modulo four by reciprocity. Thus $h_i k_i=1$ and the three entries of $h$ are distinct scaled cube roots, as are those of $k$. Both sums vanish.

The sum of all nine entries of $D$ is six modulo four by [the three-pair identity](../lean/Sic4/DyadicQuartet.lean). If $\sum_{i\in A'}\bar X_{ic}=0$ as well, both vectors in the interpolation formula would have even sums over $i$ and $j$ in every coordinate. This would give zero modulo four. We conclude that
$$
 \sum_{i\in A'}\bar X_{ic}\ne0. \tag{1}
$$

## The binary row obstruction

On the eight labels $E$ the dephased array consists of units reducing to one. Indeed its internal blocks and the two opposite rectangles had constant entries after fixing the within-class gauges. Dephasing removes the remaining relative constant. Delete $a$ and write $G_{ij}=(qT_{ij}-1)/2$. This integral matrix has rank at most three, by elimination of $a$. It factors integrally through three coordinates by Smith reduction. Its diagonal is two and
$$
 G_{ij}+G_{ji}+2G_{ij}G_{ji}=2\qquad(i\ne j).
$$
For $i\in A'$ the reduced row of $G$ is zero on $A'$ and constant on $C$, with value $\bar X_{ic}$. For the latter assertion, replacing $c$ with any $c'$ in $C$ leaves the scaled pivot column on the four representatives unchanged modulo two. Indeed the entries from $a,b$ agree on reduction, using the constant incoming profile on $C$, and those from $c,d$ reduce to zero. Interpolating the difference against $l_i T$ on the pivot gives a multiple of four before dividing by two.

For any seven-by-seven matrix $G$ satisfying the factorization, diagonal and reciprocal conditions above, the following obstruction holds. If a row $r$ of $\bar G$ has entries zero or $\lambda\ne0$, and $\bar G_{rs}=\lambda$, then
$$
 \sum_{i:\bar G_{ri}=0}\bar G_{is}=0.
$$
This is [binary_row_balance](../lean/Sic4/DyadicBinary.lean). For clarity, write $\bar G=p z^{\mathsf T}+z p^{\mathsf T}$ with $p_i=\bar G_{is}, z_i=\bar G_{ri}/\lambda$. Such a factorization follows by pivoting on $r,s$ since $\bar G$ is alternating of rank at most three, hence two. Each $z_i$ is zero or one.

To see the next-order restriction, choose lifts $P,Z$. Write $G=P Z^{\mathsf T}-Z P^{\mathsf T}+2B$. The reduction of $B$ restricted on both sides to $\langle p,z\rangle^\perp$ has rank at most one. Choose a basis lifting a basis of this kernel with a two-dimensional complement first. In these coordinates the upper two-pivot is invertible, both cross blocks are even, and on the kernel block the lifted alternating term is divisible by four. Eliminating the pivot, dividing by two and reducing gives the assertion. Thus $\bar B=p a^{\mathsf T}+z b^{\mathsf T}+c p^{\mathsf T}+d z^{\mathsf T}+u v^{\mathsf T}$ for some vectors. Symmetrizing and using the reciprocal identity gives
$$
 I+J=p\wedge a'+z\wedge b'+u\wedge v+p^{\circ2}\wedge z^{\circ2},
 \qquad x\wedge y=xy^{\mathsf T}+yx^{\mathsf T}.
$$
Since $z^{\circ2}=z$, the last summand is absorbed in $z\wedge b'$. Write the three remaining wedges as $ML$ with six intermediate coordinates. The [reverse product](../lean/Sic4/DyadicPair.lean) is the identity, so $p^{\mathsf T}z=0$ and $L(I+J)=L$ forces $\sum p_i=0$. This gives the asserted sum over the zero positions. The Lean proof uses bordered determinants to avoid choosing a basis for the kernel.

By (1) choose $r\in A'$ with $\bar X_{rc}\ne0$ and use $s=c$. The zero positions are precisely $A'$. The assertion contradicts (1). This excludes slope $1/2$.

## The ten-label theorem in Lean

[HalfData](../lean/Sic4/DyadicHalfData.lean) starts at the end of the contact argument above. Choose the seven labels after the mark in the order $A',C$, putting $c$ first in $C$. Its nine contacts from $A'$ to $b,c,d$ and their reverses reduce to one. The seven-by-seven array reduces to ones. On $b,c,d$, multiplying rows $b,c$ by two gives
$$
 \begin{pmatrix}0&u&t\\0&0&v\\0&0&1\end{pmatrix}
 \quad\text{on reduction},\qquad uv\ne0.
$$
The three entries on any column of $C$ after the same row scaling reduce to $(u,0,0)^{\mathsf T}$. The strict lower entries in the scaled pivot vanish because the reverse contacts are integral with positive valuation. In particular $T_{db}$ has residue zero.

The proof of [half_excluded](../lean/Sic4/DyadicHalf.lean) eliminates the mark first. Its three-by-three pivot is obtained by multiplying each scaled entry by $q$ and subtracting the row scale, giving
$$
 \begin{pmatrix}0&u&t\\0&0&v\\1&1&0\end{pmatrix}
$$
on reduction. Its [inverse](../lean/Sic4/DyadicHalfPivot.lean) is integral and its last column reduces to $(1,0,0)^{\mathsf T}$. This accounts for the two different values at $(d,b)$ before and after elimination.

The [divided entries](../lean/Sic4/DyadicHalfEntries.lean) in the two mixed blocks use $(qT_{ij}-1)/2$ on the unscaled contacts, which equals $q$ times the deviation used in the four-pivot proof. The factor $q$ has residue one. The [rank drop](../lean/Sic4/DyadicMarkedRank.lean) and [integral descent](../lean/Sic4/DyadicDivide.lean) supply the three-coordinate factorization without assuming it. The [interpolation formula](../lean/Sic4/DyadicHalfEval.lean) both gives identical reduced far columns in the three near rows and determines the near corner. Applied to that corner, [the nine-term sum](../lean/Sic4/DyadicCorner.lean) gives (1). The [binary row test on the near positions](../lean/Sic4/DyadicBalance.lean) gives its negation.

The local theorem does not require the frame identities or a symmetry hypothesis. Extracting these ten labels from a configuration of slope one half uses the preceding written contact argument.
