# The exceptional reflections are transpositions

In the [reflection theorem](reflections.md), suppose $G^\sigma\ne G$. We show that each of the one or two reflecting vectors has **exactly two** nonzero coordinates. Thus for a level-preserving permutation $\pi$ on the exterior labels,
$$
 \begin{array}{c|c|c}
 \operatorname{rank}(P^\sigma-P)&\pi&G^\sigma\\ \hline
 2 &\text{one transposition}&\pi G^{\rm comp}\pi^{\mathsf T}\\
 4 &\text{two transpositions on different levels}&\pi G\pi^{\mathsf T}
 \end{array}
$$
where $G^{\rm comp}$ denotes the transpose followed by interchanging the two anchors and dephasing again. The two levels in the second row are not complementary. The assumptions are that the edge values $\lambda$ belong to $\mathbb F_{81}$ and that $\dim(Q\cap Q^\sigma)\ge2$, with $\sigma$ the 81st power. The [eight-label field test](eight-label-test.md#5-descent-at-a-two-dimensional-intersection) excludes both cases after this reduction.

We use two facts that hold for **every** array in the [two-anchor setting](two-anchor-recovery.md), without field-of-definition or intersection assumptions. Write the residuals as $r_i=(u_i,w_i)$ with two-entry rows. Use
$$
 H(r_i,r_j)=u_iw_j^{\mathsf T}+u_jw_i^{\mathsf T},\qquad
 K(r_i,r_j)=u_iw_j^{\mathsf T}-u_jw_i^{\mathsf T},\qquad
 \tau_i=w_i^{\mathsf T}u_i .
$$

## 1. At most one level has an affine dependence

A nonzero single-level function $f$ with $\sum f_i=0$ and $\sum f_i r_i=0$ belongs to $Q$, since the reciprocal level is constant there. It needs four labels by affine independence on triples. Write $f_i=z_i\operatorname{tr}(B\tau_i)$ with $B$ traceless using the [complement formula](residual-complement.md#1-the-two-isometric-copies). Then $B$ is invertible: a rank-one matrix could account for zeros only at one prescribed $u$ direction or one prescribed $w$ direction, covering at most eight labels by [incidence](two-anchor-recovery.md#1-the-residual-coordinates).

If two different levels have dependencies, take their two independent matrices $B,C$. Each of the six remaining labels satisfies $u_i B w_i^{\mathsf T}=u_i C w_i^{\mathsf T}=0$. Thus $u_i$ is a left eigenvector of the nonscalar $C B^{-1}$. Each of the at most two eigenlines determines the direction of $w_i$. At most two labels can have any prescribed pair of directions, giving at most four labels, a contradiction.

## 2. No two parallel differences on a single level

Suppose four residuals at the same value $a$ of $\lambda$ have the form
$$
 M+D,\quad M-D,\quad N+tD,\quad N-tD,\qquad t\ne0 .
$$
Here $D$ denotes a vector. Set $V=M-N$. The two rows $u_D,u_V$ are independent by affine independence on any three original row factors, and likewise $w_D,w_V$. The vector $h=(t,-t,-1,1)$, extended by zero, gives a dependency as in Section 1.

The traceless matrix
$$
 \sum h_i\tau_i=2t(w_D^{\mathsf T}u_V+w_V^{\mathsf T}u_D)
$$
is invertible by those two independences. For each of the ten exterior labels $j$ off this level we have
$$
 \operatorname{tr}\big((\textstyle\sum h_i\tau_i)\tau_j\big)=0.
$$
Indeed, the [frame identity](incidence.md) identifies the pairing on $Q$ with negative trace pairing, so the matrix representing $h$ in Section 1 is $-a^{-1}\sum h_i\tau_i$, by testing against all traceless matrices. Equivalently one can sum the opposite-product equations against $h_i$, since the constant and linear terms cancel.

In paired bases this invertible traceless matrix is skew-symmetric, since it is similar to a nonzero multiple of the standard alternating matrix of size two. It follows that
$$
 w_j=c_j u_j\quad(j\text{ off the level}),\qquad
 w_D=\rho u_D,\qquad w_V=-\rho u_V
$$
for nonzero scalars. For the last two identities, expand $w_D,w_V$ in $u_D,u_V$ and compare the two diagonal and the symmetric off-diagonal coefficients of the displayed matrix.

Equal norms within the two pairs give $H(M,D)=H(N,D)=0$. In the skew-square equation
$$
 K(r_i,r_j)^2=
 (1+\lambda_i+\lambda_j-\lambda_i\lambda_j-H(r_i,r_j))^2+\lambda_i\lambda_j
$$
between the pairs, simultaneous sign reversal preserves the right side. The quantity squared on the left has constant term $K(M,N)$ and a linear combination of the two signs. If $K(M,N)\ne0$ then $K(M,D)=K(N,D)=0$. Together with the vanishing $H$ pairings these equations make the **entire principal block** invariant under simultaneous reversal: all cross entries are independent of the two single signs except for their product, and within each pair the two opposite entries agree. This contradicts the [four-label exclusion](reflections.md#6-no-double-transposition-on-four-labels-of-one-level).

Hence $K(M,N)=0$. Now $H(M,D)=0$ and $K(M,V)=0$ imply that $w_M+\rho u_M$ is perpendicular to both $u_D$ and $u_V$, so it vanishes. Also $w_N=-\rho u_N$. For an outside label $j$ put $b=\lambda_j$ and $A=1+a+b-ab$. The opposite products with the first pair read
$$
 (A+c_j(u_M\pm u_D)u_j^{\mathsf T})
 (A+\rho(-u_M\pm u_D)u_j^{\mathsf T})=-ab .
$$
Subtracting gives
$$
 A(c_j+\rho)u_Du_j^{\mathsf T}=0 .
$$
At most one outside level has $A=0$. The labels with $u_Du_j^{\mathsf T}=0$ have both residual directions prescribed, so there are at most two of them. They cannot be on the same level: common nonzero trace would force identical $\tau$ matrices, contrary to [absence of active levels](no-active-levels.md), and zero trace would give both opposite entries one.

Each coordinate function of $w+\rho u$ belongs to $R$ and is therefore supported on at most four levels. The first moments against $1,\lambda,z,z^2$ force zero sum at each of these levels by interpolation. The isolated exceptional labels off the two possible levels $a$ and $A=0$ therefore contribute zero. This leaves support on at most two levels. A nonzero function of $R$ cannot have such support, since multiplication by an affine function of $z$ could isolate one level in $R+zR$, which has [no active levels](no-active-levels.md). Yet the first pair has $w+\rho u=\pm2\rho u_D\ne0$. This proves the second fact.

The [Lean module](../lean/Sic4/LevelSwaps.lean) checks the sign comparison and outside product identity, along with scalar steps in the splitting argument.

## 3. Aligning the dyads

Use the [splitting comparison](splitting-comparison.md) and take the companion of the second array if necessary, so the two arrays have the form $G$ and $G'=TGT$, with $T$ fixing the anchors. Given a rank factorization $G=XY$, use $TX,YT$ for $G'$. The dyads outside the affected supports agree individually. When at most seven labels are affected, [nine common dyads](nine-common.md) gives equality of the unordered sets.

If eight labels are affected, they consist of two four-point supports at distinct levels $a,b$. The two sets of eight remaining dyads still have the same linear span. This follows by subtracting the common dyads from the frame operator and using independence as in the nine-dyad proof. By Section 1, assume the four residuals at $b$ are affinely independent. Express any new dyad at $a$ in the basis of the eight old ones. In the [anchor factorization](two-anchor-recovery.md#1-the-residual-coordinates), the two anchor parts $(-1,a),(-1,b)$ of the rows are independent, and the two corresponding anchor parts of the columns are independent as well. They are unchanged at each label because $T$ fixes level functions. Comparing the upper left and both rectangular blocks shows that the four coefficients at $b$ sum to zero and annihilate both $u$ and $w$ (the factor $z$ is constant there). Thus all four coefficients vanish. A rank-one matrix supported on $m=2,3,4$ of the old dyads would have rank at least $2\min(m,3)-m\ge2$ by triple independence. Hence the new dyad at $a$ is an old one by trace normalization. We again have nine common dyads.

Dephasing at $h$ fixes individual scales, so $TX$ and $YT$ are obtained by a common permutation of paired factors supported on the affected labels and preserving levels. On each affected support the permutation moves every label, since the nonzero projection $Pg_d$ ensures that $\sum g_{d,i}r_i\ne0$ and all coefficients on that support are nonzero. Its square is the identity since $T^2=1$ and the residuals on a single level are distinct. A four-point support would therefore give two transpositions whose differences are proportional to $\sum g_{d,i}r_i$, contrary to Section 2. Each support has size two, and the [orientation sign](two-anchor-recovery.md#6-descent) gives the table.

## 4. A converse for the intersection condition

When $\lambda^\sigma=\lambda$ the following list is equivalent to $\dim(Q\cap Q^\sigma)\ge2$:

* $G^\sigma=G$.
* The first row of the table holds, with a swap inside a level.
* The second row holds, and the two differences $\tau_i-\tau_{i'}$ on the swapped pairs are proportional.

In fact the companion has the same $R$ and $Q$, so in either row $Q^\sigma=\pi Q$. Let $B$ be the span of the one or two coordinate differences at the swaps. Its dot product is nondegenerate. A vector of $Q$ in $B$ must vanish: orthogonality to $R$ and $DR$ separates the contributions of the distinct levels, and the two residuals within each pair differ. Thus if $x\in Q$ and $\pi x\in Q$, then $x-\pi x\in Q\cap B=0$. Consequently
$$
 Q\cap Q^\sigma=Q\cap B^\perp,\qquad
 \dim(Q\cap Q^\sigma)=3-\dim F(B),
$$
where $F$ projects onto $Q$. Under the traceless-matrix identification, $F(e_i-e_{i'})$ corresponds to $-z_i(\tau_i-\tau_{i'})$, which never vanishes. This proves the equivalence and gives dimension exactly two in both nontrivial cases.
