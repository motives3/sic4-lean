# The mean vectors at seven paired phases span a real hyperplane

Let sixteen equiangular complex lines in dimension four be represented by unit vectors. We use the full-spark property as an explicit geometric input. It asserts that any four representatives of such a SIC are linearly independent. Fix anchors $a,b$ with $\langle a,b\rangle=s=1/\sqrt5$, taking the first argument conjugate linear. Suppose the fourteen remaining labels give seven distinct ratios $\langle b,x\rangle/\langle a,x\rangle$, each occurring exactly twice.

**Theorem.** In the half-angle normalization below the seven residual means span a real three-space in the real four-dimensional residual space. In suitable coordinates in that three-space their projective points lie on a nonsingular conic, and every three means are independent. The seven half-differences span the entire residual real four-space. No symmetry of the input is assumed.

## 1. The real frame

Write the ratios as $e^{2i\theta_j}$. Rephase each pair so its overlaps with $a,b$ respectively are $s e^{-i\theta_j},s e^{i\theta_j}$. The projection onto the anchor plane belongs to the real form fixed by the antiunitary interchanging the anchors. In an orthonormal basis of this real form the projections are
$$
 p_j=(\sqrt{\alpha}\cos\theta_j,\sqrt{\beta}\sin\theta_j),\qquad
 \alpha=(1-s)/2,\quad \beta=(1+s)/2 .
$$
Indeed use the normalized sum and the normalized imaginary multiple of the difference of the anchors, with sign chosen to match the sine. These seven points have distinct real projective directions. Write the two vectors in a pair as
$$
 x_{j,\pm}=(p_j,M_j\pm D_j),
$$
using real coordinates in the residual $\mathbb C^2$. The real inner product there is denoted by a dot and the imaginary part of the Hermitian product by $J$. Put
$$
 q_j=1-|p_j|^2=(1+s\cos(2\theta_j))/2,\qquad
 m_j=|M_j|^2,\quad d_j=|D_j|^2 .
$$
Then $M_j\cdot D_j=0$ and $m_j+d_j=q_j$. Any two individual residuals are complex-linearly independent by full spark with both anchors. Thus $M_j,D_j$ are nonzero and complex-linearly independent. Also $D_j,D_k$ are complex-linearly independent for distinct pairs by full spark on their four labels. From the internal pair overlap,
$$
 (1-2d_j)^2+4J(M_j,D_j)^2=1/5,
 \qquad d_j\ge\alpha,\qquad |p_j|^2 d_j<1/5 .                \tag{1}
$$
The strict inequality follows from $m_jd_j>J(M_j,D_j)^2$.

Write $\mathcal H_k$ for homogeneous real binary forms of degree $k$, allowing componentwise complex coefficients where indicated. We use the tight frame and tensor-square identities
$$
 \sum x x^*=4I,\qquad \sum (x^*U x)(x^*V x)=
 \tfrac45(\operatorname{tr}U\operatorname{tr}V+\operatorname{tr}(UV)).
$$
The second follows by testing the trace-dual frame identity on the sixteen projectors, which form a basis. For our real coordinates these identities give
$$
 \sum_j f(p_j)M_j=0\quad(f\in\mathcal H_3),\qquad
 \sum_j p_jp_j^{\mathsf T}\otimes
 (M_jM_j^{\mathsf T}+D_jD_j^{\mathsf T})=\tfrac15 I_8.     \tag{2}
$$
For the first identity test a Hermitian off-diagonal block against a real symmetric anchor block. For the second test two Hermitian off-diagonal blocks: the evaluation for a complex two-by-two lower block $B$ is $2(M_j\pm D_j)\cdot Bp_j$. Such $B$ gives every real map from the real anchor plane to the real residual four-space. Taking the weighted partial trace of (2) with the diagonal matrix $(1/\alpha,1/\beta)$ gives $\sum_j(M_jM_j^{\mathsf T}+D_jD_j^{\mathsf T})=I_4$.

One more identity follows by testing an off-diagonal block against a Hermitian residual block. Let $T=\langle M_j\rangle_{\mathbb R}$ and $E=T^\perp$. Write $D_j=K_j+H_j$ in $T\oplus E$, using for now capital $H_j$ for the residual projection. For $B$ with image in $E$ the even evaluation on every pair vanishes. Hence all coordinate lists of
$$
 \Psi_j=M_jD_j^*+D_j M_j^*
$$
are orthogonal on the seven labels to the rows of the matrix with columns $p_j\otimes H_j$. Here and below a star on a residual vector refers to complex coordinates. The $E$ part of (2) gives rank $2\dim E$ for this matrix.

For use in one boundary case we record
$$
 \sum \cos(2\theta_j)=\sqrt5,\qquad \sum\cos^2(2\theta_j)=3. \tag{3}
$$
Indeed the frame and tensor-square identities evaluated between the anchors, subtracting both anchors, give $\sum e^{2i\theta_j}=\sqrt5$ and $\sum e^{4i\theta_j}=-1$.

## 2. Interpolation and the one-dimensional case

Let $\gamma=(\gamma_j)$ span the annihilator of evaluations of $\mathcal H_5$. Every six nodes are independent for degree five, by binary interpolation. In particular every $\gamma_j\ne0$. For $0\le k\le5$ the annihilator of evaluations of $\mathcal H_k$ consists of all lists $(\gamma_j f(p_j))$ with $f\in\mathcal H_{5-k}$: inclusion follows by multiplication and dimensions agree. Consequently
$$
 M_j=\gamma_j V(p_j), \qquad V\in\mathcal H_2\otimes T.      \tag{4}
$$
In particular $\dim T\le3$.

If $T$ were the line of a unit vector $v$, then $D_j\perp v$ and the $D_j$ span its real orthogonal complement. Compare
$$
 |\langle x_{j,\epsilon},x_{k,\eta}\rangle|^2,\qquad
 \epsilon,\eta=\pm1,\quad j\ne k .
$$
The real part of the overlap depends only on $\epsilon\eta$, and its imaginary part has zero constant coefficient. The linear sign coefficients of the squared modulus therefore force $J(D_j,D_k)J(v,D_j)=0$ and the analogous equation at $k$. If $J(v,D_j)\ne0$ for any $j$, the vector $iD_j$ is perpendicular to every $D_k$ and hence proportional over the reals to $v$. This violates complex independence. If all $J(v,D_j)$ vanish the $D_j$ lie in a real two-space. Both alternatives are impossible.

## 3. Sparse projections in the two-dimensional case

Assume $\dim T=2$, so both $T,E$ are real planes. The rows of the two matrices with columns $p_j\otimes K_j$ and $p_j\otimes H_j$ are orthogonal by (2). The second has rank four, so the first has rank at most three.

If at most three $K_j$ are nonzero, the mixed block $\sum p_jp_j^{\mathsf T}\otimes K_jH_j^{\mathsf T}=0$ gives $H_j=0$ at each such position by independence of any three quadratic evaluations. Thus each $D_j$ is entirely in $T$ or entirely in $E$.

We use the [one-symmetry recognition theorem](recognition.md) in this paragraph only. If $T$ is totally real in the sense $J|_T=0$, then $E=iT$ and conjugation fixing $T$ combined with anchor conjugation interchanges the anchors and preserves the pairs. If $T$ is a complex line, a $D_j$ in $T$ violates complex independence, so all $D_j$ are in the complex line $E$. The unitary which acts by $-1$ on $E$ and by $1$ on its orthogonal complement exchanges every pair. Either symmetry forces the reference configuration, impossible here. For the last point, the reference coordinates [in the explicit model](../lean/Sic4/Example.lean) with $x^2=2+\sqrt5$ reduce, on their unnormalized Gram divided by $x^2+3$, at three to one of the [reference arrays](rational-quartet.md). One may take $\sqrt5\mapsto j$, $x\mapsto\theta$, $i\mapsto j$ there since the real extension does not contain $i$, and $2+\sqrt5$ is nonsquare in $\mathbb Q(\sqrt5)$ by its norm $-1$. In detail, the four Walsh blocks give the displayed array $X(i,x)$ up to column signs and order. The relations $x^4-4x^2-1=0$ and $i^2+1=0$ generate the defining ideal over the integers: these monic relations leave eight basis monomials, independent over $\mathbb Q$ by the degree argument above. Hence the substitution defines a ring map, and $x^2+3$ maps to $2+j\ne0$. Triple products are unchanged by individual column signs. The [reference profiles](../checks/two_anchor.py) have nine levels on 24 edges and eleven on the other 96 after reduction. Equalities of the original triple products survive this ring map, and at a fixed edge these products are a nonzero constant times the overlap ratios or their inverses. Thus no reference edge has only seven levels.

Otherwise both $J|_T$ and $J|_E$ are nonzero and the cross pairing $J:T\times E\to\mathbb R$ is nondegenerate. Indeed degeneracy of the cross pairing would put a nonzero complex line in one of the planes. The restrictions to the two planes vanish simultaneously since $J|_T=0$ implies $E=iT$ and conversely.

Suppose some $D_j$ belongs to $T$. For any $k$ with $D_k\in E$ and either individual residual $v=M_j\pm D_j$ in $T$, equality against the two signs at $k$ gives
$$
 J(v,M_k)J(v,D_k)=0
$$
since the real parts agree. The two residuals at $j$ are independent. Thus one is proportional to $M_k$, the other on the kernel line of $J(\cdot,D_k)|_T$. Two different pairs entirely in $T$ are impossible, since they would each contain the direction of $M_k$. Two residuals on the same real line would be complex-linearly dependent, violating full spark with both anchors. With just one such pair, all six other means lie on the two residual lines of this pair. By (4) at most two means can have any prescribed direction: a binary quadratic vanishing at three nodes vanishes identically and $\dim T=2$. This gives a contradiction.

Finally suppose all $D_j\in E$. For pairs $j\ne k$ write the imaginary part of their overlaps as
$$
 A+\epsilon B+\eta C+\epsilon\eta F,\quad
 (A,B,C,F)=
 (J(M_j,M_k),J(D_j,M_k),J(M_j,D_k),J(D_j,D_k)).
$$
The real part again depends only on $\epsilon\eta$. The sign equations give $AB+CF=AC+BF=0$. Since $F\ne0$ by independence of the $D$ directions, $B^2=C^2$. Summing this equality over $k$ gives $d_j=m_j$: the two lists $M_k,D_k$ have identity covariances on $T,E$ by (2), and the cross pairing $J$ is a nonzero scalar times an isometry between the planes. For the latter assertion the $T$ component of multiplication by $i$ on $T$ is skew-adjoint in dimension two, hence its squared length is a constant multiple of the squared length of the input. The complementary component therefore has the same property. The diagonal term $k=j$ also has equal squares by skew-symmetry.

It follows from (1) that $q_j\ge2\alpha$, i.e. $\cos(2\theta_j)\ge\sqrt5-2$. On this interval $u^2\le(\sqrt5-1)u-(\sqrt5-2)$, contradicting (3) after summation.

## 4. A linear direction for the means

At least four of the $K_j$ are nonzero. Since the matrix with columns $p_j\otimes K_j$ has rank at most three, a nonzero real-linear map $B\colon\mathbb R^2\to T$ has $K_j\cdot Bp_j=0$ everywhere. Where $K_j\ne0$, its perpendicular line is that of $M_j$. Thus the binary cubic $\det(V(p),Bp)$ vanishes at four directions and is identically zero. A rank-one $B$ would force all means onto its image line by the same polynomial identity, so $B$ is invertible. The two coordinates of $Bp$ are relatively prime, giving
$$
 M_j=t_j v_j,\quad v_j=Bp_j,\quad t_j=\gamma_j\ell(p_j),\quad
 K_j=w_j Rv_j,
$$
where $\ell$ is a real linear form and $R$ a quarter-turn on $T$. All $t_j$ are nonzero. The rows of $p_j\otimes K_j$ span the weighted quadratic evaluations $(w_j f(p_j))$, of dimension three. If $w_j=0$, the coordinate vector at $j$ would belong to the complementary four-space of rows of $p_j\otimes H_j$, giving $5|p_j|^2|H_j|^2=1$ by (2). This contradicts (1). Thus all $w_j\ne0$.

Identify $T$ with the complex plane as a Euclidean plane, so $v_j$ has complex coordinate $z_j=z(p_j)$ and $Rv_j$ has coordinate $iz_j$, with $z$ an invertible real-linear coordinate. The trace-free part of the $T$ block of (2) gives
$$
 \sum_j (t_j^2-w_j^2) z_j^2 p_j p_j^{\mathsf T}=0.
$$
The two quadratics $z^2,\bar z^2$ multiplied by all quadratics span the complex quartics, since they are coprime. By interpolation,
$$
 w_j^2=\gamma_j^2\ell(p_j)^2-\gamma_j L_0(p_j)
 \tag{5}
$$
for a real linear form $L_0$. The mixed block of (2) also gives $w_jH_j=\gamma_j C(p_j)$ for a plane-valued quadratic $C$ in $E$, since the components of $Rv$ times all quadratics span the cubics.

## 5. The odd Hermitian block

Choose orthonormal complex coordinates on the residual plane so that
$$
 T(z)=(A z,B\bar z),\qquad E(h)=(B h,-A\bar h),\qquad
 A,B\ge0,\quad A^2+B^2=1.
$$
Here $A,B$ are now scalar parameters. Indeed an oriented real orthonormal basis $e,f$ of $T$ has $\langle e,f\rangle=i\tau$; the model $T(1),T(i)$ realizes that Gram for $A^2-B^2=\tau$, so a unitary change suffices. The two displayed planes are real-orthogonal. Set $\sigma=2AB$. Use $h_j$ for the coordinate of $H_j$ in $E$ and use $C$ also for its complex polynomial in (5), so $w_jh_j=\gamma_j C(p_j)$. The real and imaginary parts of $C$ must be independent and have no common real linear factor. Otherwise the columns $p_j\otimes H_j$ would span dimension at most three. Consequently $C,\bar C$ are coprime: a common quadratic would make them proportional and a common linear divisor would divide both real quadratics, hence be real up to scale or give a common conjugate pair.

By the orthogonality of $\Psi$ in Section 1 every entry of $\Psi_j$ belongs to the complementary row space $(w_j f(p_j))$ of weighted quadratics, over the complex numbers for complex entries. Its upper right and upper left entries divided by $w_j$ therefore give a complex quadratic $U$ and a real quadratic $V_0$. Their values at the nodes satisfy
$$
 U=t z(i\sigma z-\tau h/w),\qquad V_0=\sigma t\operatorname{Re}(\bar z h/w).
 \tag{6}
$$
This follows by substituting $M=tT(z)$ and $D=wT(iz)+E(h)$ in $\Psi_j$.

If $\sigma\ne0$, (6) gives
$$
 \sigma\operatorname{Re}(\bar z^2 U)+\tau |z|^2 V_0=0
$$
as an identity of quartics by interpolation. Complexifying this identity shows $z\mid U$, since $z,\bar z$ are coprime. Write $U=zL$ for a complex linear form $L$. If $\tau=0$, then $L=i\sigma t z$ at every node. The linear map $L$ thus sends every sampled direction to the corresponding line of $iz$, so it is a constant real multiple of $iz$ (three directions suffice). This makes $t_j$ constant, impossible since $\sum t_j|z_j|^4=0$ by interpolation and all $t_j\ne0$.

Suppose $\sigma\tau\ne0$ and write $B_2=\operatorname{Re}(\bar z L)$. Then
$$
 B_2=-\tau t\gamma\operatorname{Re}(\bar z C)/w^2,\qquad
 \operatorname{Im}(\bar C L)=\sigma t\operatorname{Re}(\bar C z).
$$
Combining these equations using (5) gives, at each node,
$$
 \gamma\ell^2 B_2=L_0 B_2-(\tau/\sigma)\operatorname{Im}(\bar C L).
$$
The right hand side is the evaluation of a homogeneous cubic. Multiply by $\gamma B_2$ and sum. Its weighted sum vanishes by quintic interpolation, giving $\sum\gamma_j^2\ell(p_j)^2 B_2(p_j)^2=0$. Positivity over the reals now gives $B_2=0$ at every node, and hence $\operatorname{Re}(\bar z C)=0$. This last identity of cubics forces $C$ to be $iz$ times a real linear form, contradicting coprimality.

It remains to consider $\sigma=0$, where $T$ is a complex line. Now $U=-\tau t z h/w$, so $\operatorname{Im}(\bar C\bar z U)=0$ at every node, hence identically by degree five. Here $U$ is not zero, since some $H_j$ is nonzero. Thus
$$
 (\bar z\bar C) U=(z C)\bar U .
$$
The cubics $z C,\bar z\bar C$ must have a common factor, or the first would divide the quadratic $U$. By the two coprimality assertions this means $C=\bar z L$ for a complex linear form $L$. The forms $L,\bar L$ are independent since $C,\bar C$ are coprime. Cancelling $z\bar z$ in the identity gives $U=L\ell_1$ with $\ell_1$ real linear. Substitution in (6) gives
$$
 \ell_1 w^2=-\tau t\gamma |z|^2,\quad
 \gamma\ell(\ell\ell_1+\tau |z|^2)=L_0\ell_1 .
$$
Cancelling $L$ at the nodes is valid because it has no real zero direction. Multiply the last equality by $\gamma\ell(\ell\ell_1+\tau|z|^2)$ and sum. The right hand side again has weight $\gamma$ times a quintic. Thus $\ell\ell_1+\tau|z|^2$ vanishes at all seven points and hence identically, impossible on the real kernel of $\ell$.

This excludes dimension two. Dimension three is the only remaining possibility. The coefficient map of the quadratic $V$ in (4) must now be invertible. Three different binary quadratic evaluations are independent, proving the conic assertion.

## 6. A constraint in the remaining dimension

The seven half-differences span the residual real four-space. Otherwise choose a nonzero $y$ perpendicular to all $D_j$. Then $g_j=y\cdot M_j$ gives a nonzero list by (2). Let $W$ be the orthogonal complement of evaluations of $\mathcal H_3$. The rows of the means span $W$, hence $g\in W$. With $A(p)=p_1^2-p_2^2$ and $B(p)=p_1p_2$, the trace-free part of the anchor factor in (2), applied to $y$, gives $A g,B g\in W^\perp$. Write $A g=P$ and $B g=Q$ on the nodes for homogeneous cubics. Then $A Q=B P$ identically by degree five. Since $A,B$ are coprime with no common projective zero, $g$ is the evaluation of a homogeneous linear form. Multiplication by $p_1^2/\alpha+p_2^2/\beta=1$ on the nodes gives $g\in W^\perp$, impossible.

Identify $T$ now with an oriented Euclidean three-space and write $H_j=h_j e$ for a fixed unit vector on the one-dimensional complement. As in Section 4, a nonzero linear map $B\colon\mathbb R^2\to T$ obeys $K_j\cdot Bp_j=0$: the rows of $p_j\otimes K_j$ lie in the five-space perpendicular to the rows of $p_j\otimes H_j$, and there are six rows. Its image lies in $T$ by construction. Thus at every label for which $V(p_j)$ and $Bp_j$ are independent,
$$
 K_j=\eta_j\mathcal C(p_j),\qquad
 \mathcal C(p)=V(p)\times Bp .
$$
This cubic is not identically zero by invertibility of the coefficient map of $V$; the three quadratic components of $V$ have no common linear factor. If there are no exceptional nodes and the quintics given by the components of $\mathcal C$ multiplied by all quadratics span $\mathcal H_5$, the mixed block of (2) gives $h_j\eta_j=\text{constant}\cdot\gamma_j$ for every $j$. Neither the rank of the means nor this constraint alone excludes seven paired phases.
