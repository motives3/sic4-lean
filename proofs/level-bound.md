# Projecting away a level of four labels

Work over $\overline{\mathbb F}_3$ with a rank-four, size-sixteen array $G$ of diagonal one and off-diagonal opposite products $-1$. Use any anchors $h,k$ in the [two-anchor coordinates](two-anchor-recovery.md), with residuals written as columns. Suppose $I$ consists of four exterior labels on the same level $a$ of $\lambda$. By [incidence](incidence.md) these are all labels of that level. Write $J$ for the ten other exterior labels.

**Theorem.** No such level exists. For every choice of anchors, each triangle product occurs at most three times among the fourteen exterior labels. Here $G_{hi}G_{ik}G_{kh}=-\lambda_i$ in the chosen dephasing.

## 1. Coordinates

Put $A(\lambda)=1+a+(1-a)\lambda$ and $b=A(a)=1-a-a^2$. We have $b\ne0$, for otherwise the principal block on $I$ would factor through dimension two, impossible by [incidence](incidence.md#five-labels-cannot-be-planar-on-both-sides). Also $A(\lambda)\ne0$ on $J$. Indeed, if $A(\lambda_j)=0$, then
$$
 \operatorname{tr}(\tau_i\tau_j)=-a\lambda_j,\qquad
 \operatorname{tr}\tau_i=a^2-a-1\quad(i\in I),\qquad \tau_i=w_i u_i^{\mathsf T}.
$$
The two trace forms are independent since $\tau_j$ has rank one. Thus the four matrices $\tau_i$ are affinely dependent, contrary to [absence of active levels](no-active-levels.md).

We will use the following paired row and column coordinates, represented by column lists:
$$
 p_i=(1,U_i,d_i),\quad q_i=(1,W_i,e_i),\qquad
 M=\operatorname{diag}(b^{-1},1,1,b^{-1}),\qquad
 D_i=v_i q_i p_i^{\mathsf T} M .
$$
For exterior labels put
$$
 U=u/A,\quad W=w/A,\quad d=e=(\lambda-a)/A,\quad v=A^2/\lambda .
$$
At $h,k$ put $U=W=0$ and $v=-a$. The ordered pairs $(d,e)$ are
$$
 ((1+a)/a,a-1),\qquad(a-1,(1+a)/a)
$$
respectively. These formulas follow by writing the upper two slots of the anchor factorization with pairing $B_0=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$. Use $(1,\lambda)$ on both sides for exterior labels, with the original factor $1/\lambda$ on the column. At $h,k$ the upper row slots are $(-1,1),(1,1)$, and the respective upper column slots are $(1,1),(-1,1)$. Now take the upper functionals $(1+a,1-a),(-a,1)$, whose Gram matrix for $B_0^{-1}$ is $bI_2$. Normalize both lists by their first entry and transfer the product of those entries to $v$.

Thus $D_i$ are the original dyads in a common basis. For all slots $r,s,t,l$ the [frame identities](incidence.md#frame-identities) read
$$
 \sum_i v_i p_{ir}q_{it}=M^{-1}_{rt},\qquad
 \sum_i v_i^2 p_{ir}p_{is}q_{it}q_{il}
 =-M^{-1}_{rt}M^{-1}_{sl}-M^{-1}_{rl}M^{-1}_{st}.
 \tag{1}
$$

## 2. A six-dimensional projection

Compress the dyads $D_i$ to their first three coordinates, obtaining matrices $C_i$. The twelve matrices with $i\notin I$ span dimension at least six. Indeed the full set of compressions spans the nine-dimensional matrix space since the dyads form a basis. The identity of size three is in the span of the twelve by (1), applied with one last slot from each side and two projected slots. In detail, $\sum_i v_i d_i e_i C_i=-bI_3$, with no contribution from $I$. But $\sum_i C_i=I_3$ as well, so the sum of the four remaining matrices is already in the span.

Put $N_i=U_i W_i^{\mathsf T}$ and $s_i=\operatorname{tr}N_i$. On the twelve labels we have
$$
 N_i-\tfrac12s_i I_2=\Psi(U_i,W_i)
 \tag{2}
$$
for a linear map $\Psi$ with no constant term. Indeed for any $r\in I$,
$$
 -1=\operatorname{tr}(D_r D_i)=v_r v_i(b^{-1}+U_r^{\mathsf T}W_i)(b^{-1}+U_i^{\mathsf T}W_r).
$$
All $v_r=b^2/a$ coincide. Subtracting these equations determines the trace pairings of $N_i$ against the differences of $N_r=U_r W_r^{\mathsf T}$. These differences span the traceless matrices by absence of active levels, since $N_r=b^{-2}\tau_r^{\mathsf T}$ on $I$. The trace pairing on traceless matrices is nondegenerate. In particular (2) follows, and rank at most one gives
$$
 s_i^2=-4\det\Psi(U_i,W_i).
 \tag{3}
$$
Consequently the six functions $1,U_1,U_2,W_1,W_2,s$ on the twelve labels are independent. Indeed all nine coordinate functions of $C_i/v_i$ are their linear combinations, and the projected matrices span dimension at least six. The two anchors have the same values of all six functions, so independence persists upon merging them into one point.

## 3. Isotropy

On the merged eleven points give label $j\in J$ weight $\omega_j=v_j^2d_j$ and give the anchor point weight
$$
 \omega_*=a^2((1+a)/a+a-1)=a(1+a^2).
$$
For summation against these weights, either $d$ or $e$ gives the same answer because the projected coordinates agree on the anchors. Taking just one last slot in the quartic identity (1) shows that the six functions of Section 2 are totally isotropic. Indeed all products of degree at most two in $U,W$ vanish under the weighted sum, as do the mixed cubics $U_rU_sW_t$ and $U_rW_sW_t$. The last required product $s^2$ is a quadratic by (3). The four labels in $I$ never contribute, since their last slots vanish.

If $a^2\ne-1$, all eleven weights are nonzero. A six-dimensional totally isotropic space in a nondegenerate eleven-space is impossible. It remains to exclude $a^2=-1$.

## 4. The remaining weights

Suppose $a^2=-1$. Write $m$ for summation on $J$, where $\omega=v^2d$ is everywhere nonzero. By (1),
$$
 m(\omega d\,U)=m(\omega d\,W)=0,\qquad
 m(\omega d\,UU^{\mathsf T})=m(\omega d\,WW^{\mathsf T})=0,\qquad
 m(\omega d\,UW^{\mathsf T})=-b I_2 .
 \tag{4}
$$
Indeed use two last slots, placing both on one side for pure quadratic terms. The two last slots on each anchor are opposites, so the product of the two row last slots against two column first slots in (1) gives $m(\omega d)=-2a^2(1-a)^2=-a$. The four coordinates of $U,W$ have nondegenerate Gram matrix for $\omega d$, with $1$ orthogonal to them. Thus $1,U_1,U_2,W_1,W_2$ are independent on $J$. By Section 3 their span $Z$ is its own perpendicular for the weighted form $\omega$, and all the products $U_r W_t$ belong to $Z$ by the mixed cubic identities.

The first identity of (1) using one last slot gives $v^{-1}\in Z$, since the anchor contributions cancel. Here
$$
 1/v=\frac{a+(1+a^2)d+(a^2-1)d^2}{b^2}=\frac{a+d^2}{b^2}.
$$
In particular $d^2\in Z$.

## 5. Repetition and lines

Write $P=(1,U)$ and $Q=(1,W)$ for the projected **vectors** in this section and the next, with indices denoting labels when needed. The projected products are the tensors $QP^{\mathsf T}$, which have the same span dimensions as the compressed dyads. By Section 4 their coordinate functions span $Z$ on $J$. We first show that each projected list consists of ten distinct projective points with no three collinear.

If two $P$ values agree on $J$, their $Q$ and $v$ also agree. Indeed for each $r\in I$ the nonzero factor $b^{-1}+U^{\mathsf T}W_r$ determines $v(b^{-1}+U_r^{\mathsf T}W)$ by the equation of Section 2. These four evaluations determine $(v,vW)$ by affine independence on triples. The converse follows by exchanging the two lists. A repeated point has at most two labels by triple independence of the full factors. Since $v$ determines $d^2$, two such labels have opposite $d$ values since equal $d$ would make their full rows proportional. Thus their weights $\omega$ are opposite.

Remove all repeated pairs. Each pair indicator belongs to $Z$ since it is perpendicular to $Z$ for $\omega$. If $2n$ singleton labels remain, their projected products therefore have rank $n$: the kernel of restricting $Z$ to the singleton labels is the span of the $5-n$ independent pair indicators.

We record two simple rank observations for these singleton labels.

* Any two projected products are independent and any three are independent. In fact the sum of two rank-one tensors with both coefficients nonzero has rank two because the two projected vectors on either side are independent.
* If some $P$ lie on a projective line, the total product rank is at least the rank on that line plus the rank of the $Q$ off it. Apply a defining linear form to the $P$ slot of the products. The same holds with the lists interchanged.

For $n=1,2$ the first observation contradicts rank $n$. For $n=3$ there are six singletons. At least one of the projected lists spans dimension three there, since otherwise the full rows and columns each have rank at most three on six labels, contrary to [incidence](incidence.md). Suppose $P$ spans dimension three. Its coordinate functions then span the full product space on these labels since $Q$ has a constant first coordinate. Multiplication by every coordinate of $Q$ preserves this space. Since these coordinates separate all six labels, their polynomials span all functions there by interpolation. This contradicts dimension three. The other choice is identical.

If $n=0$, let $\Pi=\operatorname{diag}(1,1,1,-1)$. Conjugation by $\Pi$ fixes the four dyads on $I$ and exchanges the two anchors and all five pairs. Therefore $2=\operatorname{tr}\Pi=\sum_i\operatorname{tr}(\Pi D_i)$ by the first frame identity. Each fixed label contributes $1$. On a moved label, rank one gives
$$
 (\operatorname{tr}(\Pi D_i))^2
 =\operatorname{tr}(\Pi D_i\Pi D_i)=-1 .
$$
Thus $2=4+c\sqrt{-1}$ for some $c\in\mathbb F_3$, impossible.

For $n=4$ a line containing at least three singleton $P$ would have at most one singleton outside it by the two rank observations, contradicting the seven-label incidence bound. Likewise for $Q$. But on any five points with neither list containing a collinear triple the products are independent. For a chosen label take the product of a linear form vanishing on two of the other $P$ and a linear form vanishing on the remaining two $Q$. This kills precisely the four other products. Hence rank four is impossible.

We have $n=5$. No line contains five or more $P$. Indeed a line contains at most six by incidence, so there are at least four outside it. Thus the product rank on the line is at most three by the second observation. The $Q$ on the line's labels span dimension three by five-label incidence, giving the same multiplication and interpolation contradiction as for $n=3$. Likewise no line contains five $Q$. If a line contains three or four $P$, the second observation forces the six or more remaining $Q$ onto a line, again impossible. This proves the assertion.

## 6. The two projections are projectively equivalent

Act by separate projectivities on the two lists. We may take the first four points of each list to be the three coordinate points and $(1,1,1)$. Write the fifth pair as $(x,y,z),(u,v,w)$. The entries of each triple are nonzero and pairwise distinct by Section 5.

The six off-diagonal entries of the projected products span dimension two as the labels vary, since the total rank is five and the first three products span the diagonal. Thus, writing the product with the first list as row index and the second as column index, the off-diagonal entries have the form $\alpha+\beta x_i u_j$ for $i\ne j$, using $(x_i)=(x,y,z)$ and $(u_j)=(u,v,w)$. These two generating lists are independent by distinctness. For labels four through ten the parameter $[\alpha:\beta]$ takes seven distinct values, since the off-diagonal entries determine all projective ratios of the first factor by using a shared column, and none of these entries vanish.

Rank one gives the cubic identity
$$
 (\alpha+\beta xv)(\alpha+\beta yw)(\alpha+\beta zu)
 =(\alpha+\beta xw)(\alpha+\beta zv)(\alpha+\beta yu)
$$
at all seven parameters, hence identically. By unique factorization and distinctness of the entries we get $xv=yu$, $yw=zv$ and $zu=xw$. Thus the fifth pair agrees projectively. All the off-diagonal products are now symmetric, so the two lists agree projectively throughout. In the original coordinates there is an invertible $T$ with $Q_j\parallel TP_j$ on $J$.

Let $e_0=(1,0,0)^{\mathsf T}$. By (4) and $m(\omega d)=-a\ne0$,
$$
 \sum_{j\in J}\omega_j d_j P_jP_j^{\mathsf T}=-a e_0e_0^{\mathsf T}.
$$
Hence $(Te_0)e_0^{\mathsf T}$ belongs to the span of $Q_jP_j^{\mathsf T}$ on $J$. On this span the four linear functionals
$$
 X\ \longmapsto\ (b^{-1},U_r^{\mathsf T})\, X\, (b^{-1},W_r^{\mathsf T})^{\mathsf T},\qquad r\in I,
$$
agree by the equal-product equations of Section 2. Applying them to $(Te_0)e_0^{\mathsf T}$ and using affine independence on triples of $U_r$ gives $Te_0\parallel e_0$. Thus $e_0e_0^{\mathsf T}$ is already in the projected product span on $J$. Both anchors contribute this very product, so adjoining them cannot increase the dimension from five to six. This contradicts Section 2 and proves the theorem.

## Consequence for the number of values

Together with the [seven-product bound](seven-products.md) and the [scalar possibilities](seven-levels.md), this forces seven doubles whenever exactly seven values occur. The means and half-differences then have [ranks three and four](half-differences.md), respectively.

The [Lean module](../lean/Sic4/PrincipalDescent.lean) covers the isotropic dimension bound, the trace and weight identities and one root comparison in the last step. The projection, incidence and case analysis are written arguments.
