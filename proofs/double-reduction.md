# Two tripled levels and four doubled levels

Use the [six-level moments](six-levels.md) over the algebraic closure of $\mathbb F_3$, with bilinear form $H$ and $H(r,r)=-Q(r)$. Let $a,b$ be the two tripled levels and write $\mathcal D$ for the four doubled levels. Their polynomial is
$$
 P(X)=\prod_{d\in\mathcal D}(X-d)=X^4-X^3+m X+m,\qquad m\ne0,
$$
by the signed moments. Put $A(x,y)=1+x+y-xy$ and $A=A(a,b)$. Columns $n_x=(1,x)^{\mathsf T}$ and $\xi_x=(-x,1)^{\mathsf T}$ satisfy $\xi_x^{\mathsf T}n_y=y-x$.

At each double write the two residual columns as $M_d\pm D_d$. Choose $V$ of size four by two so that
$$
 M_d=k_d V n_d,\quad k_d=\frac{d^2}{(d-a)(d-b)P'(d)} .
$$
Indeed $M_d$ is the negative of the sum of the two residual columns in characteristic three. Interpolation gives the same formula, with a minus sign, for the sums on the tripled levels, using $a^2/((a-b)P(a))$ and $b^2/((b-a)P(b))$. These two sums are nonzero since the three rows on one level are affinely independent. Let $D$ have columns $D_d$, and put
$$
 \delta_d=(1-a/d)(1-b/d),\quad \Delta=\operatorname{diag}(\delta_d),\quad
 S=V^{\mathsf T}HV,\qquad B=\sum_d\delta_d k_d^2 n_d n_d^{\mathsf T}.
$$
Use the second moments with weight $(1-a/l)(1-b/l)$ at a level $l$. Only doubles remain, and the sum of tensor squares of the two columns at $d$ is $-M_d M_d^{\mathsf T}-D_d D_d^{\mathsf T}$ in characteristic three. This gives
$$
 D\Delta D^{\mathsf T}H=A I-V B V^{\mathsf T}H .                \tag{1}
$$
In particular $X=D^{-1}V$ when defined satisfies
$$
 \Delta D^{\mathsf T}HV=X C,\qquad C=A I-BS .
 \tag{2}
$$
Each row of $XC$ annihilates $n_d$ at its corresponding $d$ since $H(D_d,M_d)=0$.

## 1. Compression modulo one triple sum

Suppose first $A\ne0$ and $D$ is invertible. Define
$$
 h_{a,d}=\frac{A(b,d)}{d-a},\qquad
 c_a=\sum_d\delta_d h_{a,d} k_d^2(d-a)^2,\qquad
 L_a=\operatorname{diag}(\delta_d h_{a,d}).
$$
Multiplying the two-factor moments by $(1-b/l)$ kills the level $b$. If $C_a$ denotes the sum of $rr^{\mathsf T}$ on level $a$, then
$$
 (1-b/a)C_a=-(1+b)H^{-1}+\sum_d(1-b/d)(D_dD_d^{\mathsf T}+M_dM_d^{\mathsf T}).
$$
Eliminate $H^{-1}$ by (1). The coefficient of the summand at $d$ becomes $a\delta_d h_{a,d}/A$. On the quotient by $\langle Vn_a\rangle$ the compressed $C_a$ has rank at most one. Indeed its three columns before taking tensor squares sum to zero after projection, and the sum of tensor squares of a zero-sum triple in characteristic three is the negative tensor square of the difference of two of them. The projected $M_d$ become $k_d(d-a)Ve_2$ with $e_2=(0,1)^{\mathsf T}$. Therefore, in $D$ coordinates, the compression of
$$
 L_a+c_a Xe_2 e_2^{\mathsf T}X^{\mathsf T}
$$
modulo $Xn_a$ has rank at most one.

If $L_a$ is nonsingular this forces $c_a\ne0$, since otherwise a nonsingular four-by-four form would lose at most two ranks on compression. The following identity is then necessary:
$$
 X^{\mathsf T}L_a^{-1}X=-c_a^{-1}\xi_a\xi_a^{\mathsf T}.       \tag{3}
$$
In fact let $U$ have size three by four with kernel $\langle Xn_a\rangle$. Write $Y=UL_a U^{\mathsf T}$ and $y=UXe_2$. The rank of $Y$ is at least two, hence exactly two, and $y$ belongs to its image. Thus $Xn_a$ is isotropic under $L_a^{-1}$ and $Xe_2$ pairs to zero with $Xn_a$ under the same form. Choose $z$ with $U^{\mathsf T}z=L_a^{-1}Xe_2$, so $Yz=y$. Factoring the rank-one change as $Y(I+c_a zy^{\mathsf T})$ gives $1+c_a y^{\mathsf T}z=0$. These three pairings in the basis $n_a,e_2$ are (3).

## 2. Isotropic sums

Set $\nu_b=(1-b,-1-b)^{\mathsf T}$. Row by row (2) gives $L_a^{-1}X C\nu_b=D^{\mathsf T}HVn_a$ since $\xi_d^{\mathsf T}\nu_b=-A(b,d)$ and $\xi_d^{\mathsf T} n_a=a-d$. Multiplying (3) by $C\nu_b$ yields
$$
 S n_a=-c_a^{-1}(\xi_a^{\mathsf T} C\nu_b)\xi_a .
$$
In particular $Vn_a$ is isotropic. The same argument applies with $a,b$ exchanged when $L_b$ is nonsingular.

Assume both are nonsingular. Write $Sn_a=q\xi_a$ and $Sn_b=-q\xi_b$ by symmetry. Since $d^3=m(1+d)/(1-d)$, one has
$$
 \delta_d k_d^2=\frac{1-d^2}{m d(d-a)(d-b)} .
$$
Write $w_d=(1-d^2)/(m d)$, $L=\sum w_d=1/m$ and $f_b=\sum w_d/(d-b)$. Thus
$$
 B\xi_a=f_b n_b+L e_2,\qquad c_a=(1-b)L+A(b,b) f_b .
$$
Since $\nu_b=(A(b,b)n_a-A n_b)/(b-a)$, the scalar equation $q c_a=-\xi_a^{\mathsf T}C\nu_b$ reads
$$
 q c_a=A^2+\frac{q}{b-a}\left[A(b,b)(L+(b-a)f_b)+A L\right].
$$
After cancellation, $q=A m(b-a)$. In particular $S$ is nonsingular and
$$
 n_d^{\mathsf T}S n_d=m A (d-a)(d-b),\qquad
 \delta_d Q(M_d)=A(d-1/d),\qquad Q(D_d)=d^2-d-1-\frac{A(d-1/d)}{\delta_d}.            \tag{4}
$$

## 3. No complementary levels involving a triple

We use the [absence of active levels](no-active-levels.md). First suppose $A(a,b)=0$. Between these triples the matrix of pairings $u_i w_j^{\mathsf T}$ and its entrywise reciprocal have rank at most two, by the opposite-product equation. The [three-direction argument](residual-complement.md#3-supports-of-the-level-relations) makes two of the $u$ rows on the first triple proportional or two of the $w$ rows on the second proportional. The opposite triple spans both residual coordinate planes by affine independence. Thus proportionality of either pair of rows forces inverse proportionality of the corresponding other rows by the opposite-product equation. Their residual matrices coincide, yielding an active level. This proves $A\ne0$.

Here $D$ may be singular. Suppose $A(b,r)=0$ for a doubled level $r$. Then $b=(r+1)/(r-1)$, $r=(b+1)/(b-1)$ and $A\ne0$. All the compression identities in Section 1 up to the change to $D$ coordinates hold without invertibility of $D$.

First $c_a\ne0$. Directly,
$$
 f_b=\sum_d\frac{1-d^2}{m d(d-b)}
 =\frac{1}{m}\left[-(b^{-1}-b)\frac{P'(b)}{P(b)}+b^{-1}-1\right]
 =\frac{b^2(1-b)}{m P(b)} .
$$
Thus $c_a=(1-b)L+A(b,b)f_b=(1-b^2)(b^2+m)/(mP(b))$. Neither $1$ nor $-1$ can have a nonzero finite partner. If $b^2=-m$, then
$$
 0=(b-1)^4 P\left(\frac{b+1}{b-1}\right)
   =-(b^3+1)-mb(b-1)^3=(b^2+b-1)^3
$$
forces $b=r$, impossible.

Omit the column $D_r$. The remaining three columns and $Ve_2$, projected modulo $Vn_a$, have rank at most two. Indeed their weighted sum of tensor squares has rank at most one by Section 1, with all four weights nonzero. A matrix of size three by four and rank three would give rank at least two by Sylvester's inequality. Thus the remaining three columns and both columns of $V$ lie in a space of dimension at most three. By (1) adjoining $D_r$ raises this to four. Apply (1) modulo the three-space to see that $D_r$ is orthogonal to that space and
$$
 H(D_r,D_r)=A/\delta_r,\qquad
 B_r=Q(D_r)=-A/\delta_r=r^2/(r^2+r-1).
$$

Since $H(M_r,D_r)=0$, the [internal double equation](six-levels.md) gives
$$
 K(M_r,D_r)^2=(r+B_r)^2+r^2=-B_r Q(M_r).
$$
Hence the two-by-two pairing matrix between the $u$ and $w$ parts of $M_r,D_r$ has determinant zero. In fact its diagonal entries are $Q(M_r),B_r$ and the off-diagonal entries are opposite with product $-K(M_r,D_r)^2$ in characteristic three. Thus the two labels on level $r$ share a $u$ or a $w$ direction. They share both: if the $u$ rows scale by $\rho$, the cross-product equation against each label at $b$ forces the pairings of their $w$ rows against all three $u$ rows at $b$ to scale by $1/\rho$. These three $u$ rows span, and the same argument applies after interchanging $u,w$.

The two labels on $r$ therefore have equal residual matrices $w_i^{\mathsf T}u_i$. Their difference is again an active relation, impossible. In particular both $L_a,L_b$ are nonsingular.

## 4. Singular $D$ when $A\ne0$, $m\ne-1$

Assume throughout this section and the next that $A\ne0$ and $m\ne-1$. In particular both $L_a,L_b$ are invertible. Let $T=\operatorname{im}V$ and $N=T^\perp$. Equation (1) gives $\operatorname{im}D+T=k^4$, so $\operatorname{rank}D\ge2$ if $k$ denotes the ground field. If $\dim T=1$ and $D$ is singular, its rank is three. Modulo $T$, the compressed $D L_a D^{\mathsf T}$ has rank at least two by Sylvester's inequality. This contradicts the triple compression of Section 1. Thus $V$ has rank two.

For every double $d$ we have $q_d=d^2-d-1\ne0$: otherwise $P(d)=(1+m)(d+1)$, impossible. We record two geometric facts.

* Suppose some double $d$ has $D_d\in N$ and $K(T,D_d)=0$. Then $F D_d\in N$ for the involution $F(u,w)=(u,-w)$ defining $K$. Each half of $D_d$ is nonzero since identical $u$ or $w$ rows within a level would give two equal original factors, so $D_d,F D_d$ span $N$. Thus $N$ and $T$ are $F$-stable. If $T$ contains both residuals of any double, $T$ contains a vector with both halves nonzero. Its two projections then each have dimension one. That double has equal residual matrices since the $u$ and $w$ directions are fixed and the trace $q_l$ is fixed. Two labels on a double with equal residual matrices have an active level in the [level-relation test](residual-complement.md). This contradicts [absence of active levels](no-active-levels.md). When $T$ contains a triple of residuals the one-dimensional projections directly contradict affine independence.
* If $K|_T=0$ and $T$ is nondegenerate, paired bases give $T=\{(t,t)\}$ and $N=\{(u,-u)\}$ as in [the six-level argument](six-levels.md). Interchanging $u,w$ fixes the two anchor dyads in residual coordinates, fixes all residuals in $T$, and exchanges both partners of each double with $D_d\in N$. If this accounts for nine or more dyads, [nine-common rigidity](nine-common.md) gives a permutation of the whole exterior list. The permutation is an involution since the row normalization fixes the factors of every dyad and the operation on the residual coordinates is an involution. Composing with the commuting interchange of the anchors gives an involution $\pi$ taking $G$ to its transpose up to diagonal gauge.

For clarity, such a $\pi$ is impossible here. Full rank factorization produces an invertible $J$ and nonzero scalars $c_i$ with $x_{\pi i}=c_i^{-1}y_i^{\mathsf T}J$, $y_{\pi i}=c_i J^{-1}x_i^{\mathsf T}$. On the dyad basis this is $P\mapsto J^{-1}P^{\mathsf T}J$. Squaring gives $J^{\mathsf T}=\pm J$, and the negative choice would make $G_{i,\pi i}=0$. The negative eigenspace therefore has dimension six (the matrices $P$ with $JP$ alternating). Hence there are six transpositions on the dyad basis and four fixed labels. Rescale each fixed pair of factors reciprocally to have $x_i=y_i^{\mathsf T}J$. Their Gram block is symmetric, with off-diagonal entries squaring to $-1$. This gives a [quartet over the nine-element field](rational-quartet.md). The reference arrays have [nine or eleven levels](../checks/two_anchor.py) at every edge.

### Rank three

A nonzero left kernel vector of $D$ lies in $HT$ by (1), so $D^{\mathsf T}HV$ has rank one. Its row at $d$ is a multiple of $\xi_d^{\mathsf T}$. Thus there is exactly one nonzero row, at a label $r$. Multiplying (1) on the right by $V$ gives $D_r\in T$. The other three $D_d$ span $N$. The nonzero vector $M_r$ annihilates all four columns of $D$. If $M_r,D_r$ were proportional then both would be isotropic since $H(M_r,D_r)=0$. This gives $q_r=Q(M_r)+Q(D_r)=0$. But $r^2=r+1$ implies $P(r)=(1+m)(r+1)$, impossible. Thus $M_r,D_r$ are independent.

Suppose $K|_T\ne0$. At least one of the three remaining means $M_d$ is proportional to neither $M_r+D_r$ nor $M_r-D_r$, since the three means have distinct directions. Write $v$ for either residual on $r$. Then $K(v,M_d)\ne0$ and $H(v,D_d)=0$. Subtracting the two skew-square equations against the two signs at $d$ gives $K(v,M_d)K(v,D_d)=0$. Thus $K(T,D_d)=0$. The first geometric fact gives an active double at $r$.

If $K|_T=0$ and $T$ is degenerate, then $T=\langle M_r,D_r\rangle$, and $M_r$ already annihilates $D_r$. Since $D_r\notin N$, the diagonal Gram matrix in this basis has nonzero second entry. Thus $Q(M_r)=0$. The internal equation $K(M_r,D_r)^2=(r+Q(D_r))^2+r^2$ forces $(r^2+1)^2=0$, so $m=-1$. In the nondegenerate case the second geometric fact applies to the two anchors and all eight double labels.

### Rank two

Now $\operatorname{im}D$ and $T$ are complementary, so (1) gives $D^{\mathsf T}HV=0$ and $BS=A I_2$. In detail, apply (1) to $V$ and use complementarity to see $D\Delta D^{\mathsf T}HV=0$. Since $D\Delta D^{\mathsf T}$ has rank two by (1), its kernel equals $\ker D^{\mathsf T}$. Thus $\operatorname{im}D=N$ and both $T,N$ are nondegenerate. As above, $K|_T=0$ gives the forbidden transpose involution.

Assume $K|_T\ne0$. If $c_a\ne0$, the compression modulo $Vn_a$ in Section 1 splits into a nonzero rank-one term on the quotient of $T$ and the block on $N$. Consequently the latter vanishes. The three residual columns on $a$ have constant $N$ part, since this part sums to zero and the sum of its tensor squares vanishes. The uncompressed formula for $C_a$ has no mixed $T,N$ block, so the constant part is zero by the nonzero sum of the three columns. Thus the whole triple is in $T$. Choose a double $d$ for which $M_d$ is proportional to none of these three residuals. The same skew-square subtraction gives $K(T,D_d)=0$, impossible by the first geometric fact. Hence $c_a=c_b=0$.

## 5. The remaining rank-two case

Retain the notation at the end of Section 4, with $c_a=c_b=0$. Define the scalars
$$
 F_d=\delta_d(2Q(M_d)-q_d),\qquad S=A B^{-1}.
$$
By the formula for $c_a$, each of $a,b$ is either $\pm1$ or a square root of $-m$.

### A matching condition

For two vectors $v,w$ let $[v,w]$ denote the determinant of their two-by-two $H$ Gram matrix. On each plane $T,N$ we have
$$
 K(v,w)^2=-\kappa [v,w]
$$
with the same $\kappa\ne0$ on both planes. Indeed the diagonal blocks of the involution $F(u,w)=(u,-w)$ are skew-adjoint for the two nondegenerate forms. Each has trace zero and its square is scalar. The scalars agree by taking the two diagonal-block traces in $F^2=I$, since the two cross products have equal trace. The displayed formula follows by taking the determinant of the alternating pairing on a basis. Nonvanishing follows from $K|_T\ne0$.

For every double $d$ the projection $R D_d$ of $F D_d$ to $T$ is nonzero. Otherwise $N$ contains $D_d,F D_d$, making both $N,T$ stable under $F$. Since each $D_d$ has two nonzero halves, $N$ would be a pair of mutually dual coordinate lines, as would $T$. In paired bases $T$ uses the first coordinate in each half and $N$ the second. Conjugation of the original dyads by $\operatorname{diag}(1,1,1,-1)$ would then fix the two anchors and exchange the partners of all four doubles. By [nine common dyads](nine-common.md) this is a symmetry of the whole set. Its negative eigenspace on matrices has dimension six, so there are six transpositions on the sixteen dyads. Each fixed dyad has zero last diagonal entry because its two factors have nonzero anchor coordinates. On a moved dyad with last diagonal entry $\beta$, the overlap with its mate gives $(1-2\beta)^2=-1$. The sum of twelve such $\beta$ lies in $\mathbb F_3\sqrt{-1}$, contrary to $\sum P_j=I$.

Call a pair $d,e$ exceptional if $[D_d,D_e]\ne[M_d,M_e]$. Write
$$
 K(M_d+s D_d,M_e+t D_e)=k_{00}+s k_{10}+t k_{01}+st k_{11}
$$
for $s,t=\pm1$. In the skew-square equation the right side depends only on $st$ since $T\perp N$. Thus
$$
 k_{00}k_{10}+k_{11}k_{01}=k_{00}k_{01}+k_{11}k_{10}=0.
$$
For an exceptional pair, $k_{00}^2\ne k_{11}^2$, hence $k_{10}=k_{01}=0$. Equivalently $R D_d$ is orthogonal to $M_e$ and $R D_e$ to $M_d$. The $M_e$ occupy distinct directions. Hence the exceptional pairs form a matching.

Equation (1) on the two summands gives $\sum_d\delta_d D_d D_d^{\mathsf T}H=A I_N$ on $N$ and the corresponding identity with $M_d$ on $T$. Consequently
$$
 \sum_{e\ne d}\delta_d\delta_e\big([D_d,D_e]-[M_d,M_e]\big)=A F_d.
 \tag{5}
$$
Indeed the weighted sum of the Gram determinants of one fixed vector against its plane's list is $A$ times its squared norm, by the plane identity and its trace. Thus unmatched labels have $F_d=0$ and matched labels have the same nonzero value within each pair. The two plane traces give $\sum F_d=0$. It follows that the four $F_d$ are all zero or are $w,w,-w,-w$.

### Scalar elimination

Define $J(Z)=\prod_d(Z-F_d)=Z^4+J_2 Z^2+J_1 Z+J_0$. We require
$$
 J_1=0,\qquad J_2^2-4J_0=0.
$$
It suffices to treat $(a,b,m)=(1,-1,t),(1,t,-t^2),(t,-t,-t^2)$ up to order and exchanging anchors. The latter replaces every level $l$ by $-1/l$ and $m$ by $1/m$. In the residual formula take $u'_i=u_i/l$, $w'_i=-w_i/l$ on that level. In particular the ranks and orthogonal splitting used here are unchanged.

Here are explicit instructions for checking the polynomial identities. With $f_x=x^2(1-x)/(mP(x))$ put
$$
 B=\frac1{a-b}
 \begin{pmatrix}
 f_a-f_b & af_a-bf_b\\
 af_a-bf_b & a^2f_a-b^2f_b
 \end{pmatrix}
 +\begin{pmatrix}0&0\\0&1/m\end{pmatrix}.
$$
This is its defining sum by partial fractions. Form
$$
 F(X)=\frac{1-X^2}{m X(X-a)(X-b)} A n_X^{\mathsf T}B^{-1}n_X
       -\frac{(X-a)(X-b)}{X^2}(X^2-X-1).
$$
It equals $F_d$ at $X=d$. Writing $F=N/U$, take $\operatorname{Res}_X(P(X),U(X)Z-N(X))$ and divide by its coefficient of $Z^4$. Equivalently compute the characteristic polynomial of multiplication by $F$ modulo $P$. The only original denominators are nonzero by distinctness, $m\ne0$ and invertibility of $B$.

* For $(1,-1,t)$, $t(J_2^2-4J_0)=-(t-1)^2$.
* For $(1,t,-t^2)$, put $u=t^4 J_1$, $v=t^3(J_2^2-4J_0)$. Substitution gives
$$
 \begin{aligned}
 u&=-t^9+t^7-t^6-t^4+t^3+t^2-1,\\
 v&=-t^9-t^8+t^7-t^4-t^3-t^2+t-1,\\
 1&=(t^8-t^4)u+(-t^8+t^7-t^6+t^5-t^4-t^3-t-1)v.
 \end{aligned}
$$
* For $(t,-t,-t^2)$, put $u=t^6J_1$, $v=t^6(J_2^2-4J_0)$. Then
$$
 \begin{aligned}
 u&=-t^{18}+t^{16}-t^{12}+t^{10}+t^8-t^6+t^2-1,\\
 v&=-t^{20}+t^{18}+t^{16}+t^{14}-t^{12}-t^{10}-t^8+t^6+t^4+t^2-1,\\
 1&=(-t^{18}-t^{16}+t^{14}+t^{12}-t^{10}-t^8-t^6+1)u
       +(t^{16}+t^{14}-t^8-t^2+1)v .
 \end{aligned}
$$

The only remaining triple of parameters is $(1,-1,1)$. Now $A=-1$, $n_d^{\mathsf T}S n_d=-q_d$, $\delta_d k_d^2=-1/d$ and $\det S=1$. Reducing modulo $P(d)=0$ yields
$$
 F_d=1+d-1/d,\qquad F_d^2=-1,\qquad
 \delta_d Q(M_d)=-1-F_d,\quad \delta_d Q(D_d)=-1+F_d.
$$
So every double has an exceptional partner. For a matched pair $d,e$, equality $F_d=F_e=w$ gives $de=-1$ and $d+e=w-1$. Hence
$$
 \delta_d\delta_e[M_d,M_e]=(\delta_d k_d^2)(\delta_e k_e^2)(e-d)^2\det S
 =\frac{(d-e)^2}{de}=-(w-1)^2-1=-1-w.
$$
The map $R$ above carries $D_d,D_e$ to the lines in $T$ perpendicular to $M_e,M_d$ respectively. It is invertible, since these two lines are distinct. It is also a similarity: its Gram pullback is $(\kappa-1)H|_N$ by skew-adjointness, the diagonal block square and $F^2=I$. Taking both perpendiculars in $T$ preserves the ratio of a Gram determinant to the product of the two squared norms. Indeed in an orthogonal basis normalized over the algebraic closure, a quarter turn carries every line to its perpendicular. Therefore
$$
 \frac{[D_d,D_e]}{[M_d,M_e]}
 =\frac{Q(D_d)Q(D_e)}{Q(M_d)Q(M_e)}
 =\left(\frac{1-w}{1+w}\right)^2=-1.
$$
Now (5) gives $-1-w=-w$, the final contradiction.

## Verification

[The weighted mean, the exceptional-pair cancellation, the two Bézout identities and the final ratio](../lean/Sic4/DoubleReduction.lean) have Lean proofs. The [rank-two checker](../checks/singular_doubles.py) computes the three characteristic polynomials by multiplication in a four-dimensional algebra. The [independent-difference argument](independent-doubles.md) treats the remaining case.
