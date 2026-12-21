# Low ranks in an edge with seven doubled levels

Work over $k=\overline{\mathbb F}_3$ in [two-anchor coordinates](two-anchor-recovery.md). Assume the fourteen exterior labels fall into seven pairs, one at each distinct value $l$ of $\lambda$. The [scalar moments](seven-levels.md) give the monic polynomial of the levels
$$
 P(X)=X^7-X^6+uX^4+vX^3+cX+c,\qquad c\ne0.
$$
Write $z_l=1/l$, $Z=\operatorname{diag}(z_l)$. We use the residual columns $r=(u_r,w_r)^{\mathsf T}$ with quadratic form $Q(r)=u_rw_r^{\mathsf T}$, polar form $H$, involution $F(u_r,w_r)=(u_r,-w_r)$ and alternating form $K(x,y)=H(Fx,y)$ of [the six-level argument](six-levels.md). Here a column consists of the two residual rows stacked after transposition. On a level $l$ write $r_l^\pm=M_l\pm D_l$, and put $M=(M_l)_l$, $D=(D_l)_l$.

**Theorem.** The seven half-differences $D_l$ span the four-space. The means span a three-space and their projective points lie on a nonsingular conic.

## 1. Moments

No mean vanishes, since opposite residuals have equal residual matrices $w_r^{\mathsf T}u_r$, contrary to [absence of active levels](no-active-levels.md). Neither half of $D_l$ is zero, since two identical rows or columns of original factors are impossible. We have
$$
 H(D_l,M_l)=0,\qquad
 MZ^jM^{\mathsf T}H+DZ^jD^{\mathsf T}H=\epsilon_j I,\quad
 (\epsilon_0,\epsilon_1,\epsilon_2)=(1,-1,-1).
 \tag{1}
$$
This follows by comparing $Q(r_l^\pm)$ and using the second moments with $2=-1$.

The matrix $M$ has all rows in
$$
 W=\langle 1,\lambda,z,z^2\rangle^\perp\subset k^7,
$$
where functions are on the seven distinct levels and orthogonality is the ordinary dot product. This is the one-factor identity. By interpolation,
$$
 M_l=k_l V n_l,\qquad k_l=l^2/P'(l),\qquad n_l=(1,l,l^2)^{\mathsf T}
 \tag{2}
$$
for a four-by-three matrix $V$. Indeed $\sum_l l^j/P'(l)=0$ for $0\le j\le5$, and the three columns of the interpolation matrix are independent. Set $T=\operatorname{im}V$, $N=T^\perp$ for the form $H$. In particular $T+\operatorname{im}D=k^4$ by (1).

Put $\alpha=u-v$, $\beta=(u+v)/c$, $\delta=c+v^2-u^2$. The polynomial
$$
 B(X)=(u+v)^2-\big((u+v)X^3+c+u(u+v)\big)(1-X)
$$
satisfies $B P'\equiv c\delta\bmod P$, using $P+(1-X)P'=(u+v)X^3-c$. If $\delta=0$, then $u+v\ne0$ and $B$ of degree four would vanish on seven roots by separability. Hence $\delta\ne0$. Taking the coefficient of $X^6$ in the remainder of $X^jB$ modulo $P$ gives, by interpolation,
$$
 \delta\left(\sum_l\frac{l^j}{P'(l)^2}\right)_{j=0}^8
 =(0,0,\beta,0,0,1,0,0,\alpha).
$$
Consequently the matrices $B_j=\sum_l z_l^j k_l^2 n_l n_l^{\mathsf T}$ satisfy
$$
 \delta B_0=\begin{pmatrix}0&1&0\\1&0&0\\0&0&\alpha\end{pmatrix},
 \quad\delta B_1=\begin{pmatrix}0&0&1\\0&1&0\\1&0&0\end{pmatrix},
 \quad\delta B_2=\begin{pmatrix}\beta&0&0\\0&0&1\\0&1&0\end{pmatrix}.
$$
Writing $L_i=B_0+B_i$ for $i=1,2$ gives the determinant
$$
 \delta^3\det(L_1+t L_2)
 =-(1+\alpha)+(\alpha\beta-1)(t+t^2)-(\alpha+\beta)t^3,
 \qquad 1-\alpha\beta=\delta/c\ne0 .
 \tag{3}
$$

## 2. Two geometric exclusions

For later use suppose $T,N$ are complementary planes. Call a level internal if $D_l\in T$ and external if $D_l\in N$. Assume every level is internal or external. Both kinds refer to the half-differences alone.

If $K|_T=0$, paired coordinates put $T=\{(t,t)\}$ and $N=\{(x,-x)\}$ as in [the six-level proof](six-levels.md). Switching $u,w$ fixes the residuals of the internal levels and exchanges the two labels at every external level. The [companion formula](two-anchor-recovery.md) gives an involution taking the Gram array to its transpose up to diagonal gauge (also exchange the anchors). Such an involution yields a quartet over $\mathbb F_9$ by [the transpose argument](double-reduction.md), impossible by [quartet recognition](rational-quartet.md) and the [reference counts](../checks/two_anchor.py).

Now suppose $K|_T\ne0$. Assume some external level $e$ and two linearly independent internal residuals $r,s$ have directions different from that of $M_e$. For $r$ the opposite-product identities read
$$
  K(r,M_e\pm D_e)^2=(A(l,e)-H(r,M_e))^2+le,
$$
where $l$ is its level and $A(l,e)=1+l+e-le$. Since $K(r,M_e)\ne0$, both signs force $K(r,D_e)=0$. Likewise $K(s,D_e)=0$. Hence $F D_e\in N$. But $D_e,F D_e$ are independent by their two nonzero halves. Thus both planes are $F$-stable. The two coordinate projections of $T$ are then both one-dimensional since $T$ contains an internal residual with both halves nonzero. The two original residuals on any internal level have proportional $u$ rows and proportional $w$ rows, hence equal residual matrices by their equal nonzero trace. In detail the trace cannot be zero since on $T$ the pairing between the two coordinate lines is nondegenerate. This contradicts absence of active levels.

## 3. The ranks of the half-differences

The case $\dim T=1$ is impossible. Otherwise $M_l=t_l M_*$ with $t_l\ne0$. Every $D_l$ lies in $N=M_*^\perp$, and (1) forces the $D_l$ to span $N$ with $M_*$ nonisotropic. Since $FM_*\in N$ is nonisotropic, there is some $d$ with $K(M_*,D_d)\ne0$. In the skew-square equation between levels $d,e$ the right side is invariant under negating both signs since all means are orthogonal to the half-differences. In the square on the left the constant term before squaring is $K(M_d,M_e)=0$. Equating coefficients of the single signs therefore gives $K(M_e,D_d)K(D_d,D_e)=0$. Thus $D_d$ lies in the radical of $K|_N$, namely $\langle FM_*\rangle$. Both residual matrices at $d$ are equal since their $u$ and $w$ rows are scaled reciprocally between the two labels. This is again impossible.

If $\dim T=3$ and $D$ does not span, take $0\ne y\in(\operatorname{im}D)^\perp$. Then $g=M^{\mathsf T}Hy\ne0$. The rows of $M$ span $W$. By (1), $(1+z)g$ and $(1+z^2)g$ belong to $W^\perp$. For polynomials $p,q$ of degree at most three,
$$
 l(l+1)g_l=p(l),\qquad (l^2+1)g_l=q(l).
$$
Thus $(X^2+1)p(X)=X(X+1)q(X)$ identically by interpolation. The factors are coprime, so $g$ is a linear polynomial in $l$, including at roots of either denominator. This contradicts $g\in W$ since the dot product on $\langle1,\lambda,z\rangle$ is nondegenerate by the scalar moments.

It remains to consider $\dim T=2$. If $D$ has rank two, its image and $T$ are complementary by (1). From the equation at $j=0$, $MM^{\mathsf T}H$ and $DD^{\mathsf T}H$ are the respective projections, so $\operatorname{im}D=N$. The equations at $j=1,2$ give $V L_i V^{\mathsf T}=0$ for $i=1,2$. Hence every member of (3) vanishes as a bilinear form on the two-plane $\operatorname{im}V^{\mathsf T}$, impossible for a regular three-dimensional pencil.

Suppose $D$ has rank three. Take $0\ne y\in(\operatorname{im}D)^\perp$ and $g=V^{\mathsf T}Hy\ne0$. Then $V L_i g=0$ for $i=1,2$. Since $\ker V$ is one-dimensional, some member of (3) has $g$ in its kernel. The corresponding determinant root is multiple: at rank two the adjugate is a multiple of $gg^{\mathsf T}$ and $g^{\mathsf T}L_i g=0$; at smaller rank the adjugate vanishes. The quadratic coefficient in (3) excludes a multiple root at infinity. Its derivative gives $t=1$. Substitution gives $\alpha-\beta-\alpha\beta=0$ and
$$
 g\ \propto\ (-1-\alpha,1-\alpha,1)^{\mathsf T},\qquad
 H(y,y)=g^{\mathsf T}B_0g\ne0 .
$$
Indeed the first two equations of $(L_1+L_2)g=0$ give the direction displayed. For that representative the norm is $(1+\alpha-\alpha^2)/\delta$, nonzero since $\beta=\alpha/(1+\alpha)$ and $1-\alpha\beta\ne0$.

By (1), $y\in T$. Choose $v\in T$ perpendicular to $y$ and independent of it. Write $M_l=k_l(g_1(l)y+h(l)v)$ with polynomials of degree at most two. Except at the at most two zeros of $h$, $D_l$ is perpendicular to $T$. Since the $D_l$ have rank three, at least one $D_l$ is not in $N$. The vectors
$$
 \sum_l z_l^j D_l H(D_l,v)\quad(j=0,1)
$$
belong to $T$ by (1). Separating at most two nonzero terms shows that each $D_l$ outside $N$ lies in $T$. In particular $H(v,v)\ne0$, $T,N$ are complementary, and each internal level has $M_l$ proportional to $y$ and $D_l$ proportional to $v$. Its two residuals are independent. Among at least five external levels the mean directions have multiplicity at most two by (2). Thus some external mean avoids both internal residual directions. Section 2 gives the contradiction.

## 4. A mean pencil of degree two is impossible

Suppose $\dim T=2$ and let $U:k^2\to T$ be a basis matrix. By (2) write $M_l=k_l U(f(l),g(l))^{\mathsf T}$ with independent polynomials $f,g$ of degree at most two. We will show that their degree-two homogenizations have a common factor. Assume the contrary.

Write
$$
 D_l^{\mathsf T}HU=\eta_l(-g(l),f(l)),\qquad
 I=\{l\mid\eta_l\ne0\},\qquad r=|I|.
$$
The rank of $D$ gives $r\ge2$. For $v\in N$ put $y_l(v)=H(D_l,v)$. By (1),
$$
 \sum_l z_l^j\eta_l y_l(v)(-g(l),f(l))=0,\qquad j=0,1,2.
$$
The products of $f,g$ by arbitrary quadratics span every polynomial of degree at most four. The kernel in the six-dimensional coefficient space consists only of scalar multiples of the relation $(g,-f)$, by coprimality including at infinity. Thus
$$
 \sum_{l\in I}\eta_l y_l(v)l^{-2}p(l)=0
 \quad(\deg p\le4).
 \tag{4}
$$
If $r=7$, the nullspace in (4) for the weighted lists $(\eta_l y_l(v)l^{-2})$ has basis $1/P'(l),l/P'(l)$ by interpolation. The space of sequences $y(v)$ has dimension two since $D$ spans. It must therefore have a basis $h,\lambda h$ with $h_l=k_l/\eta_l$. The dot product on this space and its two weighted forms satisfy $(z^j x,y)=-(x,y)$ for $j=1,2$ by (1). From $z(\lambda h)=h$ we get $(h,y)=-(\lambda h,y)$ and $-(h,y)=-(\lambda h,y)$, so the dot product on the space vanishes identically. Thus $H|_N=0$ and $N=T$. The two coordinates in $D_l^{\mathsf T}HU$ must now be constant linear combinations of $h_l,l h_l$. Their ratio implies a polynomial relation between $f$ and $g$ with linear coefficients, by interpolation on seven labels. This contradicts coprimality of the homogeneous quadratics.

If $r=6$, the nullspace in (4) has dimension one. Some nonzero $v\in N$ gives $y(v)$ supported at the one omitted level. Its evaluation on the fourteen residuals is a nonzero vector supported on a single level, impossible by [the weighted identities](three-space.md).

If $r\le5$, all $y_l(v)$ with $l\in I$ vanish, so $D_l\in T$ on $I$ and $D_l\in N$ elsewhere. Since $D$ spans, the two planes are complementary. Every internal pair now has independent residuals. Otherwise the two residuals would be proportional. Their $u$ and $w$ parts would both be proportional, giving equal residual matrices by the common trace, unless that trace vanishes. In the zero-trace case both cross terms also vanish, giving opposite entries equal to one, impossible.

If $r=2$, at least five external levels occupy at least three mean directions, giving the two independent internal residuals required in Section 2. If $r\ge3$, choose any external level $e$. Its mean direction can contain at most two of the internal residuals by [incidence](two-anchor-recovery.md#1-the-residual-coordinates): a specified pair of residual directions can occur at most twice. Hence one internal pair avoids that direction altogether. Section 2 concludes the proof.

After removing the common factor the two independent homogeneous forms are linear. In particular in the dimension-two case the means have the form
$$
 M_l=k_l h(l)U n_l',\qquad n_l'=(1,l)^{\mathsf T}
$$
for a basis matrix $U$ of $T$ and a polynomial $h$ of degree at most one with no zero among the seven levels.

## 5. The linear pencil and its moments

Continue with $\dim T=2$ and the linear pencil at the end of Section 4. Set
$$
 n'_l=(1,l)^{\mathsf T},\quad \xi_l=(-l,1)^{\mathsf T},\quad
 m_l=k_l h(l),\quad S=U^{\mathsf T}HU,\quad
 D_l^{\mathsf T}HU=\eta_l\xi_l^{\mathsf T}.
$$
We now show that all $\eta_l$ are nonzero. Put $I=\{l\mid\eta_l\ne0\}$ and $r=|I|$ again. Equation (4) holds with degree at most **three** instead of four using the new definition of $\eta_l$. Apply (1) with $v\in N$ and a column of $U$. The mean term vanishes, and the two coordinates of $D_l^{\mathsf T}HU$ give all powers from $-2$ to $1$, with no factor of $h$.

For $r\le4$ repeat the final argument of Section 4: all $D_l$ lie either in $T$ or in $N$, each internal pair is independent, and there are at least three external directions, contradicting Section 2. For $r=5$ the restricted sequences $y_l(v)=H(D_l,v)$ on $I$ span at most a line. Some nonzero residual function is then supported on at most two levels. If $r=6$, either the same argument applies, or the two-dimensional space of restrictions has a basis $h',\lambda h'$ by interpolation on six points. In this case two residual functions $r_1,r_2$ with these restricted values (and opposite signs on the two labels of each pair) give $zr_2-r_1$ supported on the omitted level.

Both are impossible. In the notation of [the residual complement](residual-complement.md), $\mathcal R$ is the residual function space and $\mathcal R+z\mathcal R$ is a direct sum. This sum contains no nonzero vector supported on a single level by [absence of active levels](no-active-levels.md). A vector of $\mathcal R$ supported on two levels can also be restricted to a single level within the sum by multiplying by a suitable affine function of $z$.

Thus $r=7$. Interpolation against the four powers gives
$$
 y_l(v)=\frac{k_l}{\eta_l}p_v(l)\qquad(v\in N)
 \tag{5}
$$
where $p_v$ has degree at most two. The two polynomials from any basis of $N$ are coprime after homogenization to degree two: a common factor would again give a basis $h',\lambda h'$, contradicting directness.

Write $C_j=\sum_l z_l^j m_l^2 n_l'(n_l')^{\mathsf T}$. Applying (1) to $U$ gives
$$
 DZ^j D^{\mathsf T}HU=U(\epsilon_j I-C_j S).
$$
Adding column one at $j+1$ to column two at $j$ cancels the left side since $z_l l=1$. The right side after cancellation of $U$ reads
$$
 \binom{\epsilon_{j+1}}{\epsilon_j}
 =\sum_l z_l^{j+1} H(M_l,M_l)n_l'\qquad(j=0,1).
$$
Consequently $\operatorname{tr}(C_jS)=\epsilon_j$ for $j=0,1,2$. On multiplying the matrix identity by $U^{\mathsf T}H$, the right side is
$$
 \epsilon_j S-S C_j S=(\det S)\operatorname{adj}C_j
$$
by the two-by-two identity, valid also for singular $S$. On the left we get $\sum_l z_l^j\eta_l^2 \xi_l\xi_l^{\mathsf T}$. Taking adjugates (linear in dimension two) gives
$$
 \sum_l z_l^j\eta_l^2 n_l'(n_l')^{\mathsf T}=(\det S) C_j.
 \tag{6}
$$
The differences $\eta_l^2-(\det S)m_l^2$ thus annihilate all powers from $-2$ through $2$. Interpolation gives
$$
 \eta_l^2=(\det S)m_l^2+k_l\ell(l),\qquad \deg\ell\le1 .
$$

Suppose $S$ singular. It has rank one by the trace identity, and $H|_N$ has rank one since $T,N$ have the same radical. Choose $v\in N$ with $H(v,v)\ne0$. Combining (5) with (1) gives
$$
 \epsilon_j H(v,v)=\sum_l\frac{l^{2-j}p_v(l)^2}{P'(l)\ell(l)},\qquad j=0,1,2.
$$
For constant $\ell$, the last sum vanishes at $j=2$. For nonconstant $\ell$ with root $s$, divide the numerator by $\ell$. The polynomial part has degree at most five so gives zero on summation. The three right sides are then proportional to $(s^2,s,1)$, incompatible with $(1,-1,-1)$ in characteristic three. Hence $T$ is nondegenerate.

## 6. An invertible moment matrix

Write $h(X)=a+bX$. Set $p(X)=(1,X)S(1,X)^{\mathsf T}$ with coefficient column $\mathbf p$ in ascending order. The trace identities and Section 1 give
$$
 C\mathbf p=\delta(-1,-1,1)^{\mathsf T},\qquad
 C=\delta\left[\sum_l z_l^2 m_l^2 l^{i+j}\right]_{i,j=0}^2
  =\begin{pmatrix}
  \beta a^2& b^2&-ab\\ b^2&-ab&a^2\\ -ab&a^2&\alpha b^2
  \end{pmatrix}.
$$
Let $A_0=a^3+\alpha b^3$ and $B_0'=\beta a^3+b^3$. Direct expansion gives $\det C=-A_0 B_0'$. The first and last entries of $\operatorname{adj}(C)(-1,-1,1)^{\mathsf T}$ are $(a+b)A_0$ and $(a-b)B_0'$. Since $\alpha\beta\ne1$, the two cubic factors cannot both vanish. If $A_0=0$ then $a=b$ and $\alpha=-1$, so $P(-1)=0$ and $h(-1)=0$. If $B_0'=0$ then $a=-b$ and $\beta=1$, so $P(1)=h(1)=0$. Either is impossible. Thus $C$ is invertible. We will also use the fact that if $b=0$, the quadratic coefficient of $p$ is nonzero.

## 7. A traceless operator preserving the mean plane

Call a function even if it takes the same value at both labels of every level. The even part of $\mathcal R+z\mathcal R$ lies in the span of $m,z m,\lambda m$ by the linear pencil. Together with $1,\lambda,z$ this projects to a space of dimension at most six in the seven-dimensional space of even functions. Hence the [three-dimensional complement](residual-complement.md) contains a nonzero even function. By its residual representation this function has the form $z_l u_r B w_r^{\mathsf T}$ with $B$ a nonzero traceless two-by-two matrix.

Define the $H$-self-adjoint operator $J(u,w)=(uB,wB^{\mathsf T})$ on the residual four-space, in row notation. Evenness gives $H(JM_l,D_l)=0$ at every level. Since $S$ is nonsingular, the two projections of $D_l$ are
$$
 D_{l,T}=\eta_l U S^{-1}\xi_l,\qquad
 D_{l,N}=\frac{k_l}{\eta_l}W(l),
$$
where $W$ has values in $N$ and degree at most two by (5). In any basis of $N$, its two coordinates are coprime homogeneous quadratics after homogenization. Thus
$$
 0=\eta_l^2 R(l)+k_l L(l),\qquad
 R(l)=H(JUn_l',U S^{-1}\xi_l),\quad L(l)=H(JUn_l',W(l))
$$
for polynomials $R,L$ of degrees at most two and three respectively. Multiply by $z_l^2 l^j$ for $j=0,1,2$ and sum. Each $L$ term gives zero by interpolation. The coefficient matrix of the three remaining equations is $(\det S) C/\delta$ by (6), so $R=0$. Then $L=0$ at seven roots and hence identically.

The identity $R=0$ says that the matrix $U^{\mathsf T}HJU S^{-1}$ is scalar since $(1,l)$ is a left eigenvector for every $l$. The identity $L=0$ gives a linear syzygy on the two coordinates of $W$, so both coefficients vanish by coprimality. Thus $JT\subseteq T$ and $J$ acts on $T$ by a scalar. Each eigenspace of $J$ has dimension at most two, since $B$ is a nonscalar two-by-two matrix. As $J$ commutes with $F$, this proves $F T=T$. Since $T$ is nondegenerate it consists of one line from each half, paired nontrivially. In suitable paired coordinates $T$ uses the first axis on each side and $N$ the second.

## 8. The sign equations

In the paired coordinates just obtained write
$$
 M_l=(a_l,0;b_l,0),\qquad D_l=r_l F M_l+(0,x_l;0,y_l).
$$
Indeed $D_{l,T}$ is orthogonal to $M_l$, hence proportional to $F M_l$ even if $M_l$ is isotropic. The scalar $r_l$ is nonzero since $\eta_l\ne0$. For distinct levels $l,n$ put $h_0=H(M_l,M_n)$, $k_0=K(M_l,M_n)$, $h_1=H(D_l,D_n)$ and $k_1=K(D_l,D_n)$. Here $k_0\ne0$ by the distinct mean directions. For signs $s,t=\pm1$ the opposite-product equation is
$$
 \big(k_0+(s r_l-t r_n)h_0+st k_1\big)^2
 =
 \big(A(l,n)-h_0-(s r_l-t r_n)k_0-st h_1\big)^2+ln .
$$
Equating the coefficients of $s,t$ separately gives
$$
 r_l A(l,n)k_0=r_n(h_0 k_1-k_0 h_1),\qquad
 r_n A(l,n)k_0=r_l(h_0 k_1-k_0 h_1).
$$
So $r_l^2=r_n^2$ whenever $A(l,n)\ne0$. Each level has at most one partner with $A=0$, so the square is common to all levels. By (1) at $j=0$ the sum of the $H$ norms of the $T$ parts of $D_l$ equals $2-\sum_l H(M_l,M_l)=1$. Since $H(FM_l,FM_l)=-H(M_l,M_l)$, the common square is $-1$. Order each pair so $r_l=i$ with $i^2=-1$.

Compare the two opposite-sign choices. With $A=A(l,n)$ they give
$$
 (A-x_l y_n\mp i a_l b_n)(A-x_n y_l\pm i a_n b_l)=-ln .
$$
Hence $a_n b_l(A-x_l y_n)=a_l b_n(A-x_n y_l)$. If $a_l=0$, then $b_l\ne0$ and $A-x_l y_n\ne0$ by the product equation. This would give $a_n=0$ for every $n\ne l$, impossible. Similarly $b_l\ne0$ on every level.

Write $a_l=m_l f(l)$, $b_l=m_l g(l)$ with independent polynomials $f,g$ of degree at most one. Cancelling the common factor $m_l m_n$ in the sign comparison gives
$$
 (x_l g(l))(y_n f(n))-(x_n g(n))(y_l f(l))
 = A(l,n)\big(f(n)g(l)-f(l)g(n)\big).
 \tag{7}
$$

The factor in parentheses on the right is a nonzero constant times $n-l$. All columns of the nonzero alternating matrix in (7) are therefore evaluations of polynomials of degree at most two. Its column space is spanned by the two lists $x_l g(l)$ and $y_l f(l)$, since nonvanishing gives rank two. Hence both lists are evaluations of quadratics, say $P_1(l),P_2(l)$.

On the other hand, $D_{l,T}=i F M_l$ gives $\eta_l$ a common nonzero multiple of $m_l$, since $U^{\mathsf T}H F U$ is an invertible alternating two-by-two matrix. By (5) there are coprime homogeneous quadratics $R_1,R_2$ with $x_l=R_1(l)/h(l)$, $y_l=R_2(l)/h(l)$, using affine notation. Thus
$$
 gR_1=hP_1,\qquad fR_2=hP_2
$$
as homogeneous cubics by interpolation at the seven levels. Since $R_1,R_2$ are coprime, the homogeneous linear form $h$ must be proportional to $f$ or $g$.

Finally $H(M_l,M_l)=-k_l^2 h(l)^2 f(l)g(l)$. In characteristic three a quartic formed from a cube of a linear form times a linear form has zero coefficient of $X^2$. Therefore $h^2 f g$ has this coefficient zero. But the moment list in Section 1 gives
$$
 \sum_l z_l H(M_l,M_l)=-\frac1\delta \operatorname{coeff}_{X^2}(h^2 f g)=0,
$$
contradicting Section 5. This excludes every mean plane. In the remaining case $\operatorname{rank}V=3$, formula (2) realizes the mean directions as seven distinct points of a nonsingular conic.

The [Lean module](../lean/Sic4/PairedRanks.lean) checks the inverse derivative identity, determinant pencil, trace compression and several of the scalar exclusions. The rank arguments above are written proofs.
