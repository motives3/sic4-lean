# A rank-eight difference cannot have a repeated level

Use the notation of the [intersection test](intersection-test.md), writing $E=R+DR$ and marking the second realization with a prime. We need only the same level vector $\lambda$ and $\dim(Q\cap Q')=2$. In particular the second realization need not be a Frobenius image. We show
$$
 \operatorname{rank}(P'-P)=8\quad\Longrightarrow\quad
 \text{all fourteen levels are distinct}.
$$
The field is the algebraic closure of $\mathbb F_3$. Together with the finite check in the intersection test, this removes rank eight altogether for $\lambda\in\mathbb F_{81}^{14}$.

## 1. Invariant directions

Suppose the rank is eight. Then $L=R\oplus R'$ as a vector space. Since $L\subset E+E'$ and $\dim(E+E')=9$, the projection $F$ onto $Q$ has rank at most one on $L$. By [absence of active levels](no-active-levels.md), $F$ is injective on the part of $L$ supported on any one level. Indeed $L$ is orthogonal to the three anchor functions, so the kernel there would be in $E$. Hence the largest $D$-invariant subspace $V$ of $L$ has a basis consisting of one vector $g_d$ per eigenvalue $d$ occurring in it. Denote the set of these eigenvalues by $I$, and its size by $s$. They all occur at repeated levels since each $g_d$ sums to zero. There are at most seven such levels, so $V\ne L$.

The [displacement bound](intersection-test.md#1-the-displacement-of-the-difference) gives $\dim(L+DL)=9$. Its power-basis argument applied modulo $V$ gives a basis of $L$ consisting of the $g_d$ and
$$
 v,Dv,\ldots,D^{m-1}v,\qquad m=8-s,
$$
which extends by $D^mv$ to a basis of $L+DL$. In fact the quotient has no invariant direction by maximality, and a chain in the quotient lifts by choosing its initial vector in $L$.

At any one level, distinct labels restrict to nonproportional evaluation functionals on $R$, as in Section 2 of the intersection test. Thus exactly the repeated levels have eigenvalues in $I$. At each such level the rows $(g_{d,i},v_i)$ give distinct projective points, since restriction of the whole basis there only uses these two columns. In particular $v$ is nonzero somewhere on each level. If $s=0$ we are done, so assume $s>0$.

## 2. Incompatible pairs of levels

**Claim.** There are no distinct $d,e\in I$ with $de=-1$.

Suppose otherwise. All $Fg_d$ are nonzero and collinear by Section 1. For a paired $d,e$ we have $(Fg_d,Fg_e)=0$ by $P_E=P+DPD$, the disjoint supports and $1+de=0$. Thus the common direction is isotropic. The identification with traceless matrices in [the complement formula](residual-complement.md#1-the-two-isometric-copies) carries the dot product to the negative trace pairing by the fourth moment of the [frame identities](incidence.md). Consequently
$$
 T_d=\sum_{i:D_{ii}=d}g_{d,i}\, w_i^{\mathsf T}u_i
$$
are nonzero multiples of a common traceless nilpotent matrix. Indeed pairing $Fg_d$ with the function attached to any traceless matrix gives the trace pairing with $T_d$ times the common nonzero $z$ on that level. The trace of $T_d$ vanishes by the zero sum.

At a double this says the difference of the two rank-one matrices is singular, so either the two $u$ rows are proportional or the two $w$ rows are proportional. A level of at least three labels cannot be paired with such a double. Both sets of rows on the larger level span their planes by triple independence. Since $1+de=0$, the opposite-product rule between the levels gives
$$
 (u_i w_j^{\mathsf T})(u_j w_i^{\mathsf T})=-\lambda_i\lambda_j .
$$
A proportional pair on one side of the double would therefore force reciprocal proportionality on the other side, impossible by absence of active levels. Two levels of size at least three cannot be paired either, by the [three-direction argument](double-reduction.md#3-no-complementary-levels-involving-a-triple) applied to any three labels from each. Thus the two levels in this pair are doubles.

Call a double of the first kind if its $u$ rows are proportional and of the second kind if its $w$ rows are proportional. Both cannot happen on the same level, by the common trace and absence of active levels (zero trace would give both within-pair entries one). The first kind has a fixed $u$ direction across all such doubles, the row line of the common nilpotent matrix. The second kind has a fixed $w$ direction, its column line transposed. If the two kinds occur on a complementary pair, nilpotence gives a zero cross pairing, which is impossible. Thus both doubles are of the same kind.

Let $a,b$ be their levels in the $\lambda$ variable. They satisfy $(a-1)b=a+1$. As one residual direction is common to both levels the product of the two cross pairings is $q_a q_b$ with $q_a=a^2-a-1$. Hence $q_a q_b=-ab$ and
$$
 0=(a-1)^2(q_a q_b+ab)=-(a^2+1)^2 .
$$
Thus $a^2=-1$. Within the double at $a$ let $\rho$ be the nonzero ratio of the two proportional rows in the common direction. In some order the two opposite entries are
$$
 a-1-(1+a)\rho,\qquad a-1-(1+a)/\rho,
$$
by the [anchor formula](two-anchor-recovery.md#2-what-the-four-space-already-fixes). Setting their product to $-1$ gives $(\rho+1)^2=0$, so both entries are $-a$. The two anchors and this double now have the normalized quartet triple $(-j/a,-j/a,-ja)$ for $j^2=-1$. The first two coordinates agree and are opposite to the third, in contradiction with the [quartet list](rational-quartet.md). This proves the claim.

## 3. Two forms on the invariant directions

Let $B$ be the basis matrix just obtained, $M=P'-P=B K B^{\mathsf T}$ with $K$ nonsingular, and denote by $b$ the form on $L$ with matrix $K^{-1}$ in this basis. For $x=x_0+x'$, $y=y_0+y'$ in $R\oplus R'$ one has
$$
 b(x,y)=(x',y')-(x_0,y_0).
$$
Indeed in bases of the two spaces the matrix for $K$ is block diagonal, with blocks the negative inverse Gram matrix of $R$ and the inverse Gram matrix of $R'$.

If $x,Dx,y,Dy\in L$, then
$$
 b(x,y)+b(Dx,Dy)=0. \tag{1}
$$
To see this put $U=[B,DB]$ and $J=\operatorname{diag}(K,K)$. Then $UJU^{\mathsf T}=F-F'$ has rank two, whereas $JU^{\mathsf T}$ has rank nine. Its image therefore contains all seven dimensions of $\ker U$. Thus $J^{-1}$ vanishes as a bilinear form on $\ker U$. Apply this to the coordinate pairs $(-Dx,x)$ and $(-Dy,y)$.

For distinct $d,e\in I$, (1) gives $b(g_d,g_e)=0$ by Section 2. For $x=g_d$ and $y=x$ one has
$$
 d^2 b(x,x)=d^2\big((x,x)-2(x_0,x)\big)
 =(Dx,Dx)-2(Dx_0,Dx)=b(x,x).
$$
Here the middle equality uses $D^2x=d^2x$ and self-adjointness, the last uses the two separate isometries. Together with (1) this gives $b(x,x)=0$ even if $d^2=-1$. Hence $b(V,V)=0$, so $s\le4$.

Order the basis with the invariant vectors first. Write
$$
 K^{-1}=\begin{pmatrix}0&J_0\\ J_0^{\mathsf T}&*\end{pmatrix},\qquad
 K=\begin{pmatrix}C&Z\\ Z^{\mathsf T}&A\end{pmatrix}.
$$
By (1) on $g_d,D^jv$ for $0\le j<m-1$, row $d$ of $J_0$ is a nonzero multiple of evaluation at $e_d=-1/d$ on polynomials of degree at most $m-1$. We use homogeneous coordinates, so $e_0=\infty$ means the leading coefficient. Since $J_0 Z^{\mathsf T}=1$ (the identity matrix) and $J_0A=0$, the row polynomials $Z_d(Y)$ vanish at $e_j$ for $j\ne d$ in $I$ and are nonzero at $e_d$. The symmetric bivariate polynomial $A(X,Y)$ has the factorization
$$
 A(X,Y)=f(X)f(Y)W(X,Y),\qquad f(X)=\prod_{d\in I}(1+dX),
 \tag{2}
$$
with $f$ homogenized to degree $s$. Also $\ker A$ has dimension exactly $s$, since $Z$ is injective there. Thus either $t=m-s>0$ and $W$ has bidegree at most $(t-1,t-1)$, with invertible coefficient matrix of size $t$, or $t=0$ and $A=0$.

## 4. Counting levels when $t>0$

In the extended basis the chain block of $F-F'$ has polynomial $(1+XY)A(X,Y)$, and its row from $g_d$ to the chain is $(1+dY)Z_d(Y)$. These formulas follow by expanding $M+DMD$. The chain block has rank at most two and is nonzero. Its diagonal polynomial is nonzero: a nonzero symmetric form of rank at most two over this field is the symmetrized product of two nonzero linear forms, and their evaluations on the monomial column are nonzero polynomials. Thus $W(X,X)$ has at most $2t-2$ distinct projective roots.

Let $n$ count the distinct levels. At every level outside $I$, the zero diagonal of $M$ forces $A(d,d)=0$. Hence
$$
 n\le s+s+2t-2=2m-2. \tag{3}
$$
If a level $d\in I$ has at least three labels then $e_d$ must be a **different** member of $I$. Indeed the binary quadratic obtained from $M$ on the two columns at $d$ vanishes at three distinct projective points. Thus $C_{dd}=Z_d(d)=A(d,d)=0$. In particular $d=e_d$ is impossible. The two directions given by the $g_d$ coordinate and chain evaluation at $d$ are totally isotropic together for the coefficient matrix of $F-F'$ (each pairing is scaled by $1+d^2$). Its rank is two, so their two rows are dependent. On the chain these rows are
$$
 (1+dY)Z_d(Y),\qquad (1+dY)A(d,Y).
$$
The first is nonzero. Evaluating after cancelling $1+dY$ at $e_d$ shows $A(d,Y)=0$ identically, since $Z_d(e_d)\ne0$. Invertibility of the coefficient matrix of $W$ forces $f(d)=0$, as claimed.

Section 2 excludes this possibility. All repeated levels are therefore doubles, giving $n=14-s>14-2s=2m-2$ contrary to (3).

## 5. Four invariant directions

Now $s=m=4$ and $A=0$. Each $Z_d$ has precisely the three roots $e_j$ for $j\ne d$ in $I$. At a level $d\in I$ the zero diagonal reads
$$
 C_{dd}g_{d,i}^2+2Z_d(d)g_{d,i}v_i=0.
$$
Since $g_d$ sums to zero it has at least two nonzero entries. The corresponding ratios $v_i/g_{d,i}$ differ, so $Z_d(d)=0$. One of the other eigenvalues would then be complementary to $d$, contrary to Section 2. This excludes the last case.
