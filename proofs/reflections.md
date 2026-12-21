# Frobenius reduces to at most two reflections

Let $G$ have rank four, size sixteen, diagonal one and opposite products $-1$ over $\overline{\mathbb F}_3$. Dephase at $h$ and let $\lambda_i=G_{ik}$ for $i$ outside two fixed anchors $h,k$. As in the [intersection test](intersection-test.md), let $\sigma$ be the 81st power, $R$ the residual four-space, $D=\operatorname{diag}(1+1/\lambda)$ and $Q=\langle 1,\lambda,1/\lambda,R,DR\rangle^\perp$.

**Theorem.** Assume $\lambda^\sigma=\lambda$ and $\dim(Q\cap Q^\sigma)\ge2$. Then either $G^\sigma=G$ or
$$
 R^\sigma=T R,\qquad
 T=I-2\sum_{d\in I}\frac{g_d g_d^{\mathsf T}}{(g_d,g_d)},\qquad
 |I|=1\ \text{or}\ 2 .
$$
Each $g_d$ is a nonisotropic vector of sum zero on a single level $D=d$, extended by zero. The levels in $I$ are distinct and no two satisfy $de=-1$. If $P$ projects onto $R$, then $\operatorname{rank}(P^\sigma-P)=2|I|$.

In particular, distinct levels give descent. Even with repetitions, **the dephased array is defined over $\mathbb F_{81^2}$**. The reflecting lines can be chosen over $\mathbb F_{81}$. If all repeated levels are doubles, each reflection is a transposition. With one such transposition $\sigma$ acts by that transposition on the companion, and with two it acts by the two transpositions on $G$, by the [orientation sign](two-anchor-recovery.md#6-descent). The [transposition argument](level-swaps.md) shows that the reflections have two-point supports even when larger levels occur. The [eight-label field test](eight-label-test.md#5-descent-at-a-two-dimensional-intersection) then excludes both alternatives.

## 1. The invariant part of a projection difference

Suppose $G^\sigma\ne G$. Use primes for Frobenius images and set
$$
 M=P'-P,\quad L=\operatorname{im} M,\quad r=\dim L,\quad
 W=L+DL,\quad S=R\cap R'.
$$
The [intersection test](intersection-test.md) and [odd coefficients](odd-coefficients.md) exclude the case of no invariant direction in $L$. The [rank-eight argument](invariant-levels.md) reduces rank eight to distinct levels and thus rules it out as well. Hence $r=2,4,6$, with $\dim S=4-r/2$.

Let $E=R+DR$ and $F$ project onto $Q$. Then $W\subset E+E'$, so $\dim F(W)\le1$. On each single-level subspace of $W$, $F$ is injective by [absence of active levels](no-active-levels.md). As in [Sections 1 and 2 of the invariant-level analysis](invariant-levels.md), the largest invariant subspace $V$ of $L$ is spanned by one vector $g_d$ per eigenvalue $d\in I$, with no distinct complementary pair in $I$. Indeed that exclusion used only collinearity of the nonzero $Fg_d$ and the original array. Write $s=\dim V>0$.

For a basis matrix $B$ of $L$, let $M=B K B^{\mathsf T}$ with $K$ nonsingular and let $b$ have matrix $K^{-1}$ in this basis. For $x=Mu=x_0+x'$ with $x_0=-Pu,x'=P'u$ and $y=Mv=y_0+y'$ likewise,
$$
 b(x,y)=(u,y)=(x',y')-(x_0,y_0)=(x,y)-(x_0,y)-(x,y_0).
$$
For $x=g_d,y=g_e$, put $a=(x_0,y)$ and $c=(x,y_0)$. Both $D$ and $D^2-1$ compress to zero on $R$ and on $R'$. Expanding on $x',y'$ gives
$$
 e a+d c=(Dx,y),\qquad (e^2-1)a+(d^2-1)c=((D^2-1)x,y).
$$
When $d\ne e$ the right sides vanish and the determinant $(d-e)(de+1)$ is nonzero. When $d=e$, at least one of $d,d^2-1$ is nonzero and $a+c=(x,y)$. Hence $b(V,V)=0$, giving $s\le r/2$. In particular $L$ is not invariant and the displacement bound gives $\dim W=r+1$.

## 2. Short chains

Use the basis of $L$ consisting of $g_d$ and $v,Dv,\ldots,D^{m-1}v$ for $m=r-s$. The proof of [the block decomposition](invariant-levels.md#3-two-forms-on-the-invariant-directions) applies with $r$ in place of eight: the extended matrix $[B,DB]$ has rank $r+1$, so the intersection of its kernel with the image of $\operatorname{diag}(K,K)[B,DB]^{\mathsf T}$ has dimension $r+1-2=r-1$, the whole kernel. Thus (1) there still holds. In particular with $f(X)=\prod_{d\in I}(1+dX)$ we have
$$
 K=\begin{pmatrix} C & Z\\ Z^{\mathsf T} & A\end{pmatrix}.
$$
The homogeneous polynomials $Z_d$ of degree $m-1$ vanish at the projective points $-1/e$ for $e\in I$ other than $d$, and are nonzero at $-1/d$. If $t=m-s>0$ then $A(X,Y)=f(X)f(Y)U(X,Y)$ with nonzero diagonal polynomial $U(X,X)$ of degree at most $2t-2$. If $t=0$ then $A=0$.

For $r=6$, the vector $v$ cannot sum to zero on every level. Otherwise $W$ lies in the space of functions summing to zero on every level. This has dimension at most seven since there are [at least seven levels](seven-products.md). Thus equality holds. Each level then has size at most two by injectivity of $F$ on the single-level parts of $W$. At seven doubles every level indicator is in $\ker M$, so $P$ maps it into $S$, a line. This contradicts the [three-dimensional span of the means](half-differences.md) since $P$ is the negative residual Gram matrix.

Let $n$ count the levels at which $v$ is nonzero somewhere. Suppose $t>0$. As in [the counting argument](invariant-levels.md), $n\le s+s+2t-2=2m-2$ since outside $I$ the zero diagonal gives $A(d,d)=0$. If some level sum of $v$ is nonzero, the [moment argument](intersection-test.md#2-a-small-polynomial-kernel) gives $n\ge m+4$, impossible since $m\le5$. This excludes $r=6$ for $t>0$. The only remaining case with $t>0$ is $r=4,s=1,m=3$. Here $m+1\le n\le2m-2$ gives $n=4$. These four levels include the invariant level $d$, since $f$ and $U(X,X)$ together have at most three distinct roots. Interpolation gives all four individual restrictions of $v$ in $W$. The one at $d$ is independent of $g_d$, since these five vectors span $W$. This contradicts injectivity on that level. We have proved $s=m=r/2$.

## 3. The reflection formula

Now $Z_d(Y)$ is a nonzero multiple of $\prod_{e\in I,\ e\ne d}(1+eY)$ in homogeneous notation. Thus $Z_d(d)\ne0$. At an index $i$ in the support of $g_d$, the zero diagonal
$$
 C_{dd}g_{d,i}+2 Z_d(d)v_i=0
$$
allows us to subtract a multiple of $g_d$ from $v$ so that $v$ vanishes there. Make these changes simultaneously. They preserve the chain basis modulo $V$, keep $Z$ unchanged since $A=0$, and give $C_{dd}=0$ in the new basis.

The matrix of $M+DMD$ in the extended basis has zero chain block. Its cross rows are the coefficient lists of $(1+dY)Z_d(Y)=c_d f(Y)$, with every $c_d\ne0$. Since it has rank two, its upper left block vanishes on the hyperplane $c^\perp$ as a bilinear form. Indeed take a chain column with top part $c$ up to scale, then the image in the upper coordinates of vectors whose lower output is zero lies in that same line. Hence this block has form $c h^{\mathsf T}+h c^{\mathsf T}$. Its zero diagonal gives $h=0$. Since distinct members of $I$ are not complementary, $(1+de)C_{de}=0$ now gives $C=0$. Therefore
$$
 M=\sum_{d\in I}(g_d l_d^{\mathsf T}+l_d g_d^{\mathsf T}),\qquad l_d=Z_d(D)v .
$$
The $l_d$ are independent and supported outside the union $J_0$ of the supports of the $g_d$.

Set $B_0=P+P'$. For every polynomial $p$ of degree at most two, $Pp(D)P=\epsilon_p P$ and likewise for $P'$ with the same scalar by the two moment identities. Thus
$$
 B_0 p(D)M+M p(D)B_0=2\epsilon_p M.
$$
Restrict to the principal block outside $J_0$ and choose $p$ to select a single $d$ in $I$ by interpolation ($s\le3$). The restriction $x$ of $B_0g_d$ satisfies $x l_d^{\mathsf T}+l_d x^{\mathsf T}=0$ there, so $x=0$. Since $P,P'$ preserve $L$ by their action on $\ker M$, this gives $B_0 V\subset V$.

Write $\gamma_d=(g_d,g_d)$. We next show these scalars are nonzero. For $\gamma_d=0$ we have $Mg_d=0$ and $Pg_d\in V\cap S$. In ranks two and four, no nonzero vector in $R$ can be supported at the at most two noncomplementary levels of $V$. Indeed the compressions of $D,D^2-1$ separate its two restrictions against every vector in $R$, as in Section 1. In rank six, $v$ has some nonzero level sum, so it uses at least $m+4=7$ labels outside $J_0$. Thus among the three disjoint supports of the $g_e$ at most one has more than two labels. Since $S\perp L$, $V\cap S$ can then involve only that one level, again impossible in $R$. Hence $Pg_d=0$. This gives $Fg_d=g_d$, an isotropic vector of $Q$ supported on at most four labels, impossible by [the rank-one traceless matrix argument](odd-coefficients.md#3-rank-four).

Thus $V$ is nondegenerate. Its orthogonal reflection $T$ negates $V$ and fixes $V^\perp$. We have $TB_0T=B_0$ by self-adjointness, and $TMT=-M$ by the cross formula. Hence $P'=TPT$ as required.

## 4. Three reflections are impossible

Suppose $s=3$. As just seen, the three supports of $g_d$ have sizes $2,2,2$ or $2,2,3$ in some order. Identify the span $R$ with the four residual coordinates via $r_i=(u_i,w_i)^{\mathsf T}$ and the linear map $x\mapsto (H(r_i,x))_i$, where $H$ is the polar form of $u w^{\mathsf T}$. This takes $H$ to minus the dot product, and $P_{ij}=-H(r_i,r_j)$. Write $c$ for a generator of $S$ in residual coordinates. The vectors
$$
 a_d=\gamma_d^{-1}\sum_i g_{d,i}r_i
$$
are independent, since $2Pg_d=B_0g_d-\gamma_d l_d$ and the $l_d$ are independent off $J_0$. They are perpendicular to $c$ since $S\perp L$. On each support one has
$$
 r_i=g_{d,i}a_d+b_i c .
$$
Indeed $e_i-\gamma_d^{-1}g_{d,i}g_d\in\ker M$ there, and $P$ maps the kernel into $S$.

Write $\tau(x)=w_x^{\mathsf T}u_x$ and $\tau(c,x)=w_c^{\mathsf T}u_x+w_x^{\mathsf T}u_c$. The three matrices $\sum_i g_{d,i}\tau(r_i)$ are nonzero and collinear by the [traceless identification](invariant-levels.md#2-incompatible-pairs-of-levels). Expanding, the $\tau(a_d)$ term vanishes since $\sum_i g_{d,i}^3=0$. The $\tau(c)$ term vanishes if $H(c,c)\ne0$, by taking traces and using $H(a_d,c)=0$. It also vanishes on two-point supports since the two $b_i$ are then equal by $\sum_i g_{d,i}b_i=0$.

It remains to consider a three-point support with $H(c,c)=0$. The three residuals are nonproportional and span a plane. If $H(a_d,a_d)\ne0$, their common norm forces the three nonzero $g_{d,i}^2$ equal, contradicting $\gamma_d\ne0$. Otherwise the plane is totally isotropic. The skew-square identity of [two-anchor recovery](two-anchor-recovery.md) gives equal nonzero squared alternating pairings there: the level $\lambda$ has $q_\lambda=0$ and the squared value is $2\lambda^2$. Thus the third residual is a combination of the first two with coefficients $\pm1$. Its $g$ coordinate is the same combination of the first two $g$ coordinates. Since all three coordinates are nonzero and sum to zero, the only possible combination has both coefficients $-1$. Then the three residuals sum to zero, contradicting affine independence at one level.

It follows that the three $\tau(c,a_d)$ are nonzero and collinear. If both halves of $c$ are nonzero, the linear map $x\mapsto\tau(c,x)$ has kernel of dimension one (the two halves must be opposite scalar multiples of the corresponding halves of $c$). This contradicts independence of the $a_d$. If one half of $c$ vanishes, orthogonality to $c$ makes the opposite half of every residual in $J_0$ lie in a single line. This contradicts the [bound of four labels](two-anchor-recovery.md#1-the-residual-coordinates) in a prescribed direction. This completes the proof.

## 5. Descent to the quadratic extension

Consider the two parts $J_0$ and its complement in the fourteen labels as in Section 3. On each part $M$ has zero principal block. For distinct $i,j$ in the same part the two quantities $\lambda_jG_{ij}$ and $\lambda_iG_{ji}$ have sum $2(1+\lambda_i+\lambda_j-\lambda_i\lambda_j)-P_{ij}$ and product $-\lambda_i\lambda_j$, both fixed by $\sigma$. Thus $\sigma^2$ fixes each principal block entrywise, including the anchors. By [alignment on the larger block](three-space.md#2-frobenius-acts-by-a-small-permutation) with the two anchors added, $G^{\sigma^2}$ is an even simultaneous permutation $\pi$ of $G$ supported on the smaller part, respecting each level. We may choose $J_0$ as the smaller part in a tie.

If $J_0$ has eight labels, the two supports there are full quartets. The remaining six labels have at least five distinct levels, so they admit no nonidentity even permutation preserving levels. Otherwise $\pi$ is supported on $J_0$. No three-cycle is possible, by the [circulant argument](three-space.md#3-no-three-cycle) on that cycle since $\pi$ preserves its principal block.

Restriction to the complement of $J_0$ is injective on $R$ by the two-level observation in Section 3. Since $T^\sigma T R=\pi R$ and both maps are the identity off $J_0$, they agree pointwise on $R$. Indeed if $T^\sigma T x=\pi y$ with $x,y\in R$, then $x-y$ is supported on $J_0$, so $x=y$. They also fix the constant vector. On each individual support of size at most three the restrictions of $R$ and the constant span the whole function space, by affine independence on any three labels of a level. The permutation on each such support is even because the product of two reflections there has determinant one. Hence it is the identity. At most one four-point support remains, and on it the only nonidentity even permutation without a three-cycle is a double transposition. We exclude it next.

## 6. No double transposition on four labels of one level

Suppose a principal block on four labels at one level $a$ of $\lambda$ is invariant under $(12)(34)$. It has the form
$$
 G_4=\begin{pmatrix}
 1&j&x&y\\ j&1&y&x\\
 -1/x&-1/y&1&k\\ -1/y&-1/x&k&1
 \end{pmatrix},\qquad j^2=k^2=-1 .
$$
Let $L_4=aG_4-(1-a-a^2)\mathbf1\mathbf1^{\mathsf T}=(u_iw_j^{\mathsf T})_{i,j=1}^4$. Its two factors each have rank two by triple independence. Thus it has rank two, split between the even and odd spaces of the permutation. The odd block is nonzero since $j\ne1$. If the even block vanishes then both row and column spaces are odd, so $u_2=-u_1,w_2=-w_1$, contrary to absence of active levels. Hence each block has rank one.

If $k=j$ the two diagonal entries in the even block are equal, and the same holds in the odd block. Write $u_i^\pm,w_i^\pm$ for pair means and half-differences, now indexed by the two pairs. The two even $u$ rows are multiples of one vector, as are the two even $w$ rows of a dual vector pairing nontrivially with it. Indeed the column and row spaces of $L_4$ are the respective factor spaces, each with a one-dimensional even part, and the even block is nonzero. Its diagonal entries are $2u_i^+(w_i^+)^{\mathsf T}$, so the two matrices $(w_i^+)^{\mathsf T}u_i^+$ agree. The identical argument gives agreement for the odd parts. Adding gives
$$
 w_1^{\mathsf T}u_1+w_2^{\mathsf T}u_2
 = w_3^{\mathsf T}u_3+w_4^{\mathsf T}u_4
$$
in the original indexing, a forbidden single-level relation.

If $k=-j$, the odd block divided by $a$ is
$$
 \begin{pmatrix}1-j&x-y\\ 1/y-1/x&1+j\end{pmatrix}.
$$
Its determinant gives $(x-y)^2=2xy$, hence $(x+y)^2=0$ in characteristic three. For $y=-x$, the three triangle products on $123,124,134$ of $jG_4$ are $1,1,-1$. This contradicts the [quartet list](rational-quartet.md).

Thus $\pi$ is the identity in Section 5, and $G^{\sigma^2}=G$. In particular $M^\sigma=-M$, so $L$ is stable under $\sigma$. Each line of $V$ supported on a single level is also stable. Scaling one nonzero entry to one gives the claimed rational generators.
