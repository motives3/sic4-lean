# An intersection test at an edge with distinct values

Work over $\overline{\mathbb F}_3$ in [two-anchor coordinates](two-anchor-recovery.md). Let $G$ have rank four and sixteen labels with diagonal one and off-diagonal opposite products $-1$. Dephase at $h$ and write $\lambda_j=G_{jk}$ on the fourteen remaining labels outside $h,k$. Put $z=1/\lambda$, $D=\operatorname{diag}(1+z)$, and let $\sigma$ be the 81st power. Use the [three-dimensional complement](residual-complement.md)
$$
 Q=\langle 1,\lambda,z,R,DR\rangle^\perp .
$$
Let $P$ and $F$ be the orthogonal projections onto the residual four-space $R$ and onto $Q$.

**Theorem.** Suppose the fourteen levels $\lambda_j$ are distinct and in $\mathbb F_{81}$. If $\dim(Q\cap Q^\sigma)\ge2$, then $G^\sigma=G$. The intersection need not itself be defined over the base field.

We give part of the proof for arbitrary multiplicities to describe the obstruction in the presence of repetitions. Assume only $\lambda^\sigma=\lambda$ and $\dim(Q\cap Q^\sigma)\ge2$. Suppose $G^\sigma\ne G$. By the [no-active-level theorem](no-active-levels.md), $F^\sigma\ne F$. Write
$$
 M=P^\sigma-P,\quad L=\operatorname{im}M,\quad r=\dim L,\quad
 S=R\cap R^\sigma .
$$
We will show that if $L$ contains no nonzero $D$-invariant subspace, then only the following two cases can remain:

* $r=6$, with precisely ten distinct levels on the support of $L$, forming five complementary pairs, and at least twelve labels there.
* $r=4$, with five or six distinct levels on the support, all repeated. Every element of $L$ sums to zero on each level separately.

## 1. The displacement of the difference

The kernel of any difference of two projections is the direct sum of their common kernel and common image, by subtracting the common projected value. Thus $r=2(4-\dim S)$ and $\operatorname{rank}(F^\sigma-F)=2$. The [projection formula](residual-complement.md#1-the-two-isometric-copies) gives
$$
 F-F^\sigma=M+DMD.
 \tag{1}
$$
In particular $r\in\{2,4,6,8\}$. The diagonal of $M$ vanishes by rationality of the levels. Also $L$ is orthogonal to the functions $1,\lambda,z,z^2$ by the residual moments.

Write $M=B K B^{\mathsf T}$ with the columns of $B$ a basis of $L$, so $K$ is symmetric and invertible. Applying the product rank inequality to (1), with outer factors $[B,DB]$ and its transpose and middle factor $\operatorname{diag}(K,K)$, gives
$$
 2\ \ge\ 2\dim(L+DL)-2r.
$$
Assume henceforth that $L$ has no nonzero $D$-invariant subspace. This holds automatically at distinct levels, since any such subspace contains an eigenvector and a coordinate vector cannot annihilate the constant function. Now $\dim(L+DL)=r+1$.

It follows that $L$ has a basis $v,Dv,\ldots,D^{r-1}v$. Indeed let $L_j$ consist of $x$ with $x,Dx,\ldots,D^j x\in L$. Then $\dim L_1=r-1$, and the map $D$ induces an injection $L_j/L_{j+1}\to L_{j-1}/L_j$ for $j\ge1$. Each dimension drops by one until zero, because equality at a nonzero term gives an invariant subspace. Any nonzero $v\in L_{r-1}$ works: an earlier dependence among the successive powers would also give an invariant subspace.

## 2. A small polynomial kernel

Write $d_i=D_{ii}$. The support of $L$ consists of the labels with $v_i\ne0$. Let $n$ count its distinct $d_i$. In all cases $n\ge r+1$ by independence through $D^r v$. Here $d_i-1=z_i$ is nonzero. If the grouped sums $\sum_{i:d_i=d}v_i$ do not all vanish then $n\ge r+4$. Indeed in this case the four residual moment conditions applied to $D^jv$ give
$$
 \sum_i \frac{v_i}{d_i-1}d_i^\ell=0 \qquad(0\le\ell\le r+2).
$$
Here $1,\lambda,z,z^2$ span $1/(d-1)$ times all polynomials through degree three. Vandermonde independence gives the bound.

Use the power basis in $B$ and regard $K$ as a bivariate polynomial $K(X,Y)$ of degree at most $r-1$ in each variable. Then
$$
 M_{ij}=v_i v_j K(d_i,d_j).
$$
The polynomial $(1+XY)K(X,Y)$ has coefficient matrix of rank two by (1), since $v$ through $D^r v$ are independent. Over the algebraic closure, a symmetric matrix of rank two is the sum of an outer product and its transpose. Thus for independent polynomials $p,q$ of degree at most $r$,
$$
 (1+XY)K(X,Y)=p(X)q(Y)+q(X)p(Y).
 \tag{2}
$$
In particular $K(X,X)$ is nonzero. Its degree is at most $2r-2$ and it vanishes at every level of the support by the zero diagonal of $M$. Therefore
$$
 r+1\le n\le2r-2 ,
$$
so $r$ is four, six or eight. At $r=4$ the stronger bound $n\ge r+4$ fails, proving the second alternative.

At $r=8$ one has $L=R+R^\sigma$. All labels belong to its support since no residual row vanishes. No level can repeat: at a repeated level the residual rows $u_i,w_i$ would both scale by the same nonzero ratio between the two labels. If $q_l=l^2-l-1=0$ this gives both opposite entries one. Otherwise the ratio squares to one by the diagonal, giving equal residual products $w_i^{\mathsf T}u_i$, ruled out by the [no-active-level theorem](no-active-levels.md). Hence $n=14$.

At $r=6$, if all grouped sums vanish, then at least seven levels occur on the support and all repeat, forcing precisely seven doubletons. Every indicator of a level is orthogonal to $L$, and $P$ sends $\ker M$ into the one-dimensional space $S$. Thus all level sums of the residual rows are proportional. This contradicts the [rank bound on the means](half-differences.md), which gives rank at least two. Consequently the stronger bound applies and $n=10$. The image of $P$ on $\ker M$ lies in $S$, now a line. Each label outside the support has its coordinate vector in $\ker M$ by symmetry. Hence the corresponding columns of $P$ are all proportional, meaning that the corresponding residual rows $(u_i,w_i)$ are proportional as well. There are at most two such labels, by the [simultaneous direction bound](two-anchor-recovery.md#1-the-residual-coordinates). Thus at least twelve labels are required on the support. In particular this case cannot occur at distinct levels.

## 3. Complementary pairs

At $r=6,8$ the polynomial $K(X,X)$ has exactly $2r-2$ distinct roots, all the supported levels, and degree $2r-2$. Therefore $p,q$ each have degree $r$. They have no common root since otherwise $K(x,Y)$ would vanish identically at such a root $x$, contradicting invertibility of its coefficient matrix.

The rational function $p/q$ is negated under $X\mapsto-1/X$ by (2). The zeros and poles are thus stable under this involution, and neither zero nor infinity can be among them because both polynomials have the same degree. At either fixed point $x^2=-1$, (2) on the diagonal forces a zero or pole. Its order must be odd: the derivative of the involution there is $-1$, so an even order would preserve the leading coefficient instead of negating it. Consequently $K(x,x)\ne0$ at the fixed points, since a simple diagonal root would give order two. All diagonal roots therefore fall into distinct pairs $d_i d_j=-1$, or equivalently $\lambda_i+\lambda_j+1=\lambda_i\lambda_j$.

## 4. Seven pairs are impossible over the base field

At distinct levels the remaining possibility is seven disjoint pairs $a,b\in\mathbb F_{81}^*$ with $a\ne b$ and $a+b=ab-1$. The product $t=ab$ determines the unordered pair. For each such pair
$$
 a^2+b^2=t^2-t+1,\qquad
 a^{-1}+b^{-1}=1-1/t,\qquad
 a^{-2}+b^{-2}=1-1/t+1/t^2 .
$$
The four [edge moments](edge-levels.md) therefore require seven distinct products with
$$
 \sum t=\sum 1/t=0,\qquad \sum t^2=\sum 1/t^2=1 .
$$
The [finite check](../checks/seven_pairs_81.py) lists the 38 available products of distinct pairs, and indexes every three-element subset by these four sums. For each four-element subset it seeks the complementary sums in the index, requiring the last three entries to be larger than the first four. There is no match. As a positive control the check also recognizes a matching septuple when self-pairs are allowed.

Run `python -B checks/seven_pairs_81.py` from the repository root with NumPy installed.

The [odd-coefficient test](odd-coefficients.md) eliminates both remaining cases with no invariant direction. The [invariant-level analysis](invariant-levels.md) also excludes rank eight at repeated levels.
