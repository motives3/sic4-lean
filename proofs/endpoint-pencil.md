# A four-dimensional pencil from the endpoints

We work under the hypotheses of the [thirteen-pair bound](twelve-exclusion.md). Keep the values of $u,v$ on all fifteen exterior labels, including repetitions, in their marked normalization. We describe a test using only these data. It requires no choice of middle or outer coordinates.

**Proposition.** The two bilinear forms below have a common totally isotropic plane on which the ordinary pairing is nonsingular. In particular the determinant of their pencil is a square of a homogeneous quadratic, allowing the zero polynomial. If one pencil member is invertible and the relative operator of an independent parameter direction is cyclic, the plane is uniquely determined. In that case the endpoints give at most two Gram arrays up to permutations preserving the endpoints. The same bound holds at thirteen distinct pairs when the two repeated endpoint vectors are linearly independent, without any cyclicity assumption.

## The four-space

On the entire function space $k^{15}$ use the ordinary pairing $m(XY)$ and put
$$
 L=\langle 1,u,v\rangle,\qquad
 Q=\langle 1,u,v,u^2,uv,v^2\rangle,\qquad
 Z= Q+\langle (u-v^2)^{1/3},(uv)^{1/3}\rangle.
$$
The cube roots are componentwise and unique. The rank calculation at the end of the [twelve-pair exclusion](twelve-exclusion.md) shows that the two additional vectors are independent modulo $Q$, since a relation on all labels would descend to the support. Thus $Z$ has dimension eight. The low moments and cubed tests give $L\subset Z^\perp$. On the four-space $E=Z^\perp/L$ define
$$
 B_0(X,Y)=m(XY),\qquad B_u(X,Y)=m(uXY),\qquad B_v(X,Y)=m(vXY).
$$
All three descend because $L L\subset Q$. The [marked identities](marked-identities.md) give $x,y\in Z^\perp$. They span a plane $U$ modulo $L$ with
$$
 B_u|_U=B_v|_U=0,\qquad
 [B_0|_U]_{x,y}=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

## The determinant and the cyclic case

In a basis starting with this plane, the matrix for $sB_u+tB_v$ is
$$
 \begin{pmatrix}0&C\\ C^\mathsf{T}&D\end{pmatrix}
$$
with two-by-two blocks over $k[s,t]$. Its determinant is $\det(C)^2$. One can get the block triangular matrix by left multiplication by the determinant-one matrix with block rows $(I,I),(I,0)$. A basis change multiplies the determinant by a square. The [Lean identity](../lean/Sic4/EndpointPencil.lean) works over any commutative ring.

Suppose $A$ is a nonsingular member and $B$ corresponds to another, linearly independent parameter vector. Set $T=A^{-1}B$. The plane $U$ is invariant under $T$ since $T U\subset U^{\perp_A}=U$. Its action on the quotient is dual to its action on $U$ under the pairing $A$. Hence the two characteristic polynomials agree, say with value $q$, and the characteristic polynomial on $E$ is $q^2$. If $T$ is cyclic the module is $k[z]/(q^2)$ with $z$ acting by $T$. Then $\ker q(T)$ has dimension two. By Cayley–Hamilton it contains $U$, so it is precisely $U$. This argument allows repeated roots of $q$.

## Two repeated pairs

Suppose there are thirteen distinct endpoint pairs. Orthogonal decomposition into means and half differences gives
$$
 E=E_{\rm mean}\oplus k^2.
$$
Here $E_{\rm mean}$ is the two-dimensional quotient on the support with multiplicities, and the last two axes represent opposite signs within each doubleton. By [independence of the means](fiber-means.md), $U$ is the graph over $E_{\rm mean}$ of two linear functionals $\Delta_1,\Delta_2$. For the two repeated points $(u_i,v_i)$ the isotropy equations are
$$
 B_u|_{E_{\rm mean}}=u_1 \Delta_1^{\otimes2}+u_2 \Delta_2^{\otimes2},
 \qquad
 B_v|_{E_{\rm mean}}=v_1 \Delta_1^{\otimes2}+v_2 \Delta_2^{\otimes2}.
$$
The sign follows from $2=-1$ in the field. If $u_1v_2-u_2v_1\ne0$, solving the two equations recovers both rank-at-most-one forms. Their square roots are unique up to independent signs, which only relabel the two members of each doubleton. This also supplies a pair of rank tests including zero forms.

## From the plane to the array

On a recovered plane the two null lines of $B_0$ are the lines of the classes of $x,y$. There are at most two assignments of these lines. For any one assignment two realizations have representatives differing by reciprocal scalings and affine functions in $u,v$. The coefficient of $v$ in the change to $x$ vanishes by $m(xuv^2)=m(u^2v^2)=0$ and $m(uv^3)\ne0$. Likewise $m(yu^2v)=0$ and $m(u^3v)\ne0$ eliminate the $u$ term in the change to $y$.

The two constant terms vanish as well. After the scalings and the additions of multiples of $u,v$ the first moments and pure second moments are still zero, $m(xy)=1$, and $m(x^2y)=m(xy^2)=0$. Adding constants $a,b$ changes the latter two values to $2a,2b$. Thus one can align the representatives by the transformations
$$
 x\mapsto t x,\quad y\mapsto t^{-1}y;\qquad
 x\mapsto x+A u,\quad h\mapsto h-A y;\qquad
 y\mapsto y+B v,\quad c\mapsto c-Bx
$$
in succession. These preserve every entry of the Gram matrix. They also preserve the outer-coordinate data used in [outer recovery](outer-recovery.md): the moments of $h,c$ against all monomials of degree at most two in $u,v$, and the zero moments $m(hx),m(cy)$. For the former use the orthogonality of $x,y$ to $Q$, and for the latter use the dual shears. Outer recovery now gives at most one Gram array for this assignment, up to exchanges of identical inner data.

The square condition alone does not assert existence of a plane or a completion. In particular, when every pencil member is singular, the cyclic argument gives no bound on the number of planes.
