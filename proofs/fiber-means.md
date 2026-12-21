# A restriction on the two middle means

Work at a normalized regular mark in the sense of the [marked identities](marked-identities.md). Suppose all endpoint pairs occur once or twice, with at most three doubletons. Let the bar denote the arithmetic mean within a fiber of $(u,v)$.

**Proposition.** Suppose
$\bar x-\lambda \bar y\in\langle 1,u,v\rangle$, with $\lambda\ne0$. Then exactly three doubletons occur and their endpoint pairs are collinear on a line through the origin. No additive relation on $(u,v)$ is assumed in this proposition.

## Weighted differences

Make dual shears $x\mapsto x+A u,\ h\mapsto h-Ay$ and $y\mapsto y+B v,\ c\mapsto c-Bx$ successively to arrange
$f=x-Y+C$ with zero mean on every fiber, where $Y=\lambda y$. Hereafter use the sheared coordinates. The mixed first, second and third moment identities are unchanged. Among pure third moments we use $m(x^2c)=-1$ and the vanishing of the following moments and their duals:
$m(u x c),m(u x^2),m(x^3)$. These statements follow immediately by triangular substitution.

Put $S=x+Y$. For $L=L_0+L_u u+L_v v$ the moments give
$$
m(f xL)=-\lambda L_0,\quad m(f YL)=\lambda L_0,\quad
m(f hL)=C L_u,\quad m(f cL)=C L_v.
\tag{1}
$$
In particular $m(f S L)=0$, $m(f^2L)=\lambda L_0$. We also have
$$
m(f S c)=-1 .
\tag{2}
$$
## A dependence from the diagonal

For a doubleton $i$ and any function $Z$ put $[Z]_i=\sum_{j\in i} f_j Z_j$. Since $f$ sums to zero there, $[AB]_i=\bar A_i[B]_i+\bar B_i[A]_i$. The weighted sums vanish identically on singletons. Write
$$
 s_i=[S]_i,\qquad t_i=[Y]_i,\qquad z_i=[c]_i,\qquad w_i=[h]_i .
$$
We claim that the doubletons admit a nonzero vector of weights annihilating the three functions $1,u,v$. By (1), $s$ is such a vector unless $s=0$. The diagonal equation $\lambda(uh+vc)+xY=-\lambda$ and $\bar x-\bar Y=-C$ give
$$
 \lambda(u_i w_i+v_i z_i)+\bar Y_i s_i-C t_i=0.
$$
If $s=0$, summing this equation gives $\lambda(C+C)-C\lambda=0$ by (1), so $C=0$. Now $z$ annihilates $1,u,v$ by (1), and $z\ne0$ because
$$
 -1=m(f S c)=\sum_i(\bar c_i s_i+\bar S_i z_i).
$$
The [Lean proof](../lean/Sic4/FiberMeans.lean) checks the product rule and the deduction of the dependence from these sums for an arbitrary number of doubletons.

With at most three distinct doubletons this is possible only for three collinear points. Their affine span contains the origin by $m(f^2L)=\lambda L_0$, since the functional on the left is supported on them. This proves the proposition.

## Consequence on the additive branch

Assume the additive parametrization and nonzero fourth moment of the [endpoint argument](marked-identities.md). By the [eleven-pair exclusion](eleven-exclusion.md), there are at most three doubletons. **The two means are linearly independent modulo $1,u,v$.** Neither mean is affine since the $UV^2,U^2V$ tests would reduce it to a constant plus a multiple of $u$ or $v$ respectively, putting all singleton rows or all singleton columns in a plane. There are at least nine singletons. A dependence would therefore give three doubletons collinear through zero by the proposition.

Let $D,R$ be the monic products on doubletons and singletons in the original coordinate $T$, and $\Pi=D^2R$ with $\pi=[T^{12}]\Pi$. The three doubletons being collinear through zero means that $D=T^3+l T-a$ with $l\ne0$, since $\langle u,v\rangle=\langle T,T^3-a\rangle$. Divide $R$ by $D$ with remainder of degree at most two. The Wronskian $E=R'D-RD'$ has degree at most three by the [derivative formula](endpoint-count.md) $\Pi'=D E$. Hence the quotient has derivative zero (a nonzero term would have degree at least six) and the remainder has degree at most one (a quadratic gives degree four). As $D'=l$ we get $E\in\langle 1,T^3\rangle$. Thus $\deg E=1$ for $e=1$ is impossible. Otherwise $E=n_8(T^3-r^3)$ with $n_8=(1-e)n_{10}\ne0$. Compare the $T^4,T^3,T$ coefficients of $\Pi'/n_8$ to get
$$
 l=1/(1-e),\qquad \pi-1/(keb)=-a-r^3,\qquad a+1/k+\pi=-r^3.
$$
This forces $1/(keb)=-1/k$, so $(e-1)^2=0$, a contradiction.
