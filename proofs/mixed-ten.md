# Ten active endpoint pairs and the residual point

Use the notation of the [six-doubleton obstruction](mixed-nine.md) at a [normalized regular mark](marked-identities.md) in characteristic three. Here the support has exactly ten distinct pairs, all active (multiplicity nonzero in the field). Assume
$$
 F=u^3+\lambda v^3-\alpha-\beta u-\gamma v-\delta uv=0,
 \qquad \lambda\delta\ne0,\qquad
 b=m(u^3v)\ne0,\quad c'=m(uv^3)\ne0.
$$
Write $m$ for summation on the fifteen exterior labels, or equivalently weighted summation on the support for functions of the endpoint pair. An overbar denotes the arithmetic mean within each fiber.

**Proposition.** If $\beta+\gamma\ne0$, then there are five singletons and five doubletons. Exactly one of $\bar x,\bar y$ is affine in $u,v$. In this case the residual point $Q$ defined below is finite and smooth, and $\beta u(Q)=\gamma v(Q)$. These statements allow an irreducible nodal cubic. In fact, for any values of $\beta,\gamma$, the node cannot itself be one of the ten points.

In particular, when there are two doubletons, a quadruple and seven singletons, or when both means are non-affine, the linear coefficients must be opposite. The proposition leaves the opposite-coefficient case and the case with a single non-affine mean open.

## 1. The ten-point orthogonal complement

Write $W$ and $L$ for the spaces of evaluations of polynomials through degree two and one respectively. Bézout gives dimensions six and three since $F$ is irreducible (substitute the only possible linear factor from its leading part). The weighted pairing is nondegenerate. Its moment rules give
$$
 \bar x,\bar y\in W^\perp,\qquad L\subset W^\perp,\qquad
 \dim W^\perp/L=1.
$$
The tests $m(xuv^2)=m(yu^2v)=0$ force an affine mean for $x$ to be affine in $u$ alone, and similarly for $y$ in $v$, since $bc'\ne0$. At least five pairs are singletons. Consequently the two means cannot both be affine by the five-label incidence bound. If either is affine, there cannot be seven singletons by the one-sided spanning bound. Since no pair occurs more than four times, the only profiles are the two listed above.

Put $P=uv$, $f=u-v^2$, $g=v+u^2$. The marked contractions and the relation $F$ give
$$
\begin{gathered}
 a=m(u^4)=-\lambda c',\quad d=m(v^4)=-b/\lambda,\quad
 \beta\lambda c'=\gamma b,\qquad
 m(u^4v)=m(uv^4)=0,\\
 m(u^3v^2)=a,\quad m(v^3u^2)=-d,\qquad
 m(u^5)=\delta b+\lambda d,\quad
 \lambda m(v^5)=\delta c'-a,\\
 m(u^3 f)=m(v^3 g)=0,\quad
 m(v^3 f)=-\delta c'/\lambda,\quad m(u^3g)=\delta b,\\
 m(x^3 f)=m(y^3 g)=m(x^3 P)=m(y^3 P)=0.
\end{gathered}
$$
If $\beta=\gamma=0$, pairing $F$ with $h^3,c^3$ gives $1=-\delta$ and $\lambda=\delta$ by the same marked contractions and the cubed second moments. Thus in this subcase $uv=\alpha+v^3-u^3$.

In the last line of the display the means can replace $x,y$ before cubing because multiplicities are in the prime field. As the cubes of all affines annihilate $P$, so does the cube of any $T\in W^\perp$.

This already implies a restriction without the cubic hypothesis. Whenever the ten distinct points are on no conic, $bc'\ne0$, and the active ones are not collinear, we have (even with an inactive fiber)
$$
 (uv)^{1/3}=v-u+A+B u^2+C uv+D v^2.
$$
For this assertion alone, use the unweighted pairing on the ten points and aggregate each function by summing it over its fiber. The aggregates of $1,u,v$ are independent by the noncollinearity assumption. They and the aggregates of $x,y$ annihilate $W$. Their span has dimension four: if it had dimension three, the affine formulas above would still apply on every singleton, contradicting the same five-label bound. The cubes of these aggregate vectors annihilate $P$ by the marked contractions alone. Thus $P^{1/3}$ annihilates the perpendicular of $W$ and lies in $W$. Its two linear coefficients follow by pairing with $h,c$ since $m(h^3P)=-1$ and $m(c^3P)=1$.

## 2. A residual function

Write $\rho^3=\lambda$ and $s=u+\rho v$. The cubic has one point $O$ at infinity, which is smooth since $\delta\rho\ne0$. Both $u,v$ have poles of order three there and $s$ has a pole of order two by $F$. This also follows from the degree-three line section at infinity.

First suppose the cubic is smooth. Let $\mathcal D$ be the sum of the ten distinct support points. By Riemann–Roch on this genus-one curve there is a nonzero meromorphic differential $\omega$ with divisor
$$
 \operatorname{div}(\omega)=9O+Q-\mathcal D.
$$
Indeed sections for the lower bound $9O-\mathcal D$ have dimension one. The residues at the support give a nonzero relation on cubic evaluations by the residue theorem. A form without any of these poles would be holomorphic and vanish at $O$, which is impossible. The cubic evaluation rank is nine by Bézout, so the relation is unique up to scaling. Normalize the residues to the actual fiber multiplicities. In particular $Q$ is off the support.

If $Q=O$, the function $T=s^2$ belongs to $W^\perp$ since the product with any quadratic has pole order at most ten at $O$, canceled by the zero of $\omega$. Otherwise choose $T$ with simple poles exactly at $O,Q$ by Riemann–Roch (a single simple pole is impossible). Then $T\in W^\perp$ by the residue theorem. Moreover
$$
 \eta=m(Tv^3)\ne0,\qquad m(Tuv^2)=-\rho\eta,\qquad
 m(Tu^2v)=\rho^2\eta.
 \tag{1}
$$
Indeed $\omega T v^3$ has a single additional simple pole at $O$, and replacing $u$ by $-\rho v$ in the other two monomials changes only terms of order at most eight. Likewise
$$
 m(T^3 J)=K\,\partial J(Q),\qquad \deg J\le2,\qquad K\ne0 ,
 \tag{2}
$$
where $\partial$ denotes differentiation in a local parameter. In fact $\omega T^3$ has a double pole at $Q$ with nonzero leading coefficient and zero residue since $m(T^3)=0$. Multiplying by $J$ gives no pole at infinity. This proves (2). In this finite case $T\notin L$ by (1).

## 3. The nodal case

The only affine singularity possible is $u_*=-\gamma/\delta$, $v_*=-\beta/\delta$. If present, set $U=u-u_*, V=v-v_*$, so
$$
 U^3+\lambda V^3=\delta UV.
$$
The normalization is the parameter $t=U/(U+\rho V)$, with
$$
 U=(\delta/\rho)t^2(1-t),\qquad
 V=(\delta/\rho^2)t(1-t)^2.
$$
The points $0,1$ both map to the node. Cubic polynomials on the curve give precisely the univariate polynomials through degree nine with equal values at $0,1$, by dimension nine. Therefore on choosing the representative $t=0$ if the node is in the support,
$$
 m(A(t))=\kappa(A(1)-A(0))\qquad(\deg A\le9)
$$
for a nonzero $\kappa$ (Vandermonde inversion). If $w_i$ are the ten weights, form the rational differential
$$
 \omega=\left(\sum_i\frac{w_i}{t-t_i}-\frac{\kappa}{t-1}+\frac{\kappa}{t}\right)dt.
$$
Its order at infinity is at least nine by the expansion just obtained.

If the node is absent there are twelve simple poles, leaving one residual zero $Q$ beyond $9O$, with $O=\infty$. If $Q=O$, we again have $s^2\in W^\perp$, since all regular functions used have equal values at 0 and 1. If $Q$ is finite with parameter $q$, take
$$
 T=t+\frac{q(q-1)}{t-q}.
$$
It has simple poles at $Q,O$ and $T(0)=T(1)$. The proof of (1) and (2) applies since the two added residues cancel in each case.

If the node is in the support, with weight $w_*$, then $\kappa=w_*$: evaluating $m(t^3)=m(t)^3$ gives $\kappa^3=\kappa$, and $w_*+\kappa$ cannot vanish since at most ten simple poles allow a zero at infinity of order at most eight. Thus $\omega$ has eleven simple poles and order exactly nine at infinity. Define $T=t$ away from the node and $T=-1$ there. When summing $T J$ or $T^3 J$ on the ten points, the node contribution equals the contribution from the two parameters $0,1$ with residues $w_*+\kappa,-\kappa$. This proves $T\in W^\perp$ and (1) as before, but now $m(T^3J)=0$ for every quadratic or lower $J$.

## 4. Opposite coefficients or a single affine mean

When $Q=O$ the test $s^2\in W^\perp$ gives $b+\rho^2 c'=0$ by pairing with $P$. Hence $\gamma=-\rho\beta$ and $d=c'/\rho$. The vanishing $m(s^6P)=0$, expanded by $s^3=\alpha+\beta u+\gamma v+\delta P$, gives
$$
 0=\beta^2 b+\gamma^2 c'-\delta(\beta a-\gamma d)
   =-\delta\beta(1-\lambda)c'.
$$
Therefore $\beta+\gamma=0$.

In the other cases use (1). If the mean of $x$ is non-affine, write it as a nonzero scalar times $T+B u+C v+A$. Pairing with $uv^2$ gives $C=\rho\eta/c'$. Similarly for a non-affine mean of $y$ the coefficient of $u$ after normalizing the coefficient of $T$ to one is $-\rho^2\eta/b$. The two cubic tests for $f,g$ now give respectively
$$
 m(T^3 f)=\delta\eta^3/(c')^2,\qquad
 m(T^3 g)=\delta\lambda^2\eta^3/b^2.
 \tag{3}
$$
Each equality applies when its own mean is non-affine. At least one applies. This excludes the node in the support by the last paragraph of Section 3.

For finite $Q$, equation (2) and $m(T^3P)=0$ imply $\partial P(Q)=0$. Take $\beta+\gamma\ne0$, so both coefficients are nonzero. Put $r=\gamma/\beta=\lambda c'/b$. Differentiating $F$ gives $\partial u=-r\partial v$ there, with $\partial v\ne0$ by smoothness. Thus $u(Q)=r v(Q)$. If both means were non-affine, (2) and (3) would give
$$
 \partial g=r^2\partial f,\qquad
 (1+r^2 v(Q))\partial v=r^2(v(Q)-r)\partial v.
$$
This forces $1+r^3=0$, a contradiction. This proves the proposition.
