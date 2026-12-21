# Excluding $\rho^2 Z-\rho+Z^2=0$

Let $F_1,\ldots,F_4$ be the [four polynomials in $(\rho,Z,v)$](eleven_frobenius.md), in the order given there. We rule out a common zero on

$$
 H=Z^2+\rho^2Z-\rho=0
$$

subject to $\rho(\rho-1)(1+\rho Z)(v-1)\ne0$.

Reduce each $F_i$ modulo $H$ by monic division in $Z$. The four remainders are divisible by $(v-1)^{m_i}$ with $(m_1,m_2,m_3,m_4)=(5,6,5,5)$. Divide by these powers and call the quotients $G_i$. Their degrees in $v$ are $8,7,6,5$.

For a polynomial $f(\rho,Z)$ define its norm by

$$
 \mathcal N(f)= f(\rho,Z) f(\rho,-\rho^2-Z)\pmod H.
$$

This lies in $\mathbb F_3[\rho]$, since the two substitutions use the two roots of the same monic quadratic and the product is symmetric. At a common zero of the four $G_i$, the two polynomials

$$
 \mathcal N(\operatorname{Res}_v(G_3,G_4)),\qquad
 \mathcal N(\operatorname{Res}_v(G_1,G_4))
$$

both vanish. The [exact calculation](../checks/eleven_exceptional.py) gives degrees $668,834$ and monic gcd

$$
 \rho^{63}(\rho-1)^{30}(\rho+1)^{404}(\rho^2+\rho-1)^5.
$$

The first two factors are excluded by hypothesis. For $\rho=-1$ we have $H=(Z-1)^2$, so $1+\rho Z=0$.

For either root of $\rho^2+\rho-1$ in $\mathbb F_9$ we have $H=(Z+1)(Z-\rho)$. A norm may vanish on account of just one of these two roots in $Z$. We therefore specialize the four polynomials themselves at each pair $(\rho,Z)$. For both conjugate choices of $\rho$, the monic gcd in $\mathbb F_9[v]$ is

$$
 \gcd(G_1,G_2,G_3,G_4)=
 \begin{cases}
 (v-1)^2 & Z=-1,\\
 1       & Z=\rho.
 \end{cases}
$$

Neither branch allows a common zero with $v\ne1$, even over the algebraic closure.
