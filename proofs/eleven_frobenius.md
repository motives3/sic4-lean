# A three-variable system for the eleven-pair locus

Use the notation of [the curve bound](eleven_curve.md), with
$\alpha=PQ,\ \beta=Z(P^2+Q),\ \gamma=(\rho-1)ZQ$. We show how to descend the two outer equations and the two [difference constraints](eleven_differences.md) to three variables without separately taking four resultants.

Here $g=Y/\tau$. The difference variables have already been eliminated in the two determinants. Set $v=gS$ and $u=\beta v+\gamma$. Multiplying (8) by $S$ gives
$\alpha S^3+vu=0$. Hence $u\ne0$ and

$$
 S^3=-vu/\alpha,\qquad g^3=-\alpha v^2/u.
$$

In the algebraic closure, $S$ is uniquely determined by the first of these equations and $g=v/S$. In particular,

$$
 \rho Z v(\rho-1)\alpha u(v-1)(vu+\alpha)(v^2\alpha+u)\ne0.
$$

Indeed $v-1=(g-1)X$, and the last two factors express $S\ne1$, $g\ne1$.

Write $d=g-1$, $t=S-1$, $x=gS-1$. Use $T_1,T_2$ for the cleared outer equations $C_1,C_2$ in the curve bound. For the other two equations let $\Delta$ be the determinant of the five linear rows on the double fibers divided by $K^3(K^2-1)^3 Q^2$, and let $R$ be the rank condition. Both are polynomials in $K^2,N,X,Z,\rho,A$. Substitute

$$
 K^2=S,\quad N=\frac{gt}{dP},\quad X=\frac{x}{d},\quad
 A=\frac{t^3(1-\rho)}{Sxd}
$$

and set

$$
 T_3=\frac{P d^{15} S^4 x^4\,\Delta}{S g d^5t^7},\qquad
 T_4=\frac{P^3 d^{14}S^4 x^4\,R}{g^3d^4t^6}.
$$

The divisions are exact and use only nonvanishing factors.

For a polynomial $T_i$ collect monomials $c\,\rho^a Z^b g^k S^\ell$ according to the difference $\ell-k$. In each polynomial all such differences have one residue $w_i$ modulo three. In order, the residues are $1,2,2,1$. Thus, after substituting $g=v/S$, we have

$$
 T_i=S^{w_i}\sum_{q=L_i}^{M_i} F_{i,q}(\rho,Z,v)\,(S^3)^q.
$$

Here $q$ can be negative. Replace each $T_i$ by

$$
 \sum_{q=L_i}^{M_i}F_{i,q}(\rho,Z,v)
       (-vu)^{q-L_i}\alpha^{M_i-q}.
$$

This operation multiplies its value by $S^{-w_i}(-vu)^{-L_i}\alpha^{M_i}$, a unit. Finally remove all factors of $v\alpha u Z(\rho-1)$. The [exact calculation](../checks/eleven_frobenius.py) checks the weights and divisions and returns four necessary polynomials in $(\rho,Z,v)$ with respective degrees

$$
 (24,20,13),\quad (25,23,13),\quad (20,17,11),\quad (21,18,10).
$$

The reduction works also at $\beta=0$. It makes no assumption that the four remainder rows have full rank.
