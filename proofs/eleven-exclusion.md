# At least twelve endpoint pairs

**Theorem.** Work over an algebraically closed field of characteristic three. Take a sixteen-label rank-four array with diagonal entries one and opposite entry products $-1$, at a [normalized regular mark](marked-identities.md). In the marked coordinates let $m$ denote summation over the other fifteen labels. Suppose

$$
 u^3+\lambda v^3=\alpha+\beta u+\gamma v,\qquad
 \lambda\ne0,\qquad (m(u^4),m(v^4))\ne(0,0).
$$

Then the fifteen ordered pairs $(u,v)$ have at least twelve distinct values. At most three values occur twice and none occur more often.

## Four necessary polynomials

The [multiplicity bound](endpoint-multiplicities.md) gives fibers of size one or two. The [first count](endpoint-count.md) reduces the question to eleven values with $e\ne1$, hence four doubletons and seven singletons. Apply [the two-pole reduction](eleven-pairs.md) through equations (7) and (8). From here on $\alpha,\beta,\gamma,u,v$ are local variables of the elimination, independent of the notation for the marked coordinates above.

The two outer equations give the polynomials $C_1,C_2$ in [the curve bound](eleven_curve.md). For each doubleton, the squares and product of its two middle half differences form a symmetric matrix of rank at most one. The [difference equations](eleven_differences.md) yield two further determinants. Their vanishing uses nonzero kernel vectors, so remains necessary when a system loses rank.

Write $P=1+\rho Z$, $Q=Z(\rho Z-1)-\rho^2$, $\alpha=PQ$, $\beta=Z(P^2+Q)$ and $\gamma=(\rho-1)ZQ$. Put $v=gS$, $u=\beta v+\gamma$. By (8) and the [characteristic-three substitution](eleven_frobenius.md), all four equations give necessary polynomials $F_1,F_2,F_3,F_4$ in $(\rho,Z,v)$ and

$$
 \rho Z v(\rho-1)\alpha u(v-1)(vu+\alpha)(v^2\alpha+u)\ne0.
$$

Also $T_0=\rho-Z-1\ne0$ since $w^2ZT_0=t-(L-w)^2$ and both pole residues are nonzero. Put $H=Z^2+\rho^2Z-\rho$. The [quadratic norm calculation](eleven_exceptional.md) excludes $H=0$ before we divide by any power of $H$.

## Successive projections

For consecutive indices define

$$
 B_{ij}=\operatorname{Res}_v(F_i,F_j)/d_{ij}.
$$

The exponents of $d_{ij}$ in the ordered list $(\rho,Z,\rho-1,P,-Q,H,T_0)$ and the separate degrees of the quotients are

| Pair | Exponents | Degrees in $\rho,Z$ |
| --- | --- | --- |
| 12 | 54, 9, 54, 102, 67, 54, 0 | 144, 128 |
| 23 | 43, 4, 33, 59, 44, 36, 0 | 219, 196 |
| 34 | 43, 11, 30, 39, 38, 29, 2 | 165, 129 |

The divisions are exact. Every putative solution annihilates all three quotients. In fact the Sylvester determinant vanishes at a common finite root even if one or both leading coefficients vanish. The same argument applies to the next two projections

$$
 p=\operatorname{Res}_Z(B_{12},B_{34}),\qquad
 q=\operatorname{Res}_Z(B_{12},B_{23}).
$$

The degrees in $\rho$ are at most $144\cdot129+128\cdot165=39696$ and $144\cdot196+128\cdot219=56256$ by homogeneity in the two coefficient sets. The [exact calculation](../checks/eleven_exclusion.py) gives degrees $35231,49004$ and monic gcd

$$
 \rho^{5682}(\rho-1)^{1347}(\rho+1)^{9566}
 (\rho^2-\rho-1)(\rho^2+\rho-1)^2.
$$

## The remaining fibers

Let $a^2+a-1=0$ and $b^3-b^2-b-1=0$. Both polynomials are irreducible over $\mathbb F_3$ by the root test. Since $\rho\ne0,1$, the only possibilities are the following, with $h$ ranging over $a,a^3$. For each one the table gives the monic gcd of the three specialized $B_{ij}$ in $\mathbb F_9[Z]$.

| $\rho$ | Common divisor |
| --- | --- |
| $h$ | $1$ |
| $-h$ | $Z-1$ |
| $-1$ | $Z(Z-1)^{83}(Z^2+Z-1)(Z^3-Z^2-Z-1)$ |

At $\rho=-1$ discard $Z=0,1$ because $ZP\ne0$. At each of the seven remaining pairs

$$
 (-h,1),\qquad (-1,h),\qquad
 (-1,b),\ (-1,b^3),\ (-1,b^9)
$$

the monic gcd in $v$ of the four original $F_i$ is one, computed over $\mathbb F_9$ or $\mathbb F_{27}$ as appropriate. A Bézout identity for a unit gcd persists in any extension. This rules out a common root over the algebraic closure and completes the proof.

## Checking the univariate resultants

The [interpolation program](../checks/eleven_interpolate.cpp) works modulo
$\theta^{10}-\theta^6-\theta^5-\theta^4+\theta-1$. It checks that the first $n=59048$ powers of $\theta$, starting with one, visit all nonzero coefficient vectors once and that $\theta^n=1$. Thus every nonzero element of the quotient is invertible. It evaluates each resultant at these powers and recovers coefficient $j$ as

$$
 n^{-1}\sum_{i=0}^{n-1} y_i\theta^{-ij},
$$

where $y_i$ is the value at $\theta^i$. The geometric sum identity proves inversion because both degree bounds are below $n$. Here $n=-1$ in the field. The program checks that all coefficients belong to the prime field and that both degree bounds hold. Sampling serves to reconstruct polynomials, without restricting a solution to this field.

For nominal positive degrees $m,k$ in $Z$, a zero polynomial or a simultaneous degree drop makes the specialized Sylvester determinant zero. If only the first degree drops to $m'$, multiply the actual-degree resultant by $((-1)^k b_k)^{m-m'}$, with $b_k$ the leading coefficient of the second form. If only the second drops to $k'$, the factor is $a_m^{k-k'}$. These factors follow by expanding the Sylvester determinant in its leading column. The Euclidean step at actual degrees is

$$
 \operatorname{Res}(A,B)=(-1)^{mk}b_k^{m-\deg R}\operatorname{Res}(B,R),
 \qquad R=A\bmod B\ne0.
$$

For positive $\deg B$ a zero remainder gives zero. For constant $B$ the value is $B^m$. The Python driver compares small instances, including degree drops, against direct resultants. It then checks the exact divisions, the large gcd and the specializations above. See the [build and run instructions](../checks/README.md#eleven-endpoint-pairs).

The Lean [change of variables](../lean/Sic4/EndpointDescent.lean) proves the two cubic identities and the nonvanishing factors involving $u,v$ from (8) and the stated open conditions. The moment reductions and resultant calculations in this argument are checked outside Lean.
