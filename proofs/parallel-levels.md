# No affine ternary projection at a regular mark

**Theorem.** Use the [normalized regular mark](marked-identities.md) in characteristic three. For every $(a,b)\ne(0,0)$ the values of $au+bv$ on the fifteen exterior labels are not contained in any affine copy $c+d\mathbb F_3$ of the prime field. Equivalently, no such function satisfies $s^3=\alpha+\beta s$. In particular, if

$$
u^3+\lambda v^3=\alpha+\beta u+\gamma v,\qquad \lambda\ne0,\qquad \rho^3=\lambda,
$$

then $u+\rho v$ and $\beta u+\gamma v$ are independent.

Indeed $1,u,v$ are independent by pairing with $h,c$. A nonconstant $s$ satisfying the cubic has $\beta\ne0$. Its possible values are a root plus $\sqrt\beta\,\mathbb F_3$, and the converse follows by cubing. For $s=u$ every level has size divisible by three and its full rows sum to zero. This follows by summing the quadratic indicator against $1,u,x,c$ using the marked tensors. No level can have three labels or more than six, by [the incidence bounds](incidence.md). Fifteen cannot be partitioned into sixes. The column argument applies to $v$.

We may thus scale to $s=u+\rho v$ with $\rho\ne0$. The [zero fourth-moment proof](parallel-zero.md) rules out $m(u^4)=m(v^4)=0$. Below we assume at least one of these moments is nonzero.

The point of the assertion is to justify the change to a cubic parameter used in the [endpoint count](endpoint-count.md). A proportional relation would put all fifteen pairs on three parallel lines. We first determine the coordinates on the line carrying three labels. On either of the other lines the six labels carry a known bilinear pairing. When that pairing is nonsingular, the third moments determine every fourth moment. We derive a contradiction by computing the same fourth moment from different factorizations.

## Normalization of the triple

In this nonzero-moment case, suppose the forms are proportional. By the [level calculation](marked-identities.md#the-proportional-exception), $\rho=-1$ and

$$
s=u-v,\qquad s^3=\alpha+\beta s,\qquad \beta\ne0.
$$

There are three labels at a nonzero value $t$ of $s$ and six at each of $t\pm\sqrt\beta$. Write $m_t$ for the sum on the triple and put $\eta=t/\beta$, $j=t\eta$. In the following coordinates the exterior row is $(-1,u,x,c)$ and the column is $(1,h,y,v)^{\mathsf T}$.

We claim that the triple can be indexed by $i\in\mathbb F_3$ in the form

$$
\begin{aligned}
 u_i&=-t+di,& v_i&=t+di,& x_i&=X,& y_i&=Y,\\
 h_i&=H+(j/d)i+\eta i^2,& c_i&=-H+(j/d)i-\eta i^2,
\end{aligned}
$$

where

$$
 d^2=-m(u^4)/\beta,\qquad d^2\eta^2=j^2+j-1,\qquad
 H=\eta-tj/d^2,\qquad XY=\frac{j^2+1}{j^2+j-1}.
$$

Indeed $m_t(u)=m_t(v)=m_t(x)=m_t(y)=0$, so all four functions are affine in $i$. The common slope $d$ of $u,v$ is nonzero and has the displayed square by the second moment. Use the paired changes

$$
 x\mapsto x-Bu,\quad c\mapsto c+Cx,\qquad
 y\mapsto y-Cv,\quad h\mapsto h+B(y-Cv)
$$

to remove the two middle slopes. The formulas on the right use the old coordinates. They preserve all entries of the array. We may also add a multiple of $v$ to $h$ and subtract the same multiple of $u$ from $c$.

For later use put $Z=(1,u,x,c,h,y)^{\mathsf T}$. After these changes the nonzero entries of the following sums, up to symmetry, are

| Matrix | Entries |
| --- | --- |
| $m(ZZ^{\mathsf T})$ | $(u,h)$ and $(x,y)$ equal $1$ |
| $m(sZZ^{\mathsf T})$ | $(1,h)$ equals $1$, and $(1,c),(h,h),(c,c)$ equal $-1$ |

For the first line use the dual change of basis. In the cubic terms of the second line the only surviving contractions of the original tensors with $u$ or $-v$ are on the two outer squares. Their coefficients are unchanged by the shears. For any coordinate product $f$, the sum on $s=t\tau$ is therefore determined by

$$
 m_{t\tau}(f)=m_t(f)+j(1-\tau^2)m(f)+(1-\tau)(j/t)m(sf).
$$

This is the difference of the two quadratic level indicators. The two tables also survive inverse rescaling of $x,y$.

To finish the normalization, start with $u_i=U+di$, $v_i=U-t+di$. Write $h_i=H+\ell i+\eta i^2$ and $c_i=C+g i-\eta i^2$, using $m_t(h)=-\eta$ and $m_t(c)=\eta$. The quadratic coefficient on the diagonal gives $d(\ell+g)=-j$. For any two different labels on the triple the sum of the opposite entries is $2+j$, by pairing the row difference with the column difference. Their product is $-1$. Thus there are at most two values of the directed entries. But

$$
 G_{i,i+1}=1+U(\ell+\eta)+dC+\eta(d-U-t)i+d\eta i^2.
$$

A quadratic $a+bi+ci^2$ with $c\ne0$ can repeat a value on $\mathbb F_3$ only if $b/c\in\mathbb F_3$, by subtracting the two evaluations. We can therefore translate $i$ so that $U=-t$. The last shear makes $g=\ell=j/d$. The remaining diagonal equations give $C=-H$ and $tH+XY=-1$. With $L=-tj/d+dC$ we now have

$$
 G_{0,1}=1-j+L,\quad G_{0,-1}=1-j-L,\quad
 G_{i,i+1}=1-j+L+d\eta(i+i^2).
$$

The entry at $i=1$ differs from $G_{0,1}$ and must equal $G_{0,-1}$, so $L=-d\eta$. The opposite product equation gives $d^2\eta^2=(1-j)^2+1$. Substitution gives the claimed $H$ and $XY$. The [triple checker](../checks/proportion_triple.py) expands the entries and the contractions under the shears.

## Exhaustion of the cases

1. If $j=1$, the [zero level](proportion_unit.md) has six labels. Their coordinates are determined by a cubic and a sign. Two labels necessarily violate the opposite product equation.
2. If $j^2+1=0$, one of the middle entries of the triple vanishes. The [singular anchor calculation](proportion_singular.md) gives two explicit cubic identities that rule this out. It allows both entries to vanish.
3. Otherwise $XY\ne0$ and $j\ne1$. The [rank argument](proportion_rank.md) proves that the six coordinate functions on either six-point level form a basis. The [fourth-moment calculation](proportion_generic.md) then rules out even one such level.

These cases exhaust the possibilities because $d\eta\ne0$. All calculations concern arrays over the algebraic closure, with no bound on a field of definition. No permutation of the labels is assumed to act by a symmetry.

## A rank consequence

The span of $1,u,v,u^3,v^3$ has dimension four or five. In dimension four there is exactly one direction $s=au+bv$ whose cube is affine in $u,v$. For this direction

$$
 \operatorname{span}(1,s,s^3)=\operatorname{span}(1,u,v).
$$

Thus two labels have the same endpoints precisely when their $s$ values agree.

Indeed dimension three would make $\operatorname{span}(1,u,v)$ stable under cubing. Modulo constants the induced map would be $x\mapsto M x^{[3]}$ for a nonsingular two by two matrix $M$, since cubing is injective and the field is perfect. The binary quartic $\det(x,Mx^{[3]})$ has a projective zero over the algebraic closure, contradicting the theorem. In dimension four the unique dependence up to scale gives the direction by taking cube roots of the two cubic coefficients. The theorem forces $1,s,s^3$ to be independent, proving the displayed identity.
