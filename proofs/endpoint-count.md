# Counting distinct endpoint pairs

**Theorem.** Under the [marked hypotheses](marked-identities.md), the fifteen labels outside the mark give at least eleven distinct endpoint pairs. At eleven, precisely four pairs occur twice and the coefficient $e$ is different from $1$.

Use the notation of the marked identities, in particular $n=m(t^{10})\ne0$, $S=keb$, $N=(1-e)n$ and $U-V=t$. By the [multiplicity theorem](endpoint-multiplicities.md), all multiplicities are one or two. Let $D,R$ be the monic products on doubles and singles. Put $P=D^2R$ and $p=[T^{12}]P$. Then

$$
P'=D(R'D-RD')=N T^6+n T^4+(pN-N/S)T^3+n(a+1/k+p)T+\text{constant}.
$$

Every double costs a root of $P'$. Hence there are at most six doubles, or at most four if $e=1$.

The means of $x,y$ on the fibers annihilate the six functions $1,t,t^2,t^3,t^4,t^6$ for the multiplicity pairing. These functions span all polynomials in $U,V$ of total degree at most two and are independent. If the means are affine in $U,V$, the tests against $UV^2,U^2V$ make them affine in $U$ alone for $x$ and $V$ alone for $y$, since $m(UV^3)=bn$, $m(U^3V)=en$ and $m(U^2V^2)=0$.

## Nine pairs

Here $D$ has degree six, $P'=ND$, $q=1/(1-e)$ and
$D=T^6+qT^4+c_0T^3+dT+f$. The perpendicular to the six functions has dimension three, so the two means are affine. Make the dual changes

$$
(u,x,c)\mapsto(u,x-Bu,c+C x),\qquad
(h,y,v)\mapsto(h+B(y-Cv),y-Cv,v)
$$

to make the means constant, say $x_0,y_0$. Continue to use the original letters for the new entries. The centered middle entries vanish on singletons and change sign on doubles. In particular $0=m((x-x_0)^2(y-y_0))=-2x_0$ by the mixed moments and $m(xy)=1$. Likewise $y_0=0$.

On each double write $x=\pm X$, $y=\pm Y$. The two endpoints cannot both vanish, since then $XY=-1$ and the cross entries would vanish. The diagonal equations give $h=h_0\pm vL$, $c=c_0'\mp uL$. We show that on every double $L=0$ or $X=Y=0$.

**First case.** Suppose $a^2+c_0 a+f\ne0$. This is the constant coefficient of $D$ as a quadratic in $U,V$ because $T=U-V$ and $T^3=a-eU+bV$. On the six doubles $u,v,u^2,uv,v^2$ span all powers through degree four. Indeed $D$ is the only relation up to scale among the six quadratics including 1, and its reduction introduces no fifth power. The function $XL$ sums to zero against the five displayed functions and $uv^2$. Pair $x$ with $c,h$ and their products by $u,v$, and use $m(xcv^2)=0$. These identities persist through the two changes above by the mixed moments and $T_{123}=T_{113}=T_{122}=T_{112}=0$. Similarly $YL$ annihilates the first five and $u^2v$, using $m(yhu^2)=0$ and the dual cubic entries.

Modulo $D$ the fifth-power coefficients of $T^9,T^7$ are $q^2,-q$. Those of $UV^2,U^2V$ are therefore $q^2-q-e=-e^2 bq^2$ and $q^2+q+b=eb^2q^2$, respectively. Both are nonzero. The two evaluation systems are invertible, giving $XL=YL=0$.

**Second case.** Suppose $a^2+c_0a+f=0$. Comparing coefficients in $R'D-RD'=N$ gives $R=T^3+qT+r$ and $d=q(c_0-r)$. From $p=2c_0+r$ and the formula for $P'$ we obtain $r-c_0=a+1/k$ and $c_0+r=1/S$. Reduction gives $D\bmod R=(a+r)/k\ne0$ by coprimality.

On the three singles indexed by $z$, the two coordinates $u_z,v_z$ are nonproportional affine polynomials of $t_z$ with nonzero slopes, since $b-q=-q e^2$, $e-q=-q b^2$ and $a+r\ne0$. Fix any double with $L\ne0$. Its opposite entries against $z$ are

$$
M\mp u L v_z,\quad M'\pm u_z v L,\qquad
M=-1+u h_z+c_0'v_z,\quad M'=-1+u_z h_0+c_z v .
$$

Equality of both products to $-1$ gives $M u_z v=M' u v_z$. If one signed coefficient vanishes, both do since all cross entries are nonzero. As the two affine polynomials have no common root and neither vanishes at all three points, $u,v,u_z,v_z$ are nonzero. Rearrangement yields

$$
\frac{v c_0'-u h_0}{uv}
=\frac{1}{u v_z}-\frac{1}{v u_z}-\frac{h_z}{v_z}+\frac{c_z}{u_z}.
$$

The three points $(1/v_z,1/u_z)$ are noncollinear. Clearing denominators would otherwise give a nonzero combination of the independent polynomials $u_z,v_z,u_zv_z$ with three roots and degree at most two. Differencing the displayed equations therefore determines $1/u,1/v$ uniquely. At most one double has $L\ne0$. Its contributions to $m(xh)=m(yh)=0$ force $X=Y=0$.

**The reflection.** Negating the two middle entries together now preserves the configuration. It swaps each double with $(X,Y)\ne(0,0)$ and fixes the remaining labels. This reflection acts by conjugation on the projector basis. Its negative eigenspace on matrices has dimension $2\cdot3=6$, so exactly six pairs are swapped. Every fixed label has $xy=0$. On a swapped pair $xy$ is constant, and the cross product gives $(1-2xy)^2=-1$. Choose $i^2=-1$ in the field. Thus $xy=-1\pm i$ in characteristic three. The six pairs contribute a total in $i\mathbb F_3$, contradicting $m(xy)=1$.

## Ten pairs

Here $D,R$ both have degree five, $N\ne0$ and

$$
m(1/(T-t))=\frac{N(T-r)}{D(T)R(T)}
$$

for some $r$ off the support. Hence $m(1/(t-r))=0$ and $H=m(1/(t-r)^2)=-N/(DR)(r)\ne0$. The perpendicular now has basis $1,U,V,1/(t-r)$, by division and a degree count after clearing denominators. At least one of the means has a nonzero pole coefficient since otherwise the five singles would be planar on both sides, contrary to [incidence](incidence.md).

Subtract affine parts from both entries. For a resulting entry $X$ with nonzero pole coefficient $A$ and any polynomial $J$ through degree six, cubing fiber means gives

$$
m(X^3 J)=A^3 H J'(r).
$$

Expand at $r$. The constant and quadratic terms vanish by the inverse first and third moments and the polynomial part has zero sum. Use the cubic tests against $uv,u-v^2,v+u^2$. Since $u'=v'=S$, they give $u(r)=1,v(r)=-1$.

Write $L_0=R-D$. The Wronskian $L_0'D-L_0D'$ has degree one. The leading coefficient in possible degree $\deg L_0+4$ forces $\deg L_0=2$. Write $L_0=jL$ with $L$ monic and divide $D=LQ+E$. The term $-L^2 Q'$ forces $Q'=0$ and $L'E-LE'$ forces $E$ constant. Thus $D=L(T^3+c)+d$, $R=D+jL$ and the zero of $L'$ is $r$. Comparing degree four in $P'$ gives $L=(T-r)^2+q$ with $q=1/(1-e)$. Then $N=-jd$, $p=r^3+j$. The cubic and linear coefficients give

$$
c-r^3-qr=p-1/S,\qquad qc+d=q(a+1/k+p).
$$

It follows that $d=-q(r^3-a-1/k+qr-1/S)$. But $v(r)-u(r)=1$ gives $r^3=a+1/k$, and $u(r)=1$ gives $qr=1/S$. Hence $d=0$, a contradiction.

## Eleven pairs when $e=1$

Write $K=1/k$, $\ell=a+K+p$, $U=t^3-t-a$ and $V=-(t^3+t-a)$, reversing the earlier sign of $V$ just in this section. We have $P'=n D$, $D=T^4+\ell T+d$ and $R'D-RD'=n$. Division shows $R=D(T^3+p)+jT$, $jd=n$. Indeed the derivative of the quotient must vanish by degree, a remainder of degree two or three has a nonzero Wronskian leading term, and the constant term of a linear remainder must vanish.

Write $[f]=m(f)/n$. The perpendicular has basis $1,t,t^2,t^3,t^5$ since the moments through degree nine and at eleven vanish. Neither mean is affine by the seven-label bound. Expansion of $P'/P$ gives

$$
[t^6UV]=0,\qquad [t^{15}UV]=-pd,\qquad [t^6(KU-V^2)]=1 .
$$

The cubic tests force both fifth coefficients to be nonzero and $p=0$. Now $[t^{15}(KU-V^2)]=j\ell-\ell^3$. Thus the ratio $r$ of the second coefficient to the fifth satisfies $r^3=\ell^3-j\ell$ on either side. Normalize both fifth coefficients to one. The tests against $UV^2,U^2V$ allow both means to be written as $X=t^5+r t^2+(1-d)t$ after permitted affine subtractions. The two remaining linear tests are

$$
[X(KV^4+U^2V^3)]=B+(d+1)^2=0,\qquad
[X(KU^4-V^2U^3)]=B-(d+1)^2=0,
$$

where $B=Kd(\ell-r)+(d+1)(\ell^2-\ell r-j)$. See the [coefficient check](../checks/endpoint_count.py). Thus $d=-1$, $r=\ell$, then $\ell=0$ since $j\ne0$, so $a=-K$.

The function $Z=t^2D=t^6-t^2$ takes only $0,-j$ since $R=t(t^2D+j)$. Put $W=c+h$. The marked identities give $m(W)=0$, $m(Wu)=m(Wv)=1$, and $W$ annihilates all homogeneous quadratics in $u,v$. Thus $m(Wt)=-K$, $m(Wt^3)=m(Wt^2)=m(Wt^6)=0$. Since $Z^3=j^2Z$ we get $m(W^3 Z)=j^{-2}m(WZ)^3=0$, whence $m(W^3t^2)=0$. The lower-block contraction gives $m(W^3UV)=0$. Expanding $UV=t^2-(t^3-a)^2$ gives $a m(Wt)^3=0$, a contradiction.

This leaves the [eleven-pair problem with $e\ne1$](eleven-pairs.md). The [difference constraints and elimination](eleven-exclusion.md) exclude this last case.
