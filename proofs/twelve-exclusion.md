# Excluding twelve endpoint pairs

**Theorem.** Under the [additive and nonzero fourth-moment assumptions](marked-identities.md) at a normalized regular mark in characteristic three there are at least thirteen distinct endpoint pairs among the fifteen exterior labels.

The [eleven-pair exclusion](eleven-exclusion.md) gives at least twelve pairs, each occurring once or twice. Suppose twelve occur. There are three doubletons and nine singletons. By [independence of the middle means](fiber-means.md) the two means of $x,y$ on these twelve fibers are linearly independent modulo $1,u,v$.

Use the additive parametrization
$$
 U=T^3+bT-a,\quad V=T^3+eT-a,\quad
 b=e+1,\quad u=keU,\quad v=kbV,\quad S=keb\ne0.
$$
Write $m$ for the sum over the fifteen labels and $n_j=m(T^j)$, $n=n_{10}\ne0$. Let $D,R$ be the monic products on doubletons and singletons in the coordinate $T$, and $\Pi=D^2R$ with $\pi=[T^{12}]\Pi$. The [marked moments](marked-identities.md) give
$$
 \Pi'=DE,\qquad E=R'D-RD',\qquad
 \Pi'=n_8T^6+nT^4+n_8(\pi-1/S)T^3+n(a+1/k+\pi)T+\text{constant},
 \quad n_8=(1-e)n.
\tag{1}
$$
In particular $\deg E\le3$. The polynomial $E$ has no zero on the support of $D R$, since
$$
 M(s)=m\left(\frac1{s-T}\right)=\frac{E(s)}{D(s)R(s)}
$$
has simple poles with nonzero residues at every support point. On division of $R$ by $D$, the quotient has derivative zero (a nonzero derivative contributes degree at least six to $E$). The remainder is at most linear (a quadratic gives degree four in $E$).

## The two cubic tests

The twelve-dimensional space of functions on the support has the nondegenerate pairing $(X,Y)\mapsto m(XY)$, since weights are one or two. Set
$$
 Q=\langle 1,T,T^2,T^3,T^4,T^6\rangle,\qquad
 L=\langle 1,u,v\rangle=\langle 1,T,T^3\rangle.
$$
These are precisely the functions of degrees at most two and one, respectively, in $u,v$. Both $Q$ and $Q^\perp$ have dimension six. The latter contains $L$ and the two middle means. Set
$$
 f=u-v^2,\qquad g=v+u^2 .
$$
For $X$ in $L$ or either middle mean the [cubic identities](marked-identities.md) give
$$
 m(X^3 f)=m(X^3 g)=m(X^3 uv)=0 .
\tag{2}
$$
Cubing commutes with fiber means because multiplicities are in the prime field. The space spanned by $L$ and the two means has dimension five. Consequently on $Q^\perp$ the map $X\mapsto (m(X^3 f),m(X^3 uv))$ has rank at most one. Indeed, after taking cube roots it is a linear map.

At any simple zero $s$ of $E$, the function $1/(T-s)$ is in $Q^\perp$ by division and $M(s)=0$. For every polynomial $J$ of degree at most six,
$$
 m\left(\frac{J(T)}{(T-s)^3}\right)=-M'(s) J'(s).
\tag{3}
$$
Here the inverse first and third powers have zero sum, the inverse second power sums to $-M'(s)\ne0$, and the polynomial part has zero sum by $n_0=\cdots=n_7=0$.

## When $e=1$

In this case $\deg E=1$. The remainder on dividing $R$ by $D$ must be a nonzero constant $j$, whence $E=-jD'$. Write $z=T-r$ at its simple zero. Thus $D=z^3+l z^2+d$ with $l\ne0$, and (1) gives $\Pi'=n z D$. Comparing the coefficient of $z^3$ gives $l=r$, hence $r\ne0$. The function $T^2$ belongs to $Q^\perp$ since $n_8=0$. Now
$$
 m(T^6uv)=0,\qquad m(T^6 f)=k^2 n\ne0.
$$
Indeed $UV=(T^3-a)^2-T^2$, $n_9=n_{12}=0$, and the coefficient of $T^4$ in $V^2$ is $-1$. But $(uv)'(r)=S(u(r)+v(r))\ne0$ since $u+v=kT$ here. Using (3) at $r$ gives rank two, a contradiction.

## When $e\ne1$ and the doubletons are not collinear

Now $\deg E=3$, so the remainder on dividing $R$ by $D$ is $j(T-r)$ for some $j\ne0$. In $z=T-r$ write
$$
 D=z^3+l z^2+q_1 z+d,\qquad E=j(D-zD')=j(z^3-l z^2+d).
$$
Here $d\ne0$ by coprimality. Noncollinearity of the three endpoint pairs means $l\ne0$, since $\langle1,u,v\rangle=\langle1,z,z^3\rangle$. Therefore $E$ has three simple zeros. By (3), a rank of at most one would make a nonzero linear combination of
$$
 f'=S(1+v),\qquad (uv)'=S(u+v)
$$
vanish at all three zeros. These polynomials are independent and have zero $z^2$ coefficient. No such combination is divisible by $E$.

## The triple pole of the middle means

The only remaining case is $e\ne1$, $l=0$. Write $q=1/(1-e)$. By (1), $j=n_8$ in the preceding notation and $q_1=q$. Put $w=d/q\ne0$. We have
$$
 D=z^3+qz+d,\qquad E=n_8 z^3,\qquad
 R=D(z^6+c z^3+h)+j_0 z^3,\quad j_0=-n_8/q\ne0,
\tag{4}
$$
by replacing the remainder $n_8 z$ by $n_8(D-z^3-d)/q$. In particular $h\ne0$. Comparing degree twelve of $\Pi$ and degrees three and one of (1) gives
$$
 c=\pi-r^3,\qquad c=1/S-q r+d,\qquad a=r^3-c-1/k.
\tag{5}
$$
Indeed the $z^{12}$ coefficient in $(z+r)^{15}$ is $-r^3$ and $\Pi'/n_8=z^3D$.

We first show $c=0$. The rank bound following (2) implies there is a nonzero combination $J=A f+B uv$ with $m(X^3J)=0$ for every $X\in Q^\perp$. Taking cube roots and using nondegeneracy gives $J=W^3$ on the support for some $W\in Q$. The polynomial $J$ does not itself have zero derivative, by independence of $f',(uv)'$. Thus
$$
 W^3-J=D R\, H,\qquad H\ne0,\quad\deg H\le6.
$$
In $z$ the top terms of $D R$ are
$$
 z^{12}-qz^{10}+(c-d)z^9+q^2z^8-q(c+d)z^7+\cdots .
$$
The coefficients of $z^{17},z^{16},z^{15},z^{14},z^{13}$ of $W^3-J$ all vanish, as $W$ has zero $z^5$ coefficient. Thus writing $t=[z^6]H$ gives
$$
 ([z^5]H,[z^4]H,[z^3]H,[z^2]H,[z]H)
   =(0,tq,t(d-c),0,-tqc),
 \quad H=tD(z^3-c)+s .
$$
Set $Z=z^3$. In the decomposition by powers modulo three, the $z^2\overline{\mathbb F}_3[Z]$ part of $W^3-J$ is a scalar times $z^2$, since $u,v$ are sums of constants, $z$ and $Z$ terms. On the right the corresponding part is
$$
 z^2 q^2\big(s(Z^2+cZ+h)+t j_0 Z(Z-c)\big).
$$
Indeed the other terms are a multiple of $D^3$ by a polynomial in $Z$ and the term $s j_0 Z D$. Therefore $s=-t j_0$ and $c(s-t j_0)=0$. As $H\ne0$ we obtain $c=0$.

## A square moment on the line of doubletons

By (5) now $r=w+1/(qS)$ and $a=r^3-1/k$. Hence
$$
 u=1+S(z+w+z^3/b),\qquad v=-1+S(z+w+z^3/e).
$$
Write $H_i=m(z^{-i})$. Expanding $M$ at $r$ gives
$$
 H_1=H_2=H_3=0,\qquad H_4=-n_8/(d^2h)\ne0,\qquad H_5=H_4/w\ne0,\qquad H_6=0 .
$$
Here the coefficient of the linear term in $1/(D R)$ divided by its constant is $-2q/d=1/w$, and $H_6=H_2^3$.

The six functions $1,z,z^3,z^{-1},z^{-2},z^{-3}$ are a basis of $Q^\perp$. Orthogonality follows by division and the displayed inverse moments. Independence follows by clearing $z^3$ and comparing on twelve values. Moreover
$$
 f+g=(u+v)(1+u-v)
       = (S^2/(eb))\,z^4 + L_1 z^3+L_2 z^6
$$
for some constants $L_i$, using the formulas above and characteristic three. Thus the cubic test against $f+g$ kills the coefficient of $z^{-3}$ in either mean. Indeed the pairings with $z^{-3},z^{-6}$ vanish, whereas the pairing with $z^{-9}$ is $S^2H_5/(eb)\ne0$.

Subtracting affine functions from the actual coordinates $x,y$ now gives coordinates $X$ with means $A/z+B/z^2$. The [middle square identity](marked-identities.md) says $m(X^2 D)=0$ since $D$ is affine in $u,v$. The doubletons are zeros of $D$, so the same equation holds for the mean. It reads
$$
 0=m((A/z+B/z^2)^2 D)=B^2 d H_4.
$$
Consequently both means modulo $1,u,v$ belong to the same line spanned by $1/z$, a contradiction. This proves the theorem.

## The middle test space for all remaining support sizes

**Corollary.** Let $s$ be the number of distinct endpoint pairs, now $13\le s\le15$. Define $Q,L,f$ as above in the $s$-dimensional space of functions on the support. The map on $Q^\perp$ given by
$$
 X\ \longmapsto\ \big(m(X^3 f),m(X^3uv)\big)
$$
has rank two, measured after taking cube roots. The kernel modulo $L$ has dimension exactly $s-11$. At $s=13$ this quotient is generated by the two middle means.

Indeed if the map has smaller rank, the same duality argument gives $W\in Q$ and $J=A f+B uv$ with $(A,B)\ne(0,0)$ and $W^3-J=D R\,H$ as a polynomial identity, where the monic products $D,R$ on doubletons and singletons now have degrees $15-s,2s-15$. Write $\tau=[T^{18}]W^3$. Since $W$ has zero $T^5$ coefficient,
$$
 \deg(W^3-J-\tau T^{18})\le12.
$$
By (1), $\Pi=D^2R$ has no terms of degrees $14,13,11,10$. Thus $\deg(\Pi(T)(T^3-\pi)-T^{18})\le12$. Subtraction gives
$$
 \deg\big(D R\,[H-\tau D(T^3-\pi)]\big)\le12.
$$
Since $D R$ has degree $s\ge13$, we obtain $W^3-J=\tau\Pi(T)(T^3-\pi)$. Differentiation gives $-J'=\tau\Pi'(T)(T^3-\pi)$, impossible since the left side is nonzero of degree at most three and the right side is either zero or of degree at least seven. This proves the rank assertion. As $\dim Q^\perp=s-6$ and $\dim L=3$, the dimension claim follows. At $s=13$ use the independence of the two means modulo $L$.
