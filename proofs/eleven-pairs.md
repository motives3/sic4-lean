# Eleven endpoint pairs in characteristic three

The eleven-pair case leads to two rational functions with the same poles. The cubed middle coordinates determine the ratio of their residues. The outer coordinates then impose a further equation on the possible locations of the pairs. We use these facts to bound the dimension of the space of endpoint data.

## Statement and hypotheses

Work over an algebraically closed field of characteristic three. At a simultaneous regular mark use the normalization of [Marked identities](marked-identities.md). The fifteen exterior rows and columns are

$$
(-1,u,x,c),\qquad (1,h,y,v)^{\mathsf T}.
$$

Write $m$ for summation over these fifteen labels, counting repetitions. Assume the additive parametrization

$$
\begin{aligned}
U&=T^3+bT-a, & V&=T^3+eT-a, & b&=e+1,\\
u&=keU, & v&=kbV, & keb&\ne 0.
\end{aligned}
$$

Here $T=U-V$ distinguishes the endpoint pairs $(u,v)$. Suppose $e\ne1$, $m(T^{10})\ne0$, and exactly eleven distinct pairs occur. By [Endpoint multiplicities](endpoint-multiplicities.md), four occur twice and seven occur once. Put

$$
K=1-e,\qquad q=K^{-1},\qquad \ell=(keb)^{-1}.
$$

**Theorem.** In a translated coordinate $z=T-r$, the monic products $D,R$ on the four repeated values and the seven single values, respectively, have the form

$$
\begin{aligned}
D(z)&=z^4+pz^2+dz+pt, & R(z)&=z^3D(z)+jz,\\
t&=p-q, & d&=qr-\ell, & w&=Kd,\\
r^3-a-1/k&=tw, & m(T^8)&=-jp.
\end{aligned}
$$

Here $jptd(p-K)(t-w^2)\ne 0$. The locus of possible tuples $(e,k,a,r,p,j)$ has dimension at most two. This preliminary bound uses only part of the system. The [eleven-pair exclusion](eleven-exclusion.md) shows that the difference data rule out every extension.

## 1. The derivative and the two poles

Let $n_i=m(T^i)$ and $n=n_{10}$. Every polynomial of degree at most three in $U,V$ sums to zero by the marked moments. Since $T,T^3$ are affine in $U,V$, this gives $n_0=\cdots=n_7=n_9=0$. Cubing gives $n_{12}=n_{15}=0$. Expanding the vanishing moment $m(U^2V^2)$ gives $n_8=Kn$. Further,

$$
m(U^4)=m(UV^3)=bn,\qquad m(V^4)=m(U^3V)=en.
$$

The marked contractions $m(u^3v^2)=m(u^4)$ and $m(u^2v^3)=-m(v^4)$ now give

$$
\begin{aligned}
e(an+e n_{11}-n_{13})&=m(U^3V^2)=e n/(kb),\\
b(an+b n_{11}-n_{13})&=m(V^3U^2)=-b n/(ke).
\end{aligned}
$$

Hence $n_{11}=-\ell n_8$ and $n_{13}=(a+1/k)n$.

Let $\Pi=D^2R$ be the full product, initially in the coordinate $T$, and let $\pi$ denote its coefficient of $T^{12}$. Expanding $\Pi'/\Pi$ at infinity gives

$$
\frac{\Pi'(T)}{n_8}
=T^6+qT^4+(\pi-\ell)T^3+q(a+1/k+\pi)T+\text{constant}.
$$

Indeed the expansion starts in degree $-9$. Thus the derivative has degree six, and the only powers of $\Pi$ above degree seven are multiples of three.

Since $\Pi'=D(R'D-RD')$, the Wronskian $R'D-RD'$ has degree two. Divide $R$ by $D$. A nonzero derivative of the quotient would contribute a term of degree at least eight, whereas the Wronskian of the remainder has degree at most six. For a remainder of degree $i\le3$ the prospective coefficient in degree $i+3$ is $i-4$ times its leading coefficient. The remainder is therefore linear. Write it as $jz$ with $z=T-r$, so

$$
R=(z^3+C)D+jz,\qquad R'D-RD'=j(D-zD').
$$

The cubic coefficient in $D$ must vanish. Writing $p$ for its quadratic coefficient, comparison of the leading term and the $z^4$ coefficient of $\Pi'$ gives

$$
D=z^4+pz^2+D_1 z+pt,\qquad R'D-RD'=-jp(z^2-t),\qquad t=p-q.
$$

In particular $-jp=n_8\ne0$. Coprimality of $D,R$ gives $pt\ne0$. The coefficient of $T^{12}$ in $\Pi$ is $C+r^3$. Comparing the coefficients of $T^3,T$ in $\Pi'/n_8$ yields

$$
D_1=C+d,\qquad \Psi:=r^3-a-1/k=KpD_1-d.
$$

For an indeterminate $s$ the logarithmic derivative in the new coordinate is

$$
M(s)=m\left(\frac1{s-z}\right)=\frac{-jp(s^2-t)}{D(s)R(s)}.
$$

The two roots $\alpha,-\alpha$ of $s^2-t$ are distinct. Neither can lie on $DR$, since $M$ has simple poles with nonzero residues at every value of $z$.

## 2. Means on the fibers

Each fiber has size one or two, so its mean is defined in the field. The means of $x$ and $y$ are orthogonal, in the multiplicity pairing on the eleven values, to

$$
1,z,z^2,z^3,z^4,z^6.
$$

These six polynomials span the quadratics and lower terms in $U,V$. The five functions

$$
1,U,V,\frac1{z-\alpha},\frac1{z+\alpha}
$$

are a basis of the orthogonal complement. Indeed polynomial division, the low moments and $M(\pm\alpha)=0$ give orthogonality. Clearing denominators and comparing on eleven points gives independence.

For either middle coordinate the vector of two pole coefficients is nonzero. Otherwise the mean of $x$, for example, would be affine in $U,V$. The identity $m(xUV^2)=0$ removes its $V$ coefficient because $m(UV^3)=bn\ne0$ and $m(U^2V^2)=0$. The seven singleton rows would then lie in a three-dimensional subspace, contradicting the seven-label spanning property. The same argument for $y$ uses $m(yU^2V)=0$.

Set $f=u-v^2$ and $g_0=v+u^2$. The marked identities give

$$
m(x^3 f)=m(y^3 g_0)=m(x^3uv)=m(y^3uv)=0.
$$

In fact both cubed coordinates annihilate both $f$ and $g_0$. To see this, $f-g_0-uv=(u-v)-(u-v)^2$ is the cube of a polynomial of degree at most two in $T$, since $u-v=-k(T^3-a)$. Both $x,y$ annihilate that polynomial. The equations also hold after subtracting affine functions of $U,V$ from either middle coordinate. Indeed $1,u^3,v^3$ annihilate $f,g_0,uv$ by the endpoint moments, including

$$
m(u^5)=-m(u^4),\qquad m(v^5)=m(v^4),\qquad
m(u^4v)=m(uv^4)=0.
$$

For the fifth powers, expand in $T$ using the moments in Section 1.

Let $F_i$ be the two pole coefficients of one of the means, with $i$ ranging over $\alpha,-\alpha$. After its affine part is removed, call the corresponding coordinate $\xi$. For every polynomial $J$ of degree at most six,

$$
m(\xi^3J)=\sum_i F_i^3 H_i J'(i),\qquad
H_i=m\left(\frac1{(z-i)^2}\right)=-M'(i)\ne0.
$$

Cubing commutes with the fiber mean because its size belongs to the prime field. In the expansion of $J(z)/(z-i)^3$ about $i$, the inverse first and third powers sum to zero. The polynomial part has degree at most three and also sums to zero.

Now $u'=v'=1/\ell$, so applying this formula to $f,g_0$ gives

$$
\sum_i F_i^3 H_i(v(i)+1)=\sum_i F_i^3 H_i(u(i)-1)=0.
$$

At the two poles,

$$
\begin{aligned}
b\ell(u(i)-1)&=bw+\Psi+(b+t)i,\\
e\ell(v(i)+1)&=ew+\Psi+(e+t)i.
\end{aligned}
$$

The determinant vanishes precisely when $\Psi=tw$. Combining this with $\Psi=KpD_1-d$ and $D_1=C+d$ gives $C=0$ and $D_1=d$. This proves the asserted polynomial forms. We now have

$$
D(i)=-qi(i-w),\qquad R(i)=i(tD(i)+j),\qquad
H_i=\frac{-jp}{D(i)(tD(i)+j)}.
$$

In particular $w^2\ne t$. Since $b+t$ and $e+t$ cannot both vanish, the two equations reduce to

$$
\sum_i F_i^3 H_i(i+w)=0. \tag{1}
$$

Both coefficients are nonzero. The coefficient vectors for $x,y$ are proportional, since their cubes belong to the same one-dimensional kernel and cubing is an automorphism.

## 3. Two linear equations in the pole coefficients

Subtract a combination of $1,U$ from the mean of $x$. Its remaining part is

$$
\sum_i F_i\left(\frac1{z-i}-\frac Kb V\right).
$$

Indeed $m(xUV^2)=0$, $m(UV^3)=bn$, and division gives $m(UV^2/(z-i))=n_8$. For $y$ subtract a combination of $1,V$ and use the analogous expression with $KU/e$ and a proportional coefficient vector.

We need two more marked identities,

$$
m\big(x(v^4+u^2v^3)\big)=0,\qquad
m\big(y(u^4-u^3v^2)\big)=0.
$$

In the marked contraction for $v^3$, the two expressions for entry $(3,2)$ are $-m(xv^4)$ and $m(xu^2v^3)$, since the column cubic has entry $113$ equal to $1$. For $u^3$, entry $(2,1)$ is both $-m(yu^4)$ and $-m(yv^2u^3)$ by the row cubic entry $133$ equal to $-1$. The affine subtractions just made preserve the equations by the moments in Sections 1 and 2, together with $m(u^3v^3)=m(uv)^3=0$.

Write $[P]=m(P)/n_8$ and define

$$
\begin{aligned}
A_x&=b^2\ell V^4+e U^2 V^3,&
P_x(i)&=b[A_x/(z-i)]-K[V A_x],\\
A_y&=e^2\ell U^4-b U^3 V^2,&
P_y(i)&=e[A_y/(z-i)]-K[U A_y].
\end{aligned}
$$

The two marked identities, scaled by nonzero constants, now read

$$
\sum_i F_i P_x(i)=\sum_i F_i P_y(i)=0. \tag{2}
$$

Use $i^2=t$ to write $P_x(i)=a_x+s_x i$ and $P_y(i)=a_y+s_y i$. Expansion gives

$$
\begin{aligned}
\frac{a_x-ws_x}{e}-\frac{a_y-ws_y}{b}
   &=K(p-K)^2(t-w^2),\\
e^2s_x+b^2s_y&=ebK^2dp(p-K).
\end{aligned} \tag{3}
$$

When $p=K$ the individual expressions simplify to

$$
P_x(i)=b^2 K\ell(i+w),\qquad P_y(i)=-e^2 K\ell(i+w).
\tag{4}
$$

Here is a short way to verify the expansions. Obtain $[z^n]$ for $0\le n\le18$ as the coefficient of $s^{-n-1}$ in $(s^2-t)/(D(s)R(s))$ at infinity. In each bracket involving a pole, replace $z^n/(z-i)$ by $\sum_{j=0}^{n-1} i^j z^{n-1-j}$ since $M(i)=0$. Then compare coefficients of $1,i$ after $i^2=t$. The [pole calculation](../checks/eleven_poles.py) implements these polynomial operations over the prime field.

## 4. Two exclusions

If $d=0$ then $H_\alpha=H_{-\alpha}$, so (1) gives $F_\alpha=F_{-\alpha}$. By (2) we have $a_x=a_y=0$. The first identity in (3) implies $p=K$.

Conversely, if $p=K$ then (2) and (4) give $\sum_i F_i(i+w)=0$. By (1) the two values $H_i/(i+w)^2$ must agree. Using $D(-i)=-qi(i+w)$, this becomes

$$
\frac{D(\alpha)}{t D(\alpha)+j}=
\frac{D(-\alpha)}{tD(-\alpha)+j}.
$$

Since $j\ne0$, one obtains $d=0$.

Suppose now that $p=K$ and $d=0$. Then

$$
\begin{aligned}
D&=(z^2+b)(z^2+e),\\
U&=b\ell+z^3+bz,\qquad V=-e\ell+z^3+ez,\\
UV&=-eb\ell^2+\ell z^3+W,\qquad W=z^2D.
\end{aligned}
$$

Put $\xi=c+h$. The marked entry $(3,1)$ gives $m(c^3uv)=1$ and $m(h^3uv)=-1$, hence $m(\xi^3 UV)=0$. By the marked first, second and third moments,

$$
m(\xi)=0,\qquad m(\xi U)=b\ell,\qquad
m(\xi V)=e\ell,\qquad m(\xi UV)=0.
$$

Thus $m(\xi z)=\ell$ and $m(\xi z^3)=0$, using $z=U-V-r$ and $z^3=-eU+bV+a-r^3$. It follows that $m(\xi W)=0$. The factorization $R=z(W+j)$ shows that $W$ is zero on the four doubletons and at $z=0$, and equals $-j$ on the other six labels. Consequently

$$
j^2 m(\xi^3W)=m(\xi W)^3=0.
$$

Pairing the expansion of $UV$ with $\xi^3$ now gives $0=\ell^4$, a contradiction. This proves $d\ne0$ and $p\ne K$.

## 5. Normalized parameters

If $\sum_i F_i=0$, equation (2) implies $s_x=s_y=0$, in contradiction to the second equation of (3). Normalize $\sum_i F_i=1$ and put $L=\sum_i F_i(i+w)$. The first equation of (3) shows that $L\ne0$. Introduce

$$
X=Kp,\quad Y=X-1,\quad S=K^2,\quad N=Kw^2,\quad
Z=L/w,\quad A=K\ell/w,\quad B=K^3j.
$$

All seven scalars are nonzero. We have $S\ne1$, $X\ne S$, $Y\ne N$. They satisfy

$$
\begin{aligned}
SXNZA &=(S-1)(X-S)^2\big((1+Z)N-Y\big),\\
SB &=-(S^2+1)X^2-(S^3-S-1)X-S(S^3+1)\\
   &\quad -(S-X)N-(S-1)XNZ,\\
NZ^3\big(B(Y+N)-Y^3\big)&=B(Y-N)^2.
\end{aligned} \tag{5}
$$

For the first two equations set $E_x=a_x+(L-w)s_x$ and $E_y=a_y+(L-w)s_y$. By (2) both vanish. The two left sides minus right sides are respectively $K^2(b E_x-e E_y)$ and $K(e^2 E_x+b^2 E_y)/(p-K)$, as one checks by the expansion of Section 3.

For the third equation write $F_i=-(1+(L-w)/i)$. In (1), substitute the expressions for $H_i$ and $D(i)$ from Section 2. Clearing denominators and adding over the two signs gives

$$
L^3\big(j(t+w^2)-q t^3\big)=w j(t-w^2)^2.
$$

Equivalently, the constant coefficient of
$(i+L-w)^3(i+w)^2(j-qt^2-qtw i)$ modulo $i^2=t$ is zero. Multiplying the displayed identity by $K^5/w$ gives the last equation of (5).

## 6. The outer coordinates

Here $c,h$ refer to the original marked coordinates. The affine subtractions used to study the middle coordinates do not change the variables in the following contractions. Keep $W=z^2D$ and put $O=K(p-K)$. Define

$$
\begin{aligned}
J_c&=O(e^2\ell U-bV^2)-eb(e+t)UV,\\
J_h&=O(b^2\ell V+eU^2)+eb(b+t)UV.
\end{aligned}
$$

The marked contractions give $m(c^3(u-v^2))=m(h^3(v+u^2))=0$. Combining these with the two values $m(c^3uv)=1$ and $m(h^3uv)=-1$ gives

$$
m(c^3J_c)=-(eb\ell)^2(e+t),\qquad
m(h^3J_h)=-(eb\ell)^2(b+t). \tag{6}
$$

Both left sides can be evaluated from the endpoint data alone. Indeed

$$
J_c'=e^2b(z^3-tz),\qquad J_h'=eb^2(z^3-tz),\qquad W'=p(z^3-tz).
$$

For $\xi=c,h$ write $J_\xi=\lambda_\xi W+\beta_\xi z^3+\gamma_\xi z^6+\text{constant}$, which is possible by these derivatives and the degree bound six. As $W^3=j^2 W$ on all labels,

$$
m(\xi^3J_\xi)
=\lambda_\xi\,m(\xi W)^3/j^2
 +\beta_\xi\,m(\xi z)^3+\gamma_\xi\,m(\xi z^2)^3.
$$

The moments needed are

$$
\begin{aligned}
m(cz)&=-e\ell, & m(hz)&=b\ell, & m(\xi z^2)&=r\,m(\xi z),\\
m(cW)&=-e\ell^2\big((b+p)O+b\big),&
m(hW)&=b\ell^2\big((e+p)O+e\big).
\end{aligned}
$$

For the second line substitute $z=U-V-r$ and $z^3=-eU+bV+a-r^3$ in

$$
W=(z^3)^2+pz z^3+d z^3+pt z^2.
$$

The outer coordinates have zero sum and annihilate every homogeneous quadratic in $U,V$. For $c$ only the coefficient of $V$ contributes, and for $h$ only that of $U$.

We record the resulting equations in the normalized parameters. Set $\tau=X-S$ and $\theta=NA(N-Y+NA^3)$. Then (6) is equivalent to

$$
\begin{aligned}
0={}&-SX^3(S-1)\tau^3N^2A^4\\
 &+B^2\big((S-1)Y\tau\theta-S^2X(S-1)\tau-XYNA^2\big),\\[3pt]
0={}&-S^2(S-1)^3(\tau+1)^3N^2A^4\\
 &+B^2\big((S-1)X\tau\theta-SX(S^2\tau+Y)\big).
\end{aligned} \tag{7}
$$

To check the change of variables, let $C_{\ast},H_{\ast}$ denote the differences between the left and right sides in (6), multiplied respectively by $K^{11}pj^2/(e\ell)^2$ and $K^{11}pj^2/(b\ell)^2$. Substitute

$$
e=1-K,\quad q=1/K,\quad d=w/K,\quad p=X/K,\quad
\ell=Aw/K,\quad j=B/K^3,\quad w^2=N/K.
$$

The right sides of (7) are, in order,

$$
H_{\ast}-C_{\ast}+S(C_{\ast}+H_{\ast})/K,\qquad
H_{\ast}-C_{\ast}+(S+1)(C_{\ast}+H_{\ast})/K.
$$

These combinations are invertible since $K\ne0$. The [parameter calculation](../checks/eleven_surface.py) verifies both expansions.

## 7. A dimension bound

Set

$$
g=Y/\tau,\qquad \rho=(Y-N)/(NZ),\qquad
P=1+\rho Z,\qquad Q=Z(\rho Z-1)-\rho^2.
$$

We have $g\ne0,1$, $\rho\ne0$ and $P=Y/N\ne0$. Substituting $N=Y/P$ in the first and third equations of (5) gives

$$
A=\frac{(S-1)\tau^2(1-\rho)}{SX},\qquad
B=\frac{Y^2 ZP}{Q}.
$$

In fact $NZ^3(Y+N)-(Y-N)^2=Y^2Z^2Q/P^2$. Multiplying this expression by $B$ gives $NZ^3Y^3\ne0$, so $Q\ne0$. Also $\rho\ne1$ since $A\ne0$.

The second equation of (5) becomes

$$
\alpha S^2+\beta Sg^2+\gamma g=0,\qquad
\alpha=PQ,\quad \beta=Z(P^2+Q),\quad \gamma=(\rho-1)ZQ. \tag{8}
$$

Indeed

$$
(S^2+1)X^2+(S^3-S-1)X+S(S^3+1)=S^2\tau^2+\tau Y.
$$

Use $(S-1)X=SY-\tau$ and multiply by $PQ/\tau^2$. The change is reversible on the indicated open set, since $X=(gS-1)/(g-1)$, $Y=X-1$ and $N=Y/P$.

Write $F$ for the ground field. The discriminant of (8) as a quadratic in $S$ is $\beta^2g^4-4\alpha\gamma g$. It has a simple zero at $g=0$ over $F(\rho,Z)$ and therefore cannot be a square in $F(\rho,Z,g)$. In the polynomial ring with $P,Q,Z,\rho(\rho-1)$ inverted the leading coefficient $\alpha$ is a unit. By primitivity, (8) defines an irreducible three-dimensional hypersurface there. The further nonvanishing conditions restrict this hypersurface to an open subset. This argument also covers values of $\rho,Z$ with $\beta=0$.

The second equation of (7) cuts the hypersurface properly. Use $S$ as a formal parameter over $F(\rho,Z)$. The branch of (8) at $S=g=0$ has

$$
g=-(\alpha/\gamma)S^2+\text{higher powers of } S.
$$

The series exists recursively because the coefficient of $g$ is a unit at the origin. Viewed over the Laurent series field, the point satisfies the nonvanishing conditions above. In fact $X$ and $\tau$ have constant term $1$, $Y$ has order two, and the orders of $N,A,B$ are respectively $2,-1,4$. Hence $\theta$ has order at least zero. The first summand of the second equation of (7) has order exactly two, since $\tau+1$ has constant term $2$ and $N^2A^4$ is a unit. The other summand has order at least eight. Thus the equation cannot hold identically on (8).

This proves the dimension bound for $(S,X,N,Z)$. Finally $K^2=S$ and $w^2=N/K$ leave finitely many choices for $K,w$. The substitutions in Section 6, together with $r=K(\ell+d)$, $k=1/(\ell eb)$ and $a=r^3-1/k-(p-q)w$, then recover the data in the theorem.

## Checking the calculations

From the repository root, with SymPy installed and Python assertions enabled, run

```sh
python -B checks/eleven_poles.py
python -B checks/eleven_surface.py
```

The first script verifies the translated coefficients, pole identities and scalings. The second verifies the equivalent outer equations and the quadratic change of variables. Both work with indeterminates over the field of three elements.
