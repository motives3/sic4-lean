# Parallel levels with zero fourth moments

We complete the [proportionality argument](parallel-levels.md) when both endpoint fourth moments vanish. Let $s=u+\rho v$, $\rho\ne0$, and suppose

$$
s^3=\alpha+\beta s,\qquad m(u^4)=m(v^4)=0 .
$$

We work in the [regular coordinates](marked-identities.md). Since $m(hs)=1$, we have $\beta\ne0$. Let $m_r$ denote summation on the level $s=r$ for a root of $T^3-\beta T-\alpha$. Its indicator is $1-(s-r)^2/\beta$. The low moments give

$$
 m_r(1)=m_r(u)=m_r(v)=m_r(x)=m_r(y)=0,\qquad
 m_r(h)=-r/\beta,\quad m_r(c)=-\rho r/\beta .
$$

Pairing the relation with $u,v$ gives $m(u^3v)=m(uv^3)=0$. Thus $m_r(u^2)=0$ by expansion, including $m(u^2v^2)=0$. The cube contractions at a normalized regular mark give $m(u^4v)=0$ and $m(u^2v^3)=-m(v^4)=0$. Multiplying the relation for $s^3$ by $u^2$ gives $m(u^5)=0$ and hence $m(su^4)=0$. Consequently $m_r(u^4)$ is independent of $r$.

Each level size is divisible by three. We first give a comparison for triples with common endpoints, then treat the possibilities of three and two occupied levels.

## Comparing triples

Consider three labels with the same $(u,v)$ and with both middle sums zero. Index them by $i\in\mathbb F_3$. Then $x=x_0+a i$, $y=y_0+b i$ with $ab\ne0$ by [independence on triples](incidence.md). Write $c=c_0+c_1 i+c_2 i^2$ and $h=h_0+h_1 i+h_2 i^2$. The sum of the opposite off-diagonal entries is $2-ab$, by taking differences, and their product is $-1$. The affine function $G_{i,i+1}$ therefore cannot have nonzero slope. Its slope and the quadratic coefficient of the diagonal give

$$
 u h_2=v c_2=ab\ne0.
$$

Put $\theta=u h_1+b x_0$. The two directed entries on the triple are $1+ab\pm\theta$. In particular $\theta^2=(1+ab)^2+1$.

We need the following comparison. In a collection of disjoint such triples, if at least one $\theta$ is nonzero, we may orient each index so that $a/u$ and $b/v$ are common across the collection. All blocks between these triples then depend only on the difference of the indices.

Here is a direct proof. Write on triple $k$, with index $i$,

$$
 x/u=P_k+d_k i,\quad y/v=Q_k+e_k i,\qquad
 c/u=R_k+f_k i+d_ke_k i^2,\quad h/v=S_k+g_k i+d_ke_k i^2.
$$

In particular $g_k+e_kP_k=-f_k-d_kQ_k=\theta_k/(u_kv_k)$. For two triples $k,l$ indexed by $i,j$, divide the two directed entries by $u_kv_l$ and $u_lv_k$ respectively. Both have pure quadratic terms $d_ke_k i^2+d_le_l j^2$. Their mixed coefficients are $d_ke_l,d_le_k$, and their linear coefficient pairs are

$$
 (f_k+d_kQ_l,\ g_l+e_lP_k),\qquad (g_k+e_kP_l,\ f_l+d_lQ_k).
$$

The product is constant on $\mathbb F_3^2$. Reducing by $i^3=i,j^3=j$, its $i^2j$ coefficient is $(d_le_k-d_ke_l)(f_k+d_kQ_k)$. Comparing with a triple of nonzero $\theta_k$ forces $e_k/d_k$ to be a common value $\lambda$. Set $X=d_k i$, $Y=d_l j$. The two quadratics now have the form

$$
 C+MX+NY+\lambda(X-Y)^2,\quad C'+M'X+N'Y+\lambda(X-Y)^2
$$

with $M+N+M'+N'=0$. In the reduced product the quartic term contributes
$\lambda^2(d_k^2X^2+d_l^2Y^2-(d_k^2+d_l^2)XY)$ to the quadratic part. Evaluating that part at $(1,1)$ yields $(M+N)(M'+N')=0$. Hence both sums vanish. Subtracting the coefficients of $X^2$ and $Y^2$ gives $d_k^2=d_l^2$. Orienting the indices proves the comparison.

For later use take a first triple with $(u,v)=(U,V)$ and $ab=-j$. By the middle shears in the [normalization](parallel-levels.md) we may set $x_0=y_0=0$. Normalize the coordinates of **all** labels by

$$
 z=u/U,\quad w=v/V,\quad X=x/a,\quad Y=y/b,\quad H=Uh,\quad C=Vc.
$$

Now $G_{kl}=-1+z_kH_l-jX_kY_l+C_kw_l$. On the first triple $z=w=1$, $X=Y=i$, $H=H_0+\theta i-ji^2$, $C=C_0-\theta i-ji^2$, where $H_0+C_0=-1$. Every other exterior label obeys

$$
 j(1+z+w)+zw+j\theta(wX-zY)=0. \tag{1}
$$

Indeed the two entries against $i$ are

$$
 -1+zH_0+C+(\theta z-jX)i-jzi^2,\qquad
 -1+H+C_0w+(-\theta w-jY)i-jwi^2.
$$

Use the coefficient of $i^2$ in their product reduced modulo $i^3-i$, then $zH+Cw-jXY=-1$ and $\theta^2=j^2+j-1$.

## Three occupied levels

There is a level of size three. Denote its value by $t$. Since the sums of $u$ and $u^2$ on it are zero, $u$ is constant there, and so is $v$. Thus $m_r(u^4)=0$ for every $r$. The level is a triple as above. Its outer sums give $h_2=t/\beta$ and $c_2=\rho t/\beta$. Hence $t\ne0$,

$$
 U=\rho V=-t,\qquad ab=-j,\qquad j=t^2/\beta .
$$

For another level put $\sigma=r/t$, so $z+w=-\sigma$. With the normalized variables above, subtracting the level indicators gives

$$
\begin{gathered}
 m_r(z^k)=0\quad(0\le k\le4),\qquad
 m_r(X)=m_r(Y)=m_r(zX)=m_r(zY)=0,\\
 m_r(X^2)=m_r(Y^2)=-1,\qquad m_r(XY)=1+\sigma^2,\qquad
 m_r(cu)=\rho j,\quad m_r(hv)=j/\rho .
\end{gathered}
$$

For the second moments use $m_r(f)-m_t(f)=(t^2-r^2)m(f)/\beta+(t-r)m(sf)/\beta$. In these products $m(sf)=0$, and the ordinary sums vanish except $m(XY)=-1/j$. The shears do not change these facts.

**An additional six-point level cannot have $r\ne0$.** First suppose $z$ takes at least three values there. If $\theta=0$, (1) is a quadratic in $z$ with nonzero leading term, which is impossible. Otherwise multiply (1) by $z$ and sum to obtain $m_r(z^2(X+Y))=0$. The span of $1,z,z^2$ is a totally isotropic three-space in the six-dimensional label space and thus equals its orthogonal complement. It contains $X+Y$. But $m_r((X+Y)^2)=-\sigma^2\ne0$.

If there are two values, each occurs three times by the sums of $1,z$. The sums of $X,Y$ on each triple vanish separately by the tests against $1,z$. At least one of the three triples, including the first one, has nonzero $\theta$. Indeed if all three parameters vanished, their three slope products would belong to $\mathbb F_9$ by $(1+ab)^2=-1$. In particular $j^2+j-1=0$. Then $j$ has norm $-1$ to $\mathbb F_3$, so $\sigma=1\pm1/\sqrt j$ has square outside $\mathbb F_9$. This contradicts $m_r(xy)=-j(1+\sigma^2)$, the negative sum of the two slope products on that level.

Apply the comparison. The normalized slopes of $X,Y$ on each new triple are its $z_i,w_i$. The sums of $c,h$ there are therefore $j z_i/V,j w_i/U$. The level sums imply $z_1+z_2=w_1+w_2=\sigma$. Yet each $z_i+w_i=-\sigma$, giving $2\sigma=-2\sigma$, impossible.

For a single value of $z$, both endpoints would be constant on the six labels. The row span and the column span would each have dimension at most three, contrary to [the five-label incidence bound](incidence.md).

**The remaining sizes are $3,3,9$.** At the second triple the same outer-sum calculation gives $m_r(xy)=r^2/\beta$. Comparing with $-j(1+\sigma^2)$ gives $r=-t$. The third level is zero and $j=1$. Reverse the first index if needed to set $\theta=1$, and use the outer shear to set $H_0=C_0=1$.

On the second triple $z=w=-1$ and (1) gives $X=Y$. The comparison allows us to write $X=Y=p+i$ there, reversing the second index. The cross entries depend only on the **sum** of the two indices after this reversal. Their linear coefficients therefore give

$$
 H_i=h+(1-p)i+i^2,\qquad C_i=c+(-1-p)i+i^2.
$$

The diagonal gives $h+c=1-p^2$. The two cross entries at index sum $a$ are $1+h+(1-p)a+a^2$ and $1+c+(-1-p)a+a^2$. Equating their product to $-1$ gives

$$
 c-h=-p^3-p,\qquad p^6+p^4+p^2-1=0.
$$

There cannot be even one further label with $w=-z$. To verify this last small elimination, impose the diagonal and (1) and the six opposite products against the two displayed triples. The [exact checker](../checks/proportion_zero.py) computes the reduced Gröbner basis over $\mathbb F_3$ in the variables $C,H,X,Y,z,p$ and obtains the unit ideal. These are polynomial equations, so the contradiction persists over the algebraic closure.

## Two occupied levels

Only the zero level can be empty, by the first moment of $h$. Thus the remaining levels are $\tau=\pm1$ for $\tau=A u+B v$ with $A,B\ne0$. On either level the sum of a product is given by the weight $(1\pm\tau)/2$. On the plus level the Gram matrix of $1,u,h,c,x,y$ is

$$
 \frac12\begin{pmatrix}0&M&0\\M^{\mathsf T}&K&0\\0&0&J\end{pmatrix},
 \qquad
 M=\begin{pmatrix}A&B\\1&0\end{pmatrix},\quad
 K=\operatorname{diag}(B,-A),\quad J=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$

This follows by the marked cubic contractions. Both signs give rank six, so the sizes are six and nine. Change the signs of $A,B$ if needed so the plus level has six labels. The square evaluation matrix is invertible. Contracting each evaluation row with the inverse Gram and its transpose yields

$$
 1=2\big(-B u^2+A v^2+2(uh+vc+xy)\big)=B u^2-A v^2-1 .
$$

Indeed $M^{-1}(1,u)^{\mathsf T}=(u,v)^{\mathsf T}$. Substituting $v=(1-Au)/B$ gives a polynomial in $u$ of degree at most two with nonzero linear coefficient. There must be two values because $1,u$ are independent on the level. Their sums against $1,x,y$ show, as above, that we have two triples with zero middle sums.

Write $a_i,b_i$ for their slopes and $\delta_i=a_i b_i$. The zero sums of $cu$ and $hv$ imply

$$
 \sum_i\delta_i u_i/v_i=\sum_i\delta_i v_i/u_i=0.
$$

The two ratios $u_i/v_i$ are distinct, since $A u_i+B v_i=1$. They must be opposite, so $\delta_1=\delta_2$. The sum of $xy$ equals $1/2=-1$, hence both slope products are $-1$. In particular both $\theta_i$ are nonzero.

Normalize the first triple as before with $j=\theta=H_0=C_0=1$. By comparison and the sum of $x^2$, the second triple has

$$
 z=k,\quad w=-k,\quad k^2=-1,\qquad X=p+ki,\quad Y=q-ki .
$$

Equation (1) gives $p+q=k$. The normalized $H_i$ on this triple has quadratic coefficient $-1/k=k$. In the entry from the first triple at index $a$ to the second at index $i$, the coefficient of $a$ is $k-q=p$ and that of $i$ is the linear coefficient of $H_i$. Dependence only on $a-i$ gives $H_i=h-pi+ki^2$. The directed entry within the second triple from $0$ to $1$ is now $1+k(-p+k)+kp=0$, contradicting reciprocity. This completes the proof.
