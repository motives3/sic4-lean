# Endpoint moments at a marked line

Work over the algebraic closure of $\mathbb F_3$. Let $G$ have size 16, rank four, diagonal one and $G_{ij}G_{ji}=-1$ off the diagonal. Choose a factorization $G_{ij}=r_i s_j$ into rows and columns. A change of basis and reciprocal rescalings put a chosen pair at $r_0=e_0^t$, $s_0=e_0$, with

$$
r_i=(-1,A_i),\quad s_i=(1,B_i)^t,\qquad
A=(u,x,c),\quad B=(h,y,v)
$$

on the fifteen other labels. We write $m$ for summation on these labels. In the moment formulas $A_j,B_j$ denote coordinate functions when the index runs from 1 to 3.

**Hypotheses for the endpoint results.** We consider a mark in a basis with the following symmetric third moment tensors, listing only entries that can be nonzero and allowing all permutations:

$$
T_{133}=T_{223}=-1,\qquad U^{113}=U^{122}=1,\quad U^{112}=-\delta,
\qquad T_{ijk}=m(A_i A_j A_k),\quad U^{ijk}=m(B_i B_j B_k).
$$

We call this a normalized regular mark. The frame identities and cube contractions below use no additive hypothesis. For the endpoint count assume in addition

$$
u^3+\lambda v^3=\alpha+\beta u+\gamma v,\qquad \lambda\ne0,
\qquad (m(u^4),m(v^4))\ne(0,0).
$$

The [parallel-level theorem](parallel-levels.md) excludes proportional linear forms, even if both displayed fourth moments vanish. The [multiplicity](endpoint-multiplicities.md) and [support](endpoint-count.md) arguments use the nonzero-moment condition. The [incidence lemmas](incidence.md) need only the array hypotheses.

## Frame identities

Write $P_i=s_i r_i$. The trace Gram of the sixteen $P_i$ is $-I-J$ with $J$ all ones. It is invertible. Testing on this basis gives

$$
\sum_i P_i=I,\qquad \sum_i \operatorname{tr}(ZP_i)P_i=-Z-\operatorname{tr}(Z)I.
$$

In coordinates the second equation reads

$$
\sum_i s_i^a s_i^b (r_i)_j(r_i)_k
=-\delta^a_j\delta^b_k-\delta^a_k\delta^b_j.
$$

Taking indices equal to zero gives vanishing first moments, pure second moments and mixed third moments, with $m(A_iB_j)=\delta_{ij}$. With all indices positive it gives the mixed fourth moments. In particular every polynomial in $u,v$ through degree three has zero sum. Each of $x,y$ annihilates all quadratics and lower in $u,v$.

## Contractions involving cubes

A superscript $[3]$ means entrywise cubing. Put $M_i=s_i^{[3]}r_i$, $N_i=s_i r_i^{[3]}$, $F_{ij}=G_{ij}^2$. The frame identity gives $F^2=F$ since $-2=1$. The pairing matrix $\operatorname{tr}(N_i M_j)=G_{ij}^3G_{ji}$ is $-I-F$ and squares to $I$. Thus $M_i$ form a basis, and the map $Z\mapsto\sum_i M_i\operatorname{tr}(N_i Z)$ squares to the identity.

Define the symmetric tensors

$$
B^\alpha_{abk}=\sum_i(s_i^\alpha)^3(r_i)_a(r_i)_b(r_i)_k,\quad
C_\beta^{abj}=\sum_i((r_i)_\beta)^3s_i^a s_i^b s_i^j.
$$

Expanding the square of that map and inserting $-I-F$ in its middle pairing gives

$$
\delta^\alpha_\beta\delta^j_k=
-\sum_i (P_i^{[3]})^\alpha_\beta (P_i)^j_k
-\sum_{a,b}B^\alpha_{abk}C_\beta^{abj}.
$$

Consequently the map $\mathcal R$ carrying $P_i^{[3]}$ to $P_i$ has the two expressions

$$
\mathcal R(D)=-\operatorname{tr}(D)I-\sum_i\operatorname{tr}(D P_i^{[3]}) P_i,\qquad
\mathcal R(D)^j_k=\sum_{\alpha,\beta,a,b} B^\alpha_{abk} C_\beta^{abj}D^\beta_\alpha.
$$

Take $D=p e_0^t-e_0 q^t$ with $p,q$ supported on slots 1 through 3 and write $z=\sum p_i A_i^3+\sum q_i B_i^3$. Its lower block is

$$
L_{jk}=-m(z B_j A_k)
=\sum_{a,b=1}^3\left(T_{abk}\,m\!\left((p\cdot A^{[3]})B_a B_b B_j\right)
+U^{abj}\,m\!\left((q\cdot B^{[3]}) A_a A_b A_k\right)\right).
$$

In fact $B^0$ is $e_0^{\otimes3}+T$, and $C_0$ is $e_0^{\otimes3}-U$. Comparing entries $(0,1)$ for $q=0$ and $(3,0)$ for $p=0$, then using entry $(3,1)$ of the lower block, gives

$$
m(A_i^3(u-v^2))=m(B_i^3(v+u^2))=0,\qquad
m(zuv)=p_3-q_1.
$$

For the last equality use $m(A_i^3 v^3)=\delta_{i3}$ and $m(B_i^3 u^3)=\delta_{i1}$. Entries $(3,2)$ for $z=v^3$ and $(2,1)$ for $z=u^3$ give

$$
m(xv^3(v+u^2))=0,\qquad m(yu^3(u-v^2))=0.
$$

## The additive relation

Put $A_4=m(u^4), B_4=m(u^3v), C_4=m(uv^3), D_4=m(v^4)$. Pairing the relation with $u,v,u^3,v^3$ gives

$$
A_4=-\lambda C_4,\quad B_4=-\lambda D_4,\quad
\beta A_4+\gamma B_4=\beta C_4+\gamma D_4=0.
$$

The preceding contractions give $m(u^3v^2)=A_4$, $m(v^3u^2)=-D_4$, $m(u^4v)=m(uv^4)=0$. Pairing with $u^2,v^2$ yields $m(u^5)=\lambda D_4$ and $m(v^5)=-A_4/\lambda$.

Choose $\rho^3=\lambda$. The function $s=u+\rho v$ has vanishing moments through degree five by expansion. The linear part $g=\beta u+\gamma v$ cannot be constant since $1,u,v$ are independent by pairing with $h,c$. We will need $\beta^3\lambda\ne\gamma^3$.

We first reduce the proportional case under the nonzero fourth-moment condition. In the proportional case $s$ takes at most three values. Each fiber indicator is a quadratic in $s$, so $u$ has zero sum on each fiber. By cubing on each fiber, $m(u^3s^2)=0$. But expansion gives $\lambda D_4+\rho^2 A_4=0$, and proportionality gives $A_4=-\rho B_4=\rho\lambda D_4$. By the fourth-moment hypothesis this forces $\lambda=\rho=-1$. Thus only a relation $(u-v)^3=\alpha+\beta(u-v)$ can survive this exception.

## The proportional exception

Here $s=u-v$ satisfies $s^3=\alpha+\beta s$. We show that its levels have sizes $3,6,6$. This counts values of the difference, not pairs $(u,v)$.

Since $m(hs)=1$, the function $s$ is nonconstant and $\beta\ne0$. At each of the three roots $r$ the level indicator is $\chi_r=1-(s-r)^2/\beta$. Write $m_r(z)=m(z\chi_r)$. The low moments give

$$
m_r(1)=m_r(u)=m_r(v)=m_r(x)=m_r(y)=0,\qquad
m_r(c)=r/\beta,\quad m_r(h)=-r/\beta .
$$

In particular the sum of the rows on a level need not vanish. We have $A_4=B_4=C_4=D_4=:R\ne0$. Thus $m(u^2s^2)=-R$ and $m_r(u^2)=R/\beta=:K\ne0$. All three levels occur, each with size divisible by three. At least one has size three.

On a triple, the zero sums imply that $u,x,y$ are affine in an index $i\in\mathbb F_3$. The slope $d$ of $u$ satisfies $-d^2=K$. Consequently

$$
m_r(xy)=m_r(ux)m_r(uy)/K,\qquad m_r(u^4)=-K^2 .
$$

The sums $m_r(ux),m_r(uy)$ are independent of $r$ by the low moments. As $m(xy)=1$ and $m(xys)=0$, we have $m_r(xy)=C-r^2/\beta$ for a constant $C$. Two triple levels must therefore have the same square. But $m(u^4s)=-R$ gives $m_r(u^4)=C'+(r-r^2)R/\beta$ for another constant $C'$. Thus they must coincide. This proves the size assertion. The triple level has $r\ne0$, since otherwise its rows would sum to zero, contradicting [triple independence](incidence.md). The [parallel-level proof](parallel-levels.md#normalization-of-the-triple) uses these restrictions to exclude this distribution.

## The nonproportional case

Expanding $g=s^3-\alpha$ and also its linear expression gives

$$
0=m(g^5)=(\beta^3\lambda-\gamma^3)(\beta^2D_4+\gamma^2 A_4/\lambda).
$$

The [parallel-level theorem](parallel-levels.md) ensures that the first factor is nonzero. The second, together with $\beta A_4=\gamma\lambda D_4$, forces both coefficients and both diagonal moments to be nonzero, and $\gamma=-\beta$. In particular $\rho\ne-1$.

Set $e=-\rho/(1+\rho)$, $b=e+1$, choose $k^2=-\beta/e^3$, and set $a=\alpha/(ke)^3$, $t=s/(ke)$. Then

$$
U=t^3+b t-a,\quad V=t^3+e t-a,\quad u=keU,\quad v=kbV,\quad S=keb\ne0 .
$$

Indeed $U-V=t$ and $v-u=k(t^3-a)$. In the rest of the endpoint arguments $U,V$ denote these polynomials. Write $n_j=m(t^j)$ and $n=n_{10}$. By the moments through degree three in $U,V$ and by cubing,

$$
n_0=\cdots=n_7=n_9=n_{12}=n_{15}=0.
$$

Direct expansion gives $m(U^4)=m(UV^3)=bn$, $m(V^4)=m(U^3V)=en$ and $0=m(U^2V^2)=n_8+(e-1)n$. In particular $n\ne0$. Expanding $m(U^3V^2)$ and $m(V^3U^2)$ with the contractions above gives

$$
e(a n+e n_{11}-n_{13})=\frac{ke\, b n}{(kb)^2},\qquad
b(a n+b n_{11}-n_{13})=-\frac{kb\, e n}{(ke)^2}.
$$

Hence $n_{11}=(e-1)n/S$ and $n_{13}=(a+1/k)n$. For $P(T)=\prod_i(T-t_i)$ on the fifteen exterior labels, expand $P'/P$ at infinity. The first seven offsets in $P$ can occur only at multiples of three by Newton's identities. With $p$ its coefficient of degree twelve,

$$
P'=n_8 T^6+nT^4+(n_{11}+p n_8)T^3+(n_{13}+pn)T+\text{constant}.
$$

## Changes of the middle coordinates

For $X,Y$ obtained by subtracting arbitrary affine functions of $U,V$ from $x,y$ and rescaling separately by nonzero scalars, the low moments give $W=m(XY)\ne0$ and

$$
m(X^2 L)=m(Y^2 L)=0,\qquad m(XY L)=W L(0,0)
$$

for every affine $L$ in $U,V$. Each of $X^3,Y^3$ annihilates $uv$, $f=u-v^2$ and $g=v+u^2$. Indeed $f-g-uv=(u-v)-(u-v)^2$ is the cube of a polynomial of degree at most two in $t$, and $m(X t^j)=m(Y t^j)=0$ for $0\le j\le2$. The initial tests against $f,g,uv$ persist under affine shifts by the endpoint moments above.

When the subtractions use only $1,U$ for $x$ and $1,V$ for $y$, the frame identities and contractions also give

$$
m(XUV^2)=m(YU^2 V)=m(X^2 V^2)=m(Y^2 U^2)=m(XYUV)=0,
$$

$$
m(Xv^3 g)=m(Yu^3 f)=0.
$$

For the last two shifts use $m(u^3v^3)=0$, the vanishing mixed fifth moments and $m(u^4)=m(u^3v)$, $m(v^4)=m(uv^3)$.
