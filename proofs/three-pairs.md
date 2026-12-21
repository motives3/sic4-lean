# A quartet forced by three doubled levels

Let $G$ have rank four and sixteen labels over $\overline{\mathbb F}_3$, with diagonal one and off-diagonal opposite products $-1$. Use [two-anchor coordinates](two-anchor-recovery.md) at $h,k$. Dephase at $h$ so the levels of the other fourteen labels are $\lambda_j=G_{jk}$. Call elements of $\mathbb F_9$ rational. Fix $i^2=-1$ and put
$$
 a=i,\qquad b=-i,\qquad c=-1+i,\qquad d=-1-i .
$$

**Proposition.** Suppose each of $a,b,c$ occurs at least twice. Choose two labels at each of these levels. Then some principal quartet consisting of $h,k$ and two of the six selected labels is rational. No hypothesis is made on the other eight exterior labels. The sign of $i$ is arbitrary, so $d$ can replace $c$.

**Consequence.** In the [remaining six-level profile](five-doubles.md) with two triples and four doubles, the product $m$ of the four doubled levels cannot be $-1$. Indeed the [scalar moments](edge-levels.md) give the polynomial $Z^4-Z^3+mZ+m$ for those four levels, since the elementary sums of degrees one, two and three are $1,0,-m$. At $m=-1$ the polynomial is $(Z^2+1)(Z^2-Z-1)$. The proposition gives a [rational quartet](rational-quartet.md), forcing a reference array, whose [edge profiles](../checks/two_anchor.py) have nine or eleven levels. The same exclusion applies if all four doubled levels are rational, since reduction of $Z^8-1$ modulo their monic quartic has cubic coefficient $1+m$. Neither argument requires rationality of the two tripled levels.

## 1. Four labels in a grid

Assume no such quartet is rational. Then for any distinct selected labels $j,k'$ on levels $l,n$ the pairing
$$
 L_{jk'}=u_j w_{k'}^{\mathsf T}=nG_{jk'}-A(l,n),\qquad A(l,n)=1+l+n-ln
$$
is nonrational. Recall $L_{jj}=q_l=l^2-l-1$ and
$$
 (A(l,n)+L_{jk'})(A(l,n)+L_{k'j})=-ln .                 \tag{1}
$$
In this section all sums refer to the selected pair at the indicated level.

Write $p=d$, $p'=c$, $q_a=ap$, $q_b=bp'$. We have $p+p'=1$, $p^2=p+1$, $(p')^2=p'+1$, $q_a q_b=-1$. Write the two cross pairings within level $a$ as $q_a\alpha,q_a\beta$. Putting $z=\alpha\beta$, (1) gives
$$
 \alpha+\beta=(p+1)z-p .
$$
We have $z\ne1$, since otherwise $\alpha=\beta=-1$. Thus the two $u$ rows are independent, as are both $w$ rows, by the nonzero principal determinant. This argument also applies at $b$ with $p'$.

For opposite levels $a,b$ the principal two-by-two determinant in $L$ is zero by $A(a,b)=0$ and $q_a q_b=-ab$. Each label on one level shares a $u$ direction or a $w$ direction with each label on the other. Since neither direction repeats within a level, these four matches form a grid. In suitable paired bases, with nonzero $r,s$,
$$
\begin{array}{c|c|c}
 &u&w\\ \hline
 a&(1,0)&q_a(1,\beta)\\
 a&(0,1)&q_a(\alpha,1)\\
 b&(r,0)&q_b(1,1/\alpha)/r\\
 b&(0,s)&q_b(1/\beta,1)/s
\end{array}
$$
The normalized cross pairings at $b$ are $r/(s\beta),s/(r\alpha)$. Their sum is $v=(p'+1)/z-p'$ by (1). If $U_l,W_l$ are the respective row sums on each pair, the table gives, with $u=\alpha+\beta$,
$$
 \frac{(U_aW_b^{\mathsf T})(U_bW_a^{\mathsf T})}{q_a q_b}
 =1+u(1+1/z)+(1+u+z)v=0 .
$$
The last equality follows by substituting the two sums. Exchanging the two lists everywhere preserves (1), the diagonal and nonrationality, so we may take $U_b W_a^{\mathsf T}=0$, reordering the grid as needed. This says
$$
 r(1+\alpha)+s(1+\beta)=0 .
$$
The sum identity gives $\beta=-(\alpha+d)/(i\alpha+1)$, with denominator nonzero since $\alpha$ is nonrational. Hence $1+\beta=c(1+\alpha)/(i\alpha+1)$. Setting
$$
 R=r+cs,\qquad S=s+cr
$$
we obtain
$$
 r/s=(1-i)/(i\alpha+1),\qquad \alpha=iR/r,\qquad \beta=iS/s .   \tag{2}
$$
The last identity follows also by symmetry. Thus $r/s$ is nonrational, and all four parameters $r,s,R,S$ are nonzero.

## 2. Two common roots at the null level

Fix $l=c$, so $q_l=0$. For a label on that level write its rows as $u,w$ and the two labels at $a$ as $1,2$. Set
$$
 (X,Y)^{\mathsf T}=w^{\mathsf T},\qquad
 (x,y)=(u w_1^{\mathsf T},u w_2^{\mathsf T}).
$$
Put
$$
 A=A(a,l),\quad B=A(b,l),\quad P=-al-A^2,\quad Q=-bl-B^2,\qquad
 f(z)=\frac{P-Az}{A+z},\quad g(z)=\frac{Q-Bz}{B+z}.
$$
Both fractional linear maps are involutions since their representing matrices square to $-al I$ and $-bl I$. The two labels at $b$ use rows $w_2/R,w_1/S$ by (2) and $q_b/q_a=i$. Thus the four equations (1) are
$$
 x=f(X),\quad y=f(Y),\quad y=R g(rX),\quad x=S g(sY).
$$
All needed denominators are nonzero by (1) and the involution identities. In particular $X$ determines $Y$, then $x,y$ and hence $u,w$. The two selected labels at $l$ have **distinct** $X$ values, since identical residual rows at the same level would give opposite entries of $G$ equal to one.

Use the homogeneous map
$$
 \Phi_{t,T}(u,v)=(P h-A k, A h+k),
 \qquad h=Bv+tu,\quad k=T(Qv-Btu).
$$
Write $(N,D)=\Phi_{r,R}(X,1)$ and $(N',D')=\Phi_{s,S}(N,D)$. The two fractional relations give $Y=N/D$ and $X=N'/D'$. In particular both selected values annihilate the polynomial of degree at most two
$$
 F=N'-XD'.
$$
The null condition $uw^{\mathsf T}=0$ gives
$$
 x(X-\alpha Y)+y(Y-\beta X)=0
$$
by inversion of the matrix with columns $w_1^{\mathsf T},w_2^{\mathsf T}$. Substituting $Y=N/D$ and using (2) shows that the same two values annihilate
$$
 Z=s(P-AX)(rXD-iRN)(AD+N)
   +r(PD-AN)(sN-iSXD)(A+X).
$$
This has degree at most four in $X$. The five-by-four coefficient matrix of $F,XF,X^2F,Z$ in $1,X,\ldots,X^4$ has rank at most three: its columns lie in the kernels of two independent evaluations. This holds even when $F$ vanishes identically.

## 3. The internal relation at $l$

Let the two values be $X_1,X_2$ with $Y_j=N(X_j)/D(X_j)$. Use $F=f_2 X^2+f_1 X+f_0$, $N=n_1 X+n_0$, $D=d_1 X+d_0$. Write $\Delta=X_1Y_2-X_2Y_1$. Since the rows at $l$ satisfy the null condition, the corresponding $u$ rows are $\kappa_j(-Y_j,X_j)$. The relation $x=f(X)$ on each label gives
$$
 \kappa_j=H(X_j)/K(X_j),\qquad
 H=s(P-AX)D,\qquad K=q_a(A+X)(iSX D-s N).
$$
Indeed $x=q_a\kappa_j(\beta X_j-Y_j)$ is nonzero by nonrationality, so this division is valid. The residual cross entries are $\kappa_1\Delta,-\kappa_2\Delta$. Since $A(l,l)=l$ in the notation of (1), their equation reads
$$
 l^2-l(\kappa_1-\kappa_2)\Delta+\kappa_1\kappa_2\Delta^2=0 .
 \tag{3}
$$

For a polynomial $J=\sum_{v=0}^3 z_v X^v$ write
$$
 \mathcal R(J)=(f_2^2 z_1-f_1 f_2 z_2+(f_1^2-f_2 f_0)z_3,\quad
                 f_2^2 z_0-f_0 f_2 z_2+f_1 f_0 z_3).
$$
The pair records the linear and constant coefficients of $f_2^2 J$ modulo $F$. Put
$$
 (h,t)=\mathcal R(H),\quad (k,u)=\mathcal R(K),\quad
 \mathcal N(x,y)=x^2f_0-xy f_1+y^2f_2,\quad
 L=\mathcal N(d_1,d_0),\quad
 W=n_1d_1 f_0-n_0d_1f_1+n_0d_0f_2,\quad
 \delta=f_1^2-f_0 f_2 .
$$
If $F$ is not identically zero at the parameters then $f_2\ne0$, since it has two distinct roots. Here $\mathcal N(x,y)=f_2(xX_1+y)(xX_2+y)$. Consequently
$$
\begin{gathered}
 \Delta=(X_1-X_2)W/L,\qquad (X_1-X_2)^2=\delta/f_2^2,\\
 \kappa_1\kappa_2=\mathcal N(h,t)/\mathcal N(k,u),\qquad
 \kappa_1-\kappa_2=f_2(hu-kt)(X_1-X_2)/\mathcal N(k,u).
\end{gathered}
$$
The denominators are nonzero since $D$ and $K$ do not vanish at the roots. Thus clearing denominators in (3) gives
$$
 l^2 f_2^2 L^2\mathcal N(k,u)-
 l(hu-kt) f_2 \delta W L+
 \mathcal N(h,t)\delta W^2=0 .                              \tag{4}
$$
If $F$ vanishes identically all three terms are zero, so (4) remains necessary.

## 4. Exact elimination

Use the five maximal minors of the coefficient matrix from Section 2, omitting rows in increasing degree. Their total degrees in $r,s$ are $17,16,15,14,13$. Equation (4) contributes a sixth polynomial of total degree 42. Every nonzero linear form in $r,s$ over $\mathbb F_9$ is nonvanishing at the parameters by (2). Therefore whenever one of these polynomials, or a further consequence, is divisible by $s$ or by $r-\gamma s$ for $\gamma\in\mathbb F_9$, divide out the factor. The [exact checker](../checks/three_pairs.py) verifies each such division by multiplication. In particular (4) reduces to degree 30.

Starting with these six polynomials, the checker performs row elimination in descending order of total degree and then of the exponent of $r$. Each new pivot row of degree less than 30 can be multiplied by $r$ or $s$ and reduced against the earlier pivots. A further exact division can also produce a new row. The checker stores 495 pivot rows and obtains the constant one. Every stored row would have to vanish at the parameters, giving a contradiction. This uses the finite field only for coefficients and for the nonvanishing factors, with no bound on the degrees of the unknowns.

From the repository root run `python -B checks/three_pairs.py` with Python 3.9 or later.
