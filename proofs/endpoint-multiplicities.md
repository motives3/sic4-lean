# Endpoint multiplicities in characteristic three

**Theorem.** Under the [additive and fourth-moment hypotheses](marked-identities.md), each endpoint pair occurs at most twice.

The proof uses the fifteen labels outside one mark. A triple and a fourfold value leave the same derivative after deleting a factor of degree three. The two cases differ in what happens at the deleted value. For a triple we need to recover a missing sum. For a fourfold value we need to account for the difference between the mean of a product and the product of the means.

## 1. Hypotheses and notation

Work over an algebraically closed field of characteristic three. Use the [marked identities](marked-identities.md) and [incidence bounds](incidence.md). The exterior rows and columns are $(-1,u,x,c)$ and $(1,h,y,v)^{\mathsf T}$. Any three rows are independent, and any seven rows span dimension four. The same holds for columns. No five labels have both row span and column span of dimension at most three.

Write $m$ for summation over the fifteen labels. In the additive parametrization let

$$
\begin{aligned}
 b&=e+1,\qquad S=keb\ne0,\\
 U&=T^3+bT-a,\qquad V=T^3+eT-a,\\
 u&=keU,\qquad v=kbV .
\end{aligned}
$$

The parameter $T$ takes the value $t$ at a label. Since $T=U-V$, equal values of $t$ are exactly equal pairs $(u,v)$. Call a polynomial *affine* if it belongs to $\langle 1,U,V\rangle=\langle 1,T,T^3\rangle$. Write $L_0$ for the constant coefficient of such a polynomial in $U,V$. For example, $(T^3)_0=a$ since $T^3-a=-eU+bV$.

Here are the moment assumptions used below.

- Put $n_i=m(t^i)$ and $n=n_{10}\ne0$. Then

$$
 n_0=\cdots=n_7=n_9=n_{12}=n_{15}=0,\qquad
 N:=n_8=(1-e)n,\qquad n_{11}=(e-1)n/S,\qquad
 n_{13}=(a+1/k)n .
$$

- Every polynomial of degree at most three in $U,V$ sums to zero. Both $x,y$ pair to zero with every polynomial of degree at most two in $U,V$. For every affine $L$,

$$
 m(x^2 L)=m(y^2 L)=0,\qquad m(xy L)=L_0 .
$$

- The higher endpoint moments are

$$
\begin{aligned}
 m(U^4)&=m(UV^3)=bn,\qquad m(V^4)=m(U^3 V)=en,\\
 m(U^2V^2)&=m(u^4v)=m(uv^4)=0,\\
 m(u^3v^2)&=-m(u^5)=m(u^4),\qquad
 m(u^2v^3)=-m(v^5)=-m(v^4).
\end{aligned}
$$

- Put $f=u-v^2$ and $g=v+u^2$. The remaining tests are

$$
\begin{aligned}
 m(xUV^2)&=m(yU^2V)=m(x^2V^2)=m(y^2U^2)=m(xyUV)=0,\\
 m(x^3uv)&=m(y^3uv)=m(x^3f)=m(y^3g)=0,\\
 m(xv^3g)&=m(yu^3f)=0 .
\end{aligned}
$$

It helps to distinguish two kinds of coordinate changes. For $X,Y$ obtained by subtracting arbitrary affine functions from $x,y$ and rescaling independently by nonzero scalars, put $W=m(XY)\ne0$. Expansion gives

$$
 m(X^2 L)=m(Y^2 L)=0,\qquad m(XY L)=W L_0. \tag{1}
$$

Each of $X^3,Y^3$ pairs to zero with all three of $uv,f,g$. Indeed, $f-g-uv=(u-v)-(u-v)^2$ is the cube of a polynomial of degree at most two in $T$, and $x,y$ annihilate that polynomial. The affine shifts preserve all three tests since $1,u^3,v^3$ annihilate $uv,f,g$ by the endpoint moments.

If we subtract only combinations of $1,U$ from $x$ and $1,V$ from $y$, we retain in addition

$$
 m(XUV^2)=m(YU^2V)=m(X^2 V^2)=m(Y^2 U^2)=m(XY UV)=0, \tag{2}
$$

$$
 m(Xv^3g)=m(Yu^3f)=0. \tag{3}
$$

For (3) use also $m(u^3v^3)=m(uv)^3=0$.

## 2. Deleting three labels

Five labels with a common $t$ would span at most three dimensions on each side. Suppose a value $r$ occurs three or four times. Put

$$
 P(T)=\prod_i (T-t_i)=(T-r)^3 P_0(T).
$$

Call the twelve remaining labels active and denote their sum by $M$. The moments of functions of $t$ are unchanged. Let $p$ be the coefficient of $T^{12}$ in $P$. The expansion $P'/P=\sum_{i\ge0}n_i T^{-i-1}$ gives

$$
 P'=N T^6+n T^4+(n_{11}+pN)T^3+(n_{13}+pn)T+\text{constant}.
$$

In fact $P'$ has degree at most six, so among the first seven coefficients below the leading term of $P$ only the offsets three and six can occur. Use also $n_9=n_{12}=0$. Comparing coefficients with $P'=(T-r)^3 P_0'$ gives

$$
\begin{array}{ll}
 e\ne1: & P_0'=N J,\quad
 J=T^3+qT-a-1/k-1/S,\quad q=1/(1-e),\\
 e=1: & P_0'=nT .
\end{array} \tag{4}
$$

In the first case the linear coefficient of $P'$ gives $p+r^3=-a-1/k$, so the $T^9$ coefficient of $P_0$ is $-a-1/k$. The cubic coefficient of $P'$ then fixes the constant in $J$. In either case $P_0'$ has only simple roots. Thus every active value has multiplicity one or two, and each double value is a root of $P_0'$.

Write $d$ for the number of double values. At each active value take the mean of the corresponding coordinate over the original fiber. The weights on singletons and doubles are one and two. For a fourfold value the weight is one because $4=1$ in the field, so the mean at $r$ equals the original sum. In the triple case $r$ is absent from the active set. Record its sum in one extra coordinate. These data compute both linear and cubed sums against functions of $t$, since weights belong to the prime field. For squares and products we will account for all within-fiber differences explicitly.

The data for $x,y$ satisfy six independent linear equations from the quadratic tests. The test polynomials span

$$
 1,T,T^2,T^3,T^4,T^6 .
$$

Indeed $T$ and $T^3$ are affine, and the active set has $12-d\ge9$ distinct values. The equations therefore leave dimension $6-d$ for a fourfold value and $7-d$ for a triple.

Define

$$
 \Lambda(T)=M\left(\frac1{T-t}\right)=\frac{P_0'}{P_0},\quad
 L_w=\Lambda(w),\qquad H_w=-\Lambda'(w)=M\left(\frac1{(t-w)^2}\right)
$$

at points $w$ off the active support. Let $\mathcal P$ be the roots of $P_0'$ off that support. Each $w\in\mathcal P$ has $L_w=0$ and $H_w\ne0$.

The following functions and, where needed, the extra coordinate form a basis for the data satisfying the six equations.

- Always include the affine functions and $1/(t-w)$ for $w\in\mathcal P$. If $e=1$, also include $t^2,t^5$. These columns have extra coordinate zero.
- For a triple include one more column. If $r\notin\mathcal P$, take $1/(t-r)$ with extra coordinate $L_r$. If $r\in\mathcal P$, take $1/(t-r)^2$ with extra coordinate $-H_r$.

Polynomial division verifies the tests. For a simple pole, the constant numerator at the pole contributes the negative of its extra coordinate times the test value there. For the double pole, the linear numerator term also vanishes since $L_r=0$. The polynomial columns for $e=1$ use $n_8=n_{11}=0$. The listed dimensions follow from (4). Clearing denominators leaves a polynomial of degree at most seven on at least nine distinct values, so the columns are independent by partial fractions.

## 3. Triples when $e\ne1$

Here $J_0=-1/k-1/S\ne0$ because $eb+1=(1-e)^2$. We first show that the extra column in Section 2 cannot occur in either middle coordinate.

Pair the cube of a simple pole column at $w$ with $f,g$ and divide by $S$. The two results are

$$
 H_w(1+v(w))+S L_w,\qquad H_w(1-u(w))-S L_w. \tag{5}
$$

In a polynomial test the constant term at $w$ cancels against the cubed extra coordinate since $M((t-w)^{-3})=-L_w^3$. The linear and quadratic terms give the respective factors $H_w,-L_w$. Higher terms sum to zero. Now use $u'=v'=S$. The linear combination of (5) with coefficients $e^3,b^3$ equals

$$
 -S\bigl(H_w J(w)/q+L_w\bigr),
$$

since $e^3(1+v)+b^3(1-u)=-S J/q$. It vanishes at every $w\in\mathcal P$.

If $J(r)\ne0$, the extra column fails this test. Logarithmic differentiation of $\Lambda=NJ/P_0$ gives

$$
 H_r/L_r+q/J(r)=L_r\ne0 .
$$

If $J(r)=0$, put $z=T-r$, $H=H_r$, $H_4=M((t-r)^{-4})$. In $e^3 f+b^3 g$ the linear coefficient at $r$ vanishes. The quadratic and fourth-degree coefficients are $S^2,-S^2/q$, and there is no fifth-degree term. For the cube of the extra column $1/z^2$, the constant cancels against the cubed extra coordinate. The cubic term contributes zero since $M((t-r)^{-3})=0$, and the sixth term contributes zero since $M(1)=0$. Thus the test would require $H_4=H/q$. But $J=z^3+qz$ gives

$$
\begin{aligned}
 P_0(r+z)&=P_0(r)-Nq z^2+O(z^3),\\
 \Lambda(r+z)&=-H z+(N/P_0(r)+H^2)z^3+O(z^4).
\end{aligned}
$$

The cubic coefficient is $-H_4$, giving $H_4=H/q-H^2$, a contradiction.

By additivity of cubing, the extra coefficient vanishes in both coordinates. Their triple sums are therefore zero. Subtract their affine parts and call the results $X,Y$. For each of $X^2,XY$ the active sum against $J$ is zero. Indeed $J$ kills every double, so we may use the means. After division by the two pole factors only a polynomial of degree at most one and possibly a simple pole in $\mathcal P$ remain. All have zero sum.

If $J(r)=0$, this gives $m(XYJ)=0$, contradicting (1). Otherwise $m(X^2J)=0$ forces the sum of the three squares at $r$ to vanish. Three values in characteristic three with zero sum and sum of squares are equal, since their first two elementary symmetric functions vanish. The three rows would then have common $u,x$ and span at most two dimensions. This contradicts triple independence.

## 4. Fourfold values when $e\ne1$

The value $r$ now occurs once in $P_0$, so $J(r)\ne0$. Let $\mathcal D$ be the set of doubles. Together $\mathcal P$ and $\mathcal D$ partition the three roots of $J$. After unrestricted affine subtractions, the two means are

$$
 \bar X=\sum_{p\in\mathcal P}\frac{c_p}{t-p},\qquad
 \bar Y=\sum_{p\in\mathcal P}\frac{d_p}{t-p}.
$$

### A weight at each root

For a polynomial $F$ of degree at most six, partial fractions give

$$
 M(\bar X\bar Y F)=\sum_{p\in\mathcal P}H_p c_p d_p F(p).
$$

The polynomial part has degree at most four, and each simple pole sums to zero. At an occupied value $v_0$ define the correction

$$
 E_{XY}(v_0)=\sum_{t_i=v_0}(X_i-\bar X(v_0))(Y_i-\bar Y(v_0)).
$$

It is unchanged by any further affine subtraction. Set $B_{XY}(p)=H_p c_p d_p$ at a pole and $B_{XY}(p)=E_{XY}(p)$ at a double. Then

$$
 m(XYF)=\sum_{J(p)=0}B_{XY}(p)F(p)+E_{XY}(r)F(r). \tag{6}
$$

The two square versions follow by repeating a coordinate. With $F=J$, equation (1) gives

$$
 E_{XX}(r)=E_{YY}(r)=0,\qquad E:=E_{XY}(r)\ne0 .
$$

Taking $F=1,T$ for the squares shows that $B_{XX}(p)=C$ and $B_{YY}(p)=C'$ are independent of $p$. Indeed the roots are a translate of $0,\alpha,-\alpha$ with $\alpha^2=-q$. The kernel of these two evaluations on three weights is generated by the all-ones vector.

Both constants are nonzero. If $C=0$, all $c_p$ vanish and every double has zero square correction. On a double the correction is half the square of the difference, so the two entries coincide. Thus the original $x$ agrees with one affine function at all eleven labels away from $r$, and its mean has this same formula at $r$. The $V$ coefficient is zero by $m(xUV^2)=0$, since $m(UV^3)=bn\ne0$ and $m(U^2V^2)=0$. This puts eleven rows in a three-space. The column argument uses $m(yU^2V)=0$ and $m(U^3V)=en\ne0$. We may rescale $Y$ so $C'=C$, giving $d_p=\pm c_p$ at every pole.

### Why there must be three poles

Write $R=\sum c_p$ and $L=\sum d_p$. To use (2), put

$$
 X_1=X-\frac{R}{qb}V,\qquad Y_1=Y-\frac{L}{qe}U .
$$

These expressions differ from the rescaled original coordinates only by permitted subtractions. Indeed each pole paired with $UV^2$ or $U^2V$ gives $N$ by division. The two nonzero fourth moments just used therefore fix the coefficients of $V$ in the first mean and $U$ in the second.

The three values of $V$ on the roots of $J$ have the form $V_0,V_0\pm\alpha(e-q)$. Their squares sum to $q^3 b^4$ since $e-q=-q b^2$. Likewise $b-q=-q e^2$. By (6), $m(X^2 V^2)=Cq^3 b^4$. Also $m(XV^3)=RN$ by division. Using $m(V^4)=en$ and expanding $m(X_1^2 V^2)=0$, then treating $Y_1$ in the same way, yields

$$
 0=Cq^3 b^4+\frac{R^2 N}{q^2 b^2},\qquad
 0=Cq^3 e^4+\frac{L^2 N}{q^2 e^2}. \tag{7}
$$

Thus $R^2/b^6=L^2/e^6\ne0$. Since $b^6=e^6$ would imply $b^2=e^2$ and hence $e=1$, the signs $d_p/c_p$ cannot all agree. In particular at least two poles occur.

By (5) the two cubic tests for $\bar X$ are

$$
 \sum_{p\in\mathcal P} c_p^3 H_p (1+v(p))=
 \sum_{p\in\mathcal P} c_p^3 H_p (1-u(p))=0,
$$

and similarly for $\bar Y$. If there were two poles with differing signs, adding and subtracting would give $(u(p),v(p))=(1,-1)$ at both. This is impossible since $T=U-V$. We are left with three poles and no doubles.

## 5. The three-pole contradiction

### Centering at the exceptional sign

Change the overall sign of $Y$ if needed so that $d_p=-c_p$ at just one pole $p_*$ and $d_p=c_p$ at the other two. Subtracting the cubic tests gives $u(p_*)=1$, $v(p_*)=-1$. Put

$$
 z=T-p_*,\qquad A=z^3+bz,\qquad B=z^3+ez,\qquad
 U=U_*+A,\quad V=V_*+B,
$$

where $U_*=1/(ke)$ and $V_*=-1/(kb)$. The other poles are $z=\pm\alpha$. The values of $1+v$ there are opposite and nonzero. Hence $c_+^3H_+=c_-^3H_-$. As $H_p c_p^2=C$ this gives $c_+=c_-$ and $H_+=H_-$. Rescale both coordinates by the same factor to arrange

$$
 (c_*,c_+,c_-)=(\tau,1,1),\qquad
 (d_*,d_+,d_-)=(-\tau,1,1).
$$

Continue using $C,E,W,R,L$ for the rescaled quantities. Thus $R=\tau-1$ and $L=-\tau-1$.

The shifted polynomial $P_0$ is even. Indeed $p_*^3=a+1/k$ by $v-u=k(T^3-a)$, so the coefficient of $z^9$ cancels by Section 2. Its derivative is $N(z^3+qz)$. The only remaining possible odd term has degree three, and $H_+=H_-$ gives $P_0(p_*+\alpha)=P_0(p_*-\alpha)$ since $H_p=-Nq/P_0(p)$. Consequently

$$
 P_0=z^{12}+D z^6+N z^4-qN z^2+D_0 .
$$

The sum $M$ annihilates odd functions of $z$ defined on the support. Expansion of $P_0'/P_0$ leaves only the following possibly nonzero moments through degree eighteen:

$$
 M(z^8)=N,\quad M(z^{10})=qN,\quad M(z^{14})=-DN,\quad
 M(z^{16})=-qDN-N^2 .
$$

### Determining $\tau$

By adjusting the constants in $X_1,Y_1$ we may use the odd means

$$
 \bar X_1=\frac{\tau}{z}-\frac{z}{z^2+q}-\frac{R B}{qb},\qquad
 \bar Y_1=-\frac{\tau}{z}-\frac{z}{z^2+q}-\frac{L A}{qe}.
$$

In (3), write $u=1+keA$ and $v=-1+kbB$. In the first test $v+u^2=kbB-keA+(keA)^2$. By parity and the orthogonality of $\bar X_1$ to affine functions, the sole surviving term up to a nonzero factor is $\bar X_1 B^3 A^2$. Applying the other test in the same way gives

$$
 I=M(\bar X_1 B^3 A^2)=0,\qquad K=M(\bar Y_1 A^3 B^2)=0 .
$$

The following combination eliminates $D$ and $N^2$:

$$
 (e^2-1)(\tau+1)I-(e^2-e)(\tau-1)K=N(e^3-1-\tau). \tag{8}
$$

For verification take $(Z,Z')=(B,A)$ or $(A,B)$ and set $P=Z^3(Z')^2$. The three columns below use the displayed moments. In the middle column only the polynomial quotient contributes since the simple poles sum to zero.

| $Z$ | $M(P/z)/N$ | $M(zP/(z^2+q))/N$ | $M(ZP)/N$ |
| --- | --- | --- | --- |
| $B$ | $-D+e^3+qb^2$ | $-D+e^3$ | $D(q-b)+e^4-e^3q+e^3+N$ |
| $A$ | $-D+e^3+1+qe^2$ | $-D+e^3+1$ | $D(e-q)-e^4+e^3q-e-N+q$ |

Substitute the coefficients of the two means and use $q(1-e)=1$ to get (8). It follows from (7),(8) that

$$
 \tau=e^3-1,\qquad R=b^3,\qquad L=-e^3,\qquad C=-N/q^5 .
$$

### The mixed product

Return to $X,Y$ with pure pole means. The three weights $B_{XY}$ are $-C,C,C$. Using (6) at $U,V,UV$ gives

$$
\begin{aligned}
 0&=C U_*+E U(r),\qquad 0=C V_*+E V(r),\\
 m(XY UV)&=Cq^3 e^2 b^2+C U_*V_*+E U(r)V(r).
\end{aligned}
$$

For the second line use $(e-q)(b-q)=q^2 e^2 b^2$. To compute $m(X_1Y_1 UV)$ restore the affine adjustments. By division the two cross terms sum to $-R L N/(q^2 eb)$. The product of adjustments sums to zero since $m(ABUV)=m(U^2V^2)=0$. Therefore (2) gives

$$
 0=Cq^3 e^2 b^2-\frac{R L N}{q^2 eb}+C U_*V_*+E U(r)V(r).
$$

The first two terms cancel. Subtracting the equations for $U,V$ multiplied by $V(r),U(r)$ forces $V(r)=V_*$ and $U(r)=U_*$. Thus $r=p_*$, whereas a pole is off the active support.

## 6. The boundary $e=1$

Here $b=-1$, $U=T^3-T-a$, $V=T^3+T-a$. By (4), $P_0=K_0-nT^2$ with $K_0'=0$. The only possible double is zero. When there is no double, zero is off the active support and

$$
 M(1/t)=0,\qquad H=M(1/t^2)=-n/P_0(0)\ne0.
$$

Also $n_{14}=n_{17}=0$. Indeed in the expansion of $nT/P_0$ the offsets below ten from the leading term are all divisible by three.

### The triple sum and the fourfold correction

For either middle coordinate after affine subtraction the cubic tests imply orthogonality of its cube to $t^2$. This uses $uv=k^2(t^2-(t^3-a)^2)$ and orthogonality to cubes of quadratics in $t$.

Suppose first there is a triple. In this test the polynomial columns $t^2,t^5$ from Section 2 contribute $n_8=n_{17}=0$. The simple pole at zero, when present, contributes $M(1/t)=0$. If $r\ne0$ the extra pole at $r$ contributes

$$
 2rH_r-L_r=-rL_r^2\ne0,
$$

since $H_r/L_r=\Lambda(r)-1/r$ by $\Lambda=nT/P_0$. If $r=0$, the extra double pole contributes $M(1/t^4)=-H^2\ne0$ by expanding $\Lambda$ at zero. Thus both sums on the triple vanish.

For either multiplicity, make the restricted subtractions of (2) without rescaling. The active means now have the form

$$
 \bar X=A(t^5+t)+B t^2+C/t,\qquad
 \bar Y=D(t^5+t)+E t^2+F/t .
$$

Omit the inverse terms when there is a double. To see the coefficient of $t$, each of $t^5+t,t^2,1/t$ pairs to zero with $UV^2,U^2V$ by the low moments. Pairing $t$ with either polynomial gives $n$, so (2) fixes the remaining slope.

In products weighted by $t$, two inverse factors contribute a multiple of $M(1/t)=0$. The other powers in those products have degree at most nine or degree eleven. Thus

$$
 M(\bar X^2 t)=M(\bar X\bar Y t)=M(\bar Y^2 t)=0 .
$$

The full sums also vanish by (1), and any double is killed by $t$. If $r\ne0$ is a triple, the three $X$ values have zero sum and sum of squares. This contradicts triple independence as in Section 3. If $r$ is a fourfold value it occurs simply in $P_0$ and must be nonzero. All three corrections there therefore vanish.

### The last square tests

In the cases left, full products against any polynomial vanishing at zero can be evaluated on the means. Indeed only a double or a triple at zero could require a correction. Write $\ell=a+1/k$, $w=n_{16}/n$. Test the squares against $t^3$ and against $(t^3+t)^2$ for $X$ and $(t^3-t)^2$ for $Y$. By (1),(2), after division by $n$ we obtain

$$
\begin{aligned}
 A(\ell A-B)&=D(\ell D-E)=0,\\
 (w+1)A^2-\ell AB-AC+B^2&=0,\\
 (w-1)D^2-\ell DE-DF+E^2&=0 .
\end{aligned}
$$

Thus $B=\ell A$ and $E=\ell D$, even if $A$ or $D$ vanishes. Since $W=1$, the mixed test gives

$$
 a=m(XY t^3)=n(\ell AD+AE+BD)=0 .
$$

The common cubic test against $f/k^2=U/k-V^2$ now has value $-H/k\ne0$ on the column $1/t$ when present. Hence neither $A$ nor $D$ vanishes. Otherwise the corresponding mean would vanish identically, making at least nine singleton rows or columns planar, contrary to the seven-label hypothesis. If inverse terms are present, divide by $A,D$ respectively and subtract the cubic tests. Injectivity of cubing gives $C/A=F/D$. Without inverse terms both ratios are zero. But the square equations give $C/A=w+1$ and $F/D=w-1$. This contradiction completes the proof.

## Checking the calculations

The [symbolic check](../checks/fourfold.py) verifies coefficient calculations for the pole tests, the identity (8) and the boundary $e=1$ in characteristic three. It requires SymPy. Run from the repository root with assertions enabled.

~~~sh
python -B checks/fourfold.py
~~~
