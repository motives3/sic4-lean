# Four independent half-differences at six levels

We continue the [two-triple reduction](double-reduction.md), using its notation (1)–(4).
In particular $P(X)=X^4-X^3+m X+m$ has four distinct roots $d$,
the two triple levels are $a,b$, and none of these six values is zero.

**Proposition.** Suppose $m\ne-1$, $A=1+a+b-ab\ne0$, and $A(a,d), A(b,d)$ are nonzero for every double $d$. The four half-differences cannot be independent.

## 1. One undetermined scalar

Suppose $D$ is invertible. Write $u=a+b$, $v=ab$,
$L(X)=X^2-uX+v$ and
$$
 M=\begin{pmatrix}v&u\\u&1\end{pmatrix},\qquad
 J=m B=\sum_d w_d n_d n_d^{\mathsf T},\qquad
 w_d=\frac{1-d^2}{d L(d)}.
$$
Here $n_d=(1,d)^{\mathsf T}$ and $\xi_d=(-d,1)^{\mathsf T}$. In characteristic three
$n_d^{\mathsf T}M n_d=L(d)$ and $\det M=-(a-b)^2$. By (4), $S=m A M$.
Since $\operatorname{tr}(JM)=\sum_d(1/d-d)=1$, we have
$$
 C=A(I-JM)=A\operatorname{adj}(JM).
$$
It is invertible: the invertible operator $D\Delta D^{\mathsf T}H$ restricts on the image of $V$ to $C$ in its column basis, by (1). Thus $J$ is invertible. Direct two-by-two multiplication gives
$$
 SC=m A^2\det(M)\operatorname{adj}(J),\qquad
 C^{-1}B=\frac{J-\det(J)\operatorname{adj}(M)}{m A\det(J)\det(M)} .
$$

Write the row at $d$ of $D^{\mathsf T}H V$ as $\eta_d \xi_d^{\mathsf T}$, by orthogonality to the mean. Put
$$
 z_d=\frac{\delta_d\eta_d^2}{m A^2\det M}.
$$
By (1), $V^{\mathsf T}H D\Delta D^{\mathsf T}HV=SC$. Rotating both sides by the coordinate quarter-turn taking $\xi_d$ to $n_d$ gives $\sum z_d n_d n_d^{\mathsf T}=J$. The difference $z_d-w_d$ annihilates powers zero through two on the four distinct roots. By interpolation it has the form $z/P'(d)$ for a single scalar $z$. Consequently
$$
 z_d=\frac{W(d)}{L(d)P'(d)},\qquad
 W(X)=X^2(X-1)+zL(X).
 \tag{5}
$$
Indeed $P'(d)w_d=d^2(d-1)/L(d)$.

Left-multiply (1) by $D^{-1}$ and right-multiply by $D$, and use (2), to obtain
$$
 D^{\mathsf T}H D = A\Delta^{-1} - (D^{\mathsf T}HV)C^{-1}B(V^{\mathsf T}H D).
$$
Its diagonal is $-Q(D_d)=-d^2+d+1+A(d-1/d)/\delta_d$ by (4). Therefore
$$
 A z_d\big(\xi_d^{\mathsf T} J\xi_d-\det(J)L(d)\big)
 =\det(J)\big(A+\delta_d Q(D_d)\big).
 \tag{6}
$$

## 2. Two more equations in the same scalar

The bottom right entry of (3) after multiplication by $C^{\mathsf T}$ and $C$ on the left and right, together with (2), gives
$$
 m c_a \sum_d z_d\frac{d-a}{A(b,d)}
   = f(b)^2,\qquad
 f(b)=\frac{b^2(1-b)}{P(b)},\qquad
 m c_a=\frac{(1-b^2)(m+b^2)}{P(b)}.
 \tag{7}
$$
In detail $\xi_a^{\mathsf T} C e_2/A=(b-a)f(b)$, by substituting $J$ and $\sum_d(1/d-d)=1$. The sum formula for $f(b)=\sum_d(1/d-d)/(d-b)$ follows by the logarithmic derivative of $P$. The coefficient $c_a$ is nonzero by (3), so $b\ne\pm1$.

Set $e=(1+b)/(b-1)$ and $P_e=(b-1)^4 P(e)\ne0$. Using (5) and the simple-pole expansion of $W/P$, the sum in (7) equals
$$
 \frac{W(e)/P(e)-W(b)/P(b)}{A(b,b)} .
$$
This divided difference is interpreted by cancellation if $e=b$. Indeed, before evaluating at $b$, the expression is an identity of rational functions, and the original sum has no pole there. Subtracting $f(b)^2$ from $m c_a$ times the sum gives
$$
 \frac{(b-1)^2}{P(b)P_e}
 \left[A(1-b^2)(m+b^2)z+m(1-b-b^2)^2\right].
$$
Thus the bracket, denoted $Z(b)$, is zero. Interchanging $a,b$ proves $Z(a)=0$.

## 3. Exact elimination

The [checker](../checks/independent_doubles.py) uses polynomial arithmetic over $\mathbb F_3$. The following describes all the equations and exceptional factors. Put $D_0=P(a)P(b)$ and $N=D_0\det J=-m(u^2+uv-u+v)$. To compute $J$ let $j_k=\sum_d w_d d^k$. For $k=0,1,2,3$,
$$
 j_{k+2}-u j_{k+1}+v j_k=(1,0,0,-m)_k.
$$
The right sides follow from the powers of the roots of $P$. The two further equations $j_{k+4}-j_{k+3}+m(j_{k+1}+j_k)=0$ for $k=0,1$ determine $j_0,j_1$ with determinant $D_0$. This gives the three polynomial entries of $D_0 J$ used below.

Let $\xi_X=(-X,1)^{\mathsf T}$,
$$
 K(X)=\xi_X^{\mathsf T}(D_0 J)\xi_X-N L(X),\qquad
 g(X)=A X^3+L(X)(X^3-X^2-X)-A(X^4-X^2).
$$
By (5), (6) and $P'(d)=-d^3/(1+d)$, the four coefficients $E_0,\ldots,E_3$ of the following remainder vanish:
$$
 [A W(X)K(X)(1+X)+N g(X)L(X)]\bmod P(X).
$$

Write $p+qX=Z(X)\bmod L(X)$. Both coefficients vanish since $a\ne b$. All six equations are linear in $z$. For two such expressions put $[r,s]=r_zs-s_zr$, with subscripts denoting differentiation. In particular $[p,q]/(m A)=c_1m+c_0$, where $c_1,c_0$ are polynomials in $u,v$.

* If $c_1=0$ then $c_0=0$. Eliminating in both directions gives $u(u+1)(u^2-u-1)=0$ and $(v+1)(v^2+1)=0$, after ignoring multiplicities.
* Otherwise substitute $m=-c_0/c_1$ into $[p,E_2],[q,E_3],[E_1,E_2],[E_0,E_1]$. In each polynomial clear the denominator by its degree in $m$ and divide by $A(u^2+uv-u+v)c_0$, which cannot vanish. Call the results $R_1,\ldots,R_4$. The gcd of the resultants of $R_1$ against $R_2,R_3$ eliminating $u$ is $v^{10}(v^2+1)^{11}(v+1)^{37}$. Using $R_2,R_4$ instead and eliminating $v$ gives $(u-1)^4(u^2-u-1)^{10}u^{19}(u+1)^{26}$, up to scale.

It follows that $u\in\{0,1,-1,-1+i,-1-i\}$ and $v\in\{-1,i,-i\}$ where $i^2=-1$. We have made no field restriction on $m$. For each pair the checker takes the gcd in $\mathbb F_9[m]$ of all pairwise brackets of the six equations together with $c_1m+c_0$. Every common root is excluded by a zero of
$$
 m(m+1)A(v-u^2)v N D_0(1+u+v)(1-u+v)
    (v^2+(u^2+v)m+m^2).
$$
The last three factors account for $a,b\ne\pm1$ and $(m+a^2)(m+b^2)\ne0$ from (7). The other factors have already been excluded. In six fibers the excluded product vanishes identically; in the other nine, repeatedly removing its common factors from the gcd leaves one. This proves the proposition.
