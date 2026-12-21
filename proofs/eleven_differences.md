# Difference data on the four repeated pairs

Consider a regular marked array over the algebraic closure of $\mathbb F_3$ in the additive case of [Eleven endpoint pairs](eleven-pairs.md), with $e\ne1$, $m(T^{10})\ne0$, and exactly eleven distinct endpoint pairs. The four repeated pairs each occur twice. The two middle coordinates on each doubleton have known means after normalization. Their half differences are still unknown, but their squares and products satisfy a small system of equations.

**Proposition.** The five rows in (4) and the four remainder rows in (5) hold for some $s_e,s_b,h,g$ with $g\ne0$. In particular two determinants vanish. The first uses the five rows in (4). The second uses the four remainder rows and the first row of (4), as specified below. Neither conclusion requires a rank assumption on the rows.

## Parameters

Here are the formulas from the eleven-pair theorem that we need. Let $m$ sum over all fifteen exterior labels with multiplicities. Set $b=e+1$, $K=1-e$, $q=1/K$, $\ell=1/(keb)$, and $z=T-r$. The endpoints are $u=keU$, $v=kbV$, where

$$
 U=z^3+bz+br-a_0,\qquad V=z^3+ez+er-a_0,\qquad a_0=a-r^3.
$$

The products on the repeated and single values of $z$ are respectively

$$
 D(z)=z^4+pz^2+dz+pt,\qquad R(z)=z^3D(z)+jz,
 \qquad t=p-q,\qquad d=qr-\ell,\qquad w=Kd.
$$

The roots of $DR$ are distinct. Neither root of $z^2-t$ belongs to this support. We use

$$
 S=K^2,\quad X=Kp,\quad Y=X-1=Kt,\quad N=Kw^2,\quad
 Z=L/w,\quad A=K\ell/w,\quad B=K^3j.
$$

Here $L$ is the residue parameter in Section 5 of the eleven-pair theorem. All seven displayed parameters are nonzero, and $S\ne1$, $X\ne S$, $Y\ne N$. Put $\chi=eb=S-1$, $\tau=X-S$, and

$$
 \rho=(Y-N)/(NZ),\qquad P=1+\rho Z=Y/N,\qquad
 Q=Z(\rho Z-1)-\rho^2,\qquad T_0=\rho-Z-1.
$$

We have $Q\ne0$ and $B=Y^2ZP/Q$. At $i=\pm\sqrt t$ put $F_i=-(1+(L-w)/i)$ and let $\varphi(z)=\sum_i F_i/(z-i)$. Both $F_i$ are nonzero, so $w^2ZT_0=t-(L-w)^2\ne0$. For convenience write

$$
 J=-\rho^2T_0Y^2/Q,\qquad h_0=S^2/J,\qquad H=1+A,\qquad M=Y+\chi A.
$$

Then $a_0=-tw-eb\ell=-wM/K$ and $r=wH$.

## The extra moments

By Sections 2, 3 and 5 of the eleven-pair proof, we may subtract an affine function of $U$ from $x$, an affine function of $V$ from $y$, and rescale each coordinate by a nonzero constant. The resulting coordinates $\xi,\eta$ have fiber means

$$
 \bar\xi=\varphi-(K/b)V,\qquad \bar\eta=\varphi-(K/e)U.
$$

Write $[f]=m(f)/n_8$ with $n_8=-jp$ and $g_0=[\xi\eta]\ne0$. The [marked identities](marked-identities.md) give, for every affine polynomial $W$ in $U,V$,

$$
 [\xi^2 W]=[\eta^2 W]=0,\qquad [\xi\eta W]=g_0 W(0,0).
$$

We also have

$$
 [\xi^2 V^2]=[\eta^2 U^2]=[\xi\eta UV]
 =[\xi^2\eta V]=[\eta^2\xi U]=0. \tag{1}
$$

For the last two, the original mixed fourth moments vanish because the row and column index multisets differ. In the first of these two equations, replacing a factor $x$ by a multiple of $u$ or a factor $y$ by a multiple of $v$ still leaves a column index $3$ absent from the rows. Terms involving constants vanish by the low moments, since the surviving $v$ cannot pair with $u$ or $x$, and both pure cubic tensors vanish on these coordinate pairs. The argument for the other equation uses row index $1$.

## Pole sums and difference functionals

Define

$$
 m_2(f)=\sum_{i=\pm\sqrt t}\frac{F_i^2 f(i)}{D(i)(tD(i)+j)},
 \qquad M_3=\sum_{i=\pm\sqrt t}\frac{F_i^3}{D(i)(tD(i)+j)}.
$$

For $\deg f\le6$ we have $[\varphi^2 f]=m_2(f)$. For $\deg f\le3$ with $f'$ constant, $[\varphi^3 f]=M_3 f'$. Indeed the normalized logarithmic derivative is

$$
 \left[1/(s-z)\right]=\frac{s^2-t}{D(s)R(s)}.
$$

At $s=i$ it vanishes. Its negative derivative gives $[(z-i)^{-2}]=1/(D(i)(tD(i)+j))$, and $[(z-i)^{-3}]=0$ by cubing the unnormalized sum. The polynomial parts in these two partial fraction calculations have degree below eight and sum to zero. Write $m_0=m_2(1)$ and $m_1=m_2(z)$. Direct substitution gives

$$
 \frac{m_0}{h_0}=-\frac{K(\rho+1)}{Y},\qquad
 \frac{m_1}{h_0}=\frac1w,\qquad
 \frac{m_2(D)}{h_0}=\frac{\rho-1}{K},\qquad
 \frac{M_3}{h_0}=\frac{KT_0}{Y}. \tag{2}
$$

To verify (2), substitute $i=w\lambda$, $\lambda^2=P$, $D(i)=qw^2(\lambda-P)$, $j=qw^4 P^3Z/Q$, $F_i=-(1+(Z-1)/\lambda)$. Reduce each rational function to a linear polynomial in $\lambda$ by multiplying numerator and denominator by the conjugate denominator. Summing over the two signs gives the negative of its constant term.

On each of the four doubletons $z$ let the paired middle coordinates be $\bar\xi\pm a_z,\bar\eta\pm b_z$, with the same sign. Introduce three linear functionals on functions of $z$ by

$$
 (S_e(f),S_b(f),C(f))
 = \frac{1}{n_8}\sum_{D(z)=0} f(z)(a_z^2,b_z^2,a_z b_z).
$$

Since $2=-1$, the square moment satisfies $[\xi^2 f]=[\bar\xi^2 f]-S_e(f)$, with analogous identities for the other two products. For $f$ affine in $U,V$ we have $[\bar\xi^2f]=[\bar\eta^2 f]=[\bar\xi\bar\eta f]=m_2(f)$ by the endpoint moments and pole division. Since $z=U-V-r$ and $z^3=-eU+bV+a_0$, the four unknowns $s_e,s_b,h,g$ are specified by the table

$$
\begin{array}{c|rrrr}
  &1&z&z^2&z^3\\ \hline
 S_e&m_0&m_1&tm_0+h_0s_e&tm_1\\
 S_b&m_0&m_1&tm_0+h_0s_b&tm_1\\
 C&m_0-g_0&m_1+rg_0&tm_0+h_0h&tm_1-a_0g_0
\end{array}
\qquad g=g_0/(Kh_0)\ne0. \tag{3}
$$

The symbols $h,g$ here are local scalar parameters. The table determines all three functionals because $D$ has four distinct roots.

## Five linear equations

Use $(c,f,\sigma)=(e,b,-1)$ or $(b,e,1)$, with $V_e=V$, $V_b=U$, and define

$$
\begin{aligned}
 D_c&=X(1+cK)+Sc^2, \qquad D_{\star}=-\chi\tau,\\
 \Gamma_c&=(X+cK)XY-N\big((cKH+M)^2+(X+cK)H-M\big),\\
 \Gamma_{\star}&=\tau XY+N\big(\chi H\tau+M(SH-M+1)\big),\\
 \rho A_c&=\rho+(cK+Y)(\rho-1)+\sigma c A,\\
 \rho YK B_c
 &=\rho Y\big(cK+Y-N(Z-1)H\big)+(X+Y)Y(\rho A_c-\rho)\\
 &\quad-A(S-Y)\big((cK+Y)N(Z-1)\rho
             -(cK+Y-\sigma cA)(Y-N(Z-1)\rho)\big).
\end{aligned}
$$

The five equations are

$$
\begin{aligned}
 0&=D_{\star} h-\Gamma_{\star}g+J/\chi-\chi(\rho-1),\\
 0&=D_c s_c+(1+cK)(\rho-1)-J/f^2,\\
 0&=(KA_c+f\tau-D_c/c)s_c+(-KA_c+D_c/f)h\\
    &\quad +(K^2B_c-\Gamma_c/f)g-K^3(\rho-1)/\chi-cS T_0/Y .
\end{aligned} \tag{4}
$$

Here the last two equations range over both choices. To see the first two, divide $V_c^2$ and $UV$ by $D$. The respective quotients are $z^2-p-c$ and $z^2+K-p$. The coefficient of $z^2$ in the remainder is $D_c/S$ or $D_{\star}/S$, respectively. Applying the linear functional $(1,z,z^2,z^3)\mapsto(1,-r,0,a_0)$ to the same remainder gives $\Gamma_c/K^3$ or $\Gamma_{\star}/K^3$. Thus (3) gives

$$
\begin{aligned}
 S_c(V_c^2)-m_2(V_c^2)&=(q+c)m_2(D)+h_0D_c s_c/S,\\
 C(UV)-m_2(UV)&=-(K-q)m_2(D)+h_0(D_{\star}h-\Gamma_{\star}g)/S.
\end{aligned}
$$

The same division gives

$$
\begin{aligned}
 C(V_c^2)-m_2(V_c^2)&=(q+c)m_2(D)+h_0(D_c h-\Gamma_c g)/S,\\
 S_c(UV)-m_2(UV)&=-(K-q)m_2(D)+h_0D_{\star}s_c/S .
\end{aligned}
$$

For the means $x_c=\varphi-(K/f)V_c$ we obtain

$$
 [x_c^2V_c^2]=m_2(V_c^2)+K^2/f^2,\qquad
 [x_e x_b UV]=m_2(UV)-K^2/\chi.
$$

Indeed $[\varphi W]=1$ for every monic polynomial $W$ of degree nine, by division by the two linear denominators. Also $[V_c^4]=c/K$, $[UV^3]=b/K$, $[VU^3]=e/K$, $[U^2V^2]=0$. This gives the first two equations by (1).

For the last equation of (4), expansion on the doubletons gives

$$
 S_c(x_f V_c)-C(x_cV_c)=[x_c^2 x_f V_c]
 =cM_3+(K/f)m_2(V_c^2)-(K/c)m_2(UV)+K^3/(f^2c).
$$

For example, summing $(x_e\pm a_z)^2(x_b\pm b_z)$ over the two signs gives $2x_e^2x_b-a_z^2 x_b+a_z b_z x_e$. This accounts for the sign of each functional on the left. Put $\mathcal H(z)=z^3-rz^2+pz+d-pr+a_0$. Division of $D(z)-D(i)$ by $z-i$ gives

$$
 (S_c-C)((z-i)^{-1})=
 -\frac{h_0(s_c-h)i+g_0\mathcal H(i)}{D(i)}.
$$

Therefore $(S_c-C)(\varphi V_c)=h_0(s_c-h)A_c+g_0B_c$, where

$$
 A_c=1-\sum_i F_i V_c(i)i/D(i),\quad
 B_c=c+t-(L-w)r-\sum_i F_i V_c(i)\mathcal H(i)/D(i).
$$

The polynomial formulas above follow using $V_c(i)=(c+t)(i+w)+\sigma c\ell$, $\mathcal H(i)=(p+t)i-(w/K)A(S-Y)$, and $i^2=t$. Substitution and multiplication by $K/h_0$, followed by subtraction of the square equation in (4) divided by $c$, give the last equation of (4).

In the accompanying code the mixed row is multiplied by $Q\chi$, the square rows by $Qf^2$, and the remaining rows by $\chi\rho Y$. The resulting matrix in columns $(s_e,s_b,h,g,1)$ must have zero determinant.

## The four rank conditions

At any root $z$ of $D$, the individual weights in (3), multiplied by $D'(z)$, are

$$
 F(z)+h_0s_e z,\qquad F(z)+h_0s_b z,\qquad
 F(z)+h_0 h z-g_0\mathcal H(z),
$$

where $F(z)=m_0(z^3+(p+t)z+d)+m_1(z^2+p+t)$. This is Lagrange interpolation, applying (3) to $D(T)/(T-z)$ in the variable $T$. The product of the first two entries equals the square of the third. Set $\zeta=z/w$ and put

$$
\begin{aligned}
 D_0(\zeta)&=N^2\zeta^4+XN\zeta^2+N\zeta+XY,\\
 \phi(\zeta)&=-N(\rho+1)(N\zeta^3+(X+Y)\zeta+1)+NY\zeta^2+Y(X+Y),\\
 \psi(\zeta)&=NY\big(N\zeta^3-HN\zeta^2+X\zeta+Y-(X+\chi)A\big),\qquad l(\zeta)=NY\zeta.
\end{aligned}
$$

Using (2), multiplication of the three entries by $NY/(h_0 w)$ gives $\phi+s_e l,\phi+s_b l,\phi+h l-g\psi$, respectively. Hence

$$
 (\phi+s_e l)(\phi+s_b l)-(\phi+h l-g\psi)^2\equiv0 \pmod {D_0(\zeta)}. \tag{5}
$$

Conversely (5) gives exactly the pointwise rank conditions on the difference weights, since $D_0(\zeta)=K^2D(w\zeta)$ has four distinct roots. Over an algebraically closed field a symmetric $2\times 2$ matrix of rank at most one is a column times its transpose. This recovers the half differences at each root up to simultaneous sign, including the zero case. Other frame and incidence equations may still obstruct a completion.

After division by $g\ne0$, the four coefficients of the remainder in (5) are linear equations in

$$
 \left((s_e+s_b+h)/g,\ 1,\ (s_es_b-h^2)/g,\ h,\ g\right).
$$

Indeed the coefficient polynomials before taking remainders are
$\phi l,-\phi\psi,l^2,-l\psi,-\psi^2$. If the mixed row of (4) in the original columns is $(0,0,R_h,R_g,R_0)$, it becomes $(0,R_0,0,R_h,R_g)$ in the new columns. Appending it to the four rows gives a second singular matrix since the displayed kernel vector has second coordinate one. This proves the proposition.

The implementation takes the four remainders by pseudo-division. Three steps multiply each ordinary remainder by $N^6$. In the expansion of the second determinant along its last row, all five cofactors are divisible by the unit $N^{30}Y^7$. The scripts check this division exactly.

## Exact verification

[The determinant calculation](../checks/eleven_differences.py) provides the rows and both determinant polynomials. [The independent coefficient check](../checks/eleven_differences_check.py) expands the moments at infinity, computes averages directly, evaluates the difference functionals by polynomial remainder, and interpolates the separate weights. Its independent indeterminates are $K,w,i,\rho,A,s_e,s_b,h,g$ with $i^2=t$ and $Z=(t/w^2-1)/\rho$. This parametrization imposes no extra restriction on the stated open set.

Run from the repository root with Python and python-flint installed.

```sh
python -B checks/eleven_differences.py
python -B checks/eleven_differences_check.py
```
