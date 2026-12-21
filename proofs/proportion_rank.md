# Full rank on the six-point levels

**Proposition.** In [the normalization](parallel-levels.md) with three parallel levels of sizes $3,6,6$, suppose $XY\ne0$ and $j\ne1$. On either six-point level the functions $1,u,x,c,h,y$ are linearly independent.

A rank drop would give a linear relation between two coordinates on the chosen level. Substituting it into the four equations from the diagonal and the triple leaves just four possible irreducible factors for the level parameter. We exclude each by summing polynomial identities on the six points.

## 1. The Gram matrix on one level

Work over the algebraic closure of $\mathbb F_3$. The exterior rows and columns are $(-1,u,x,c)$ and $(1,h,y,v)^{\mathsf T}$. Their diagonal entries are one, and opposite entries at distinct labels have product $-1$. The levels of $s=u-v$ are $t$ on the triple and $t\pm\sqrt{\beta}$ on the six-point sets. Write

$$
 j=\frac{t^2}{\beta},\qquad \delta=\frac{d}{t},\qquad
 D=\delta^2=\frac{j^2+j-1}{j^2},\qquad H=j-\frac{j}{D}.
$$

Here $\beta,t,d$ are nonzero. Rescale $x,y$ inversely so that the middle entries on the triple become $1$ and $Y$, where from now on $Y$ denotes the original product $XY=(j^2+1)/(j^2+j-1)$. The triple has coordinates, for $i\in\mathbb F_3$,

$$
\begin{aligned}
 u/t&=-1+\delta i,&v/t&=1+\delta i,&x&=1,& y&=Y,\\
 th&=H+ji/\delta+ji^2,&tc&=-H+ji/\delta-ji^2.
\end{aligned}
$$

Choose the sign of $m$ with $m^2=j$ so that the six-point level under consideration is $s=t\tau$, where $\tau=1+1/m$. Put

$$
 A=j(1-\tau^2)=m-1,\qquad P=-j^2/D+(1-\tau)jt .
$$

Make the invertible change of coordinates

$$
 u=t(\ell-\tau),\quad v=t(\ell+\tau),\quad
 th=p+q,\quad tc=p-q,\quad x=n+o,\quad y=Y(n-o).
$$

Write $[F]$ for the sum of $F$ over the six points. Under the pairing $[F G]$, the Gram matrix in the order $(1,q,n,\ell,p,o)$ is block diagonal, with blocks

$$
 \begin{pmatrix}
 0&-\tau j&0\\
 -\tau j&P&-j\\
 0&-j&-A/Y
 \end{pmatrix},
 \qquad
 \begin{pmatrix}
 -D&-j-A&0\\
 -j-A&P&0\\
 0&0&A/Y
 \end{pmatrix}.
$$

To see this, write $M$ for the sum over all fifteen exterior labels and $M_t$ for the triple sum. Subtract the two indicators $1-(s-t\tau)^2/\beta$ and $1-(s-t)^2/\beta$ to obtain

$$
 [F]=M_t(F)+A M(F)+(1-\tau)(j/t)M(s F).
$$

For $Z=(1,u,x,c,h,y)^{\mathsf T}$ the only nonzero entries of $M(ZZ^{\mathsf T})$, up to symmetry, are $(u,h)$ and $(x,y)$, both one. In $M(sZZ^{\mathsf T})$ the only such entries are $(1,h)$ with value one and $(1,c),(h,h),(c,c)$ with value $-1$. These restricted moments follow from the marked second and third moments and survive the shears and inverse rescaling in the normalization. Apply the indicator formula to each coordinate product, using $\ell=u/t+\tau$ on all labels, in particular $\ell=\delta i+\tau-1$ on the triple.

## 2. Consequences of a rank drop

The first block is nonsingular because $m\ne0,\pm1$. A rank drop thus requires

$$
 0=-DP-(j+A)^2=mDt+(j-1)(m+1).
$$

The Gram matrix would have rank five. The square evaluation matrix would then be singular, have rank at least five and have the same kernel as its Gram matrix. Hence on all six points

$$
 t=-\frac{(j-1)(m+1)}{mD},\qquad
 p=\lambda\ell,\qquad \lambda=\frac{j+A}{D}.
$$

Define

$$
\begin{aligned}
 R&=H+\lambda,&G&=R+j,&C&=A-j,\\
 E_0&=-q+Yn-(1+\tau H),&E_1&=E_0-\tau j,&L&=Dq+\tau j.
\end{aligned}
$$

The diagonal equation and the three opposite-product equations against the triple become

$$
 Q\begin{pmatrix}\ell^2\\ \ell o\\o^2\end{pmatrix}=
 \begin{pmatrix}1+\tau q+Yn^2\\1+E_0^2\\1+E_1^2-L^2/D\end{pmatrix},
 \qquad
 Q=\begin{pmatrix}
 \lambda&0&Y\\
 R^2&-RY&Y^2\\
 G^2-C^2/D&-GY&Y^2
 \end{pmatrix},
$$

$$
 a\ell+bo=0,\qquad a=CE_1+GL,\qquad b=YL.
$$

Indeed the diagonal condition is $1-\ell p+\tau q+Y(n^2-o^2)=0$. The opposite entries for $i=0$ are $E_0\pm(R\ell+Yo)$. For $i=\pm1$ they are

$$
 E_1+iC\ell/\delta\ \pm\ (G\ell+Yo-iL/\delta).
$$

Taking the constant and linear terms in $i$ of their product, using $i^2=1$, gives the last row and the equation $a\ell+bo=0$.

## 3. Eliminating the parameter

When $\det Q\ne0$, solve for $\ell^2,\ell o,o^2$ as quadratics $U,V,W$ in $q,n$. Every point satisfies

$$
 f=aU+bV=0,\qquad g=aV+bW=0,\qquad h=UW-V^2=0.
$$

The first two equations follow by multiplying $a\ell+bo$ by $\ell,o$. The Gram matrix supplies the sums of all monomials through degree two, and $[z^3]=[z]^3$ supplies the sums of their cubes. Sum $f,g,nf,qf,ng,qg,h$. The coefficient of $n^4$ vanishes in each expression, leaving six unknown sums,

$$
 [qn^2],\quad [q^2n],\quad [qn^3],\quad [q^2n^2],\quad [q^3n],\quad [q^4].
$$

The determinant $\Delta$ of the seven rows with the constant column appended must vanish. Write $F=m^4+m^2-1$ and $B_\pm=m^2\pm m-1$. Direct expansion gives

$$
 \det Q=\frac{m^6(m-1)B_-^3 B_+^2 p_0}{F^4},
 \qquad
 \Delta=\frac{(m+1)B_+^4 F^{11}p_1p_2p_3}{m^{47}(m-1)^3 B_-^2 p_0^6},
$$

where

$$
\begin{aligned}
 p_0&=m^5-m^3+m^2-m-1,\\
 p_1&=m^5-m^3-m^2-1,\\
 p_2&=m^6-m^4+m^3+m^2-m+1,\\
 p_3&=m^9-m^8+m^6+m^5+m^4-m^3-m^2-m+1.
\end{aligned}
$$

Here $F=j^2D\ne0$ and $B_- B_+=m^4+1\ne0$. Thus $p_0=0$ if $Q$ is singular, and otherwise $p_1p_2p_3=0$. Each factor is irreducible over $\mathbb F_3$.

## 4. Checking the four remaining cases

The [exact checker](../checks/proportion_rank.py) verifies the two determinant identities over $\mathbb F_3(m)$ and performs the following eliminations over $\mathbb F_3[m]/(p_i)$.

- For $p_0$, use the four quadrics in Section 2 directly. Multiply by monomials of degree at most two and retain the products even in the pair $(\ell,o)$ under simultaneous negation. Sum the equations and insert the known sums and their cubes. This leaves 27 unknowns. The parity condition selects equations valid on each point without imposing any symmetry on the six points.
- For each of $p_1,p_2,p_3$, sum all monomial multiples of $f,g,h$ through degree six in $q,n$. This leaves 17 unknowns after the same substitutions.

In all four cases row reduction produces a nonzero constant row. This contradiction persists under scalar extension to the algebraic closure, ruling out every root of each factor. Both six-point levels therefore have full rank.

Run the checker from the repository root with SymPy and assertions enabled.

~~~sh
python -B checks/proportion_rank.py
~~~
