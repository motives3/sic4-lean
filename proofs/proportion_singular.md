# The triple and the mark give two bases

**Theorem.** Under [the normalization](parallel-levels.md) for the three parallel levels, $j^2+1\ne0$. In particular both middle entries $X,Y$ on the triple are nonzero. The three rows on the triple together with the marked row form a basis, and the same holds for the columns.

We will use the three anchor equations on a single six-point level. A fourth equation follows from the Gram matrix of six coordinate functions on the level. Two linear combinations of these four quadrics, with linear forms as coefficients, suffice to rule out the singular case.

## The chosen level

Suppose $j^2=-1$. Recall that $s=u-v$, the triple has $s=t$, and $j=t^2/\beta$. The normalization gives

$$
XY=0,\qquad tH=-1,\qquad
\delta=d/t,\qquad D=\delta^2=-1-j.
$$

We may assume $X=0$, allowing $Y$ to be arbitrary. Indeed, transposing the array, reversing the three exterior coordinates and negating both exterior parts sends

$$
(u,x,c\,;\,h,y,v)\longmapsto(-v,-y,-h\,;\,-c,-x,-u).
$$

This preserves $s$, replaces $d$ by $-d$ and takes $(X,Y)$ to $(-Y,-X)$. The level moments used below hold in both orders.

Use the scaled functions $a=u/t$, $b=v/t$, $c_0=tc$, $h_0=th$. On the triple, indexed by $i\in\mathbb F_3$, their values are

$$
\begin{aligned}
a_i&=-1+\delta i, & b_i&=1+\delta i,\\
(c_0)_i&=1+(j/\delta)i-ji^2, &
(h_0)_i&=-1+(j/\delta)i+ji^2 .
\end{aligned}
$$

Put
$$
T=j-1,\qquad A=1+j,\qquad E=1-j,\qquad
B=(1-j)(1+t),\qquad \Delta=D-t.
$$

We have $T^2=j$ and $(tT-t)^2=\beta$. Thus $s=tT$ is one of the two six-point levels. Use $\langle f\rangle$ for the sum of $f$ on this level. Define there

$$
M=xY,\qquad z=a+T,\qquad w=c_0+h_0,\qquad
y_0=y-TY,\qquad r=c_0+w-M .
$$

Since $a=z-T$ and $b=z+T$ in characteristic three, the normalization $a h_0+xy+c_0 b=-1$ gives

$$
x y_0=Tr-zw-1. \tag{1}
$$

## The Gram matrix of six functions

Let $V$ be the evaluation matrix with columns $1,r,z,w,x,y_0$. With the ordinary dot product the Gram matrix is

$$
V^{\mathsf T}V =
\begin{pmatrix}0&jT\\jT&B\end{pmatrix}
\oplus
\begin{pmatrix}-D&E\\E&B\end{pmatrix}
\oplus
\begin{pmatrix}0&A\\A&0\end{pmatrix}. \tag{2}
$$

To see this, let $m$ denote the sum on all fifteen exterior labels and $m_t$ the sum on the triple. Subtracting the indicators of the two levels gives

$$
\langle f\rangle=m_t(f)+\frac{t^2-t^2T^2}{\beta}m(f)
-\frac{t(T-1)}{\beta}m(sf). \tag{3}
$$

The first moments of $a,b,x,y$ vanish, while $\langle c_0\rangle=jT$ and $\langle h_0\rangle=-jT$. The second moments we need are

$$
\begin{aligned}
\langle a^2\rangle&=-D, &
\langle ax\rangle=\langle ay\rangle=\langle x^2\rangle=\langle y^2\rangle&=0,
&\langle xy\rangle&=A,\\
\langle ac_0\rangle&=j, &
\langle ah_0\rangle&=A, &
\langle c_0h_0\rangle&=0,\\
\langle c_0^2\rangle=\langle h_0^2\rangle&=-B, &
\langle xc_0\rangle=\langle xh_0\rangle&=0, &
\langle yc_0\rangle=-\langle yh_0\rangle&=jY .
\end{aligned} \tag{4}
$$

The first line follows from the middle-coordinate level moments in the normalization. For the other lines the global sums of the unscaled products vanish except for $m(uh)=1$. Their pairings with $s$ vanish except for $m(sc^2)=m(sh^2)=-1$. These follow from the mixed moments and the contractions of the marked cubic tensors with $u$ on the row side and $-v$ on the column side. These contractions have only their $c,c$ and $h,h$ entries, respectively. They are unchanged by the shears since only $c$ contains the original $c$ and only $h$ contains the original $h$, both with coefficient one.

Direct summation on the triple gives

$$
m_t(uc)=j,\qquad m_t(uh)=m_t(ch)=0,\qquad
m_t(c^2)=m_t(h^2)=j^2/d^2 .
$$

Now use (3), $t^2j^2/d^2=-1/D$ and $B=1-j-jt(T-1)$. The entries involving $x,y$ use $x=0,\ y=Y$ on the triple. This proves (4). Substitution into the definitions of $r,z,w,y_0$ gives (2), where $E=j+A$ and $A=j(1-T^2)$. The determinant of the middle block is $-DB-E^2=\Delta$.

## Four equations on the level

The opposite Gram entries between a point of the level and the triple label $0$ are $P$ and $-Q$, with

$$
P=-1-a+c_0+M,\qquad Q=1+h_0-b .
$$

Thus $PQ=1$, $M=P+Q-z-w$ and $r=-P+Q+1-T$. The two entries against triple label $i$ are

$$
P+\frac{D(P+1-M)-a}{\delta}i+ja i^2,\qquad
-Q+\frac{D(Q-1)-b}{\delta}i-jb i^2 .
$$

The product equals $-1$ for each $i\in\mathbb F_3$. Reduce the product plus one modulo $i^3-i$. Its three coefficients in increasing order are $-L,\ \delta G,\ F+DL$, where

$$
\begin{aligned}
F&=D\big(P(b-1)+Q(a+1)+ab\big)+T+M\big(D(1-Q)+b\big),\\
G&=Q(a-1)-P(b+1)+jz+M(Q+jb),\\
L&=PQ-1.
\end{aligned}
$$

Consequently $F=G=L=0$.

For the fourth equation set $R=V^{\mathsf T}V$. The adjugate product rule gives

$$
V\operatorname{adj}(R)V^{\mathsf T}=\det(R)I
$$

even if $\Delta=0$. Using the three blocks in (2), a diagonal entry gives, after canceling nonzero factors,

$$
0=\Delta\big((jT)^2 A+BA+r(jT)A+x y_0(jT)^2\big)
 -(jT)^2 A\big(Bz^2+Ezw-Dw^2\big).
$$

Substitution of (1) turns the right side into $j^2 H_1$ with

$$
\begin{aligned}
H_1={}&\Delta\big(Tr-1-T^2zw-(1-T^2)(A+t(T-1))\big)\\
 &-AT^2\big(Bz^2+Ezw-Dw^2\big).
\end{aligned}
$$

Hence $H_1=0$. Each of $F,G,H_1,L$ is a quadratic in $P,Q,z,w$.

## Two cubic identities

Equation (4) gives the sums of all linear and quadratic monomials.

$$
\begin{aligned}
\langle 1\rangle=\langle z\rangle=\langle w\rangle=\langle PQ\rangle&=0,\\
\langle P\rangle=-\langle Q\rangle&=jT,\\
\langle P^2\rangle=\langle Q^2\rangle&=jT+tj(T-1),\\
\langle Pz\rangle=\langle Qz\rangle&=jT^2-1,\\
\langle Pw\rangle=\langle Qw\rangle&=-E-B,\\
\langle z^2\rangle&=-D,\qquad
\langle zw\rangle=E,\qquad \langle w^2\rangle=B .
\end{aligned}
$$

Pure cubic sums follow from $\langle f^3\rangle=\langle f\rangle^3$. To eliminate the other cubic terms, take the following multipliers.

$$
\begin{aligned}
R_F&=t\big((1+j+t)P+(-1+(1-j)t)z+(j-(1+j)t)w\big),\\
R_G&=t\big((1+(j-1)t)P+(1+j+t)z+(1-j-jt)w\big),\\
R_H&=(j-1)(1-t)z-(j+t)w,\\
R_L&=t\big((j-1+jt)(P+Q)+(-1-j-t)z+(1-j-jt)w\big).
\end{aligned}
$$

Expanding the sum of products and reducing by $j^2=-1$ cancels every mixed cubic. Substitution of the listed moments yields

$$
0=\langle R_F F+R_G G+R_H H_1+R_L L\rangle=-t(t-D)^2.
$$

Since $t\ne0$, we have $t=D$. The middle block of (2) now has determinant zero. In fact $w=-jz$ pointwise. To prove this, $w+jz$ pairs to zero with every column of $V$ because $jD=E$ and $\Delta=0$. The five columns $1,r,z,x,y_0$ have nondegenerate Gram. Their orthogonal complement in the six-label space is a nondegenerate line, so the zero norm of $w+jz$ forces it to vanish.

Substituting $w=-jz$ into $F,G,L$ gives the second cancellation. Again every mixed cubic disappears, this time in the identity

$$
0=\big\langle P\big((j-1)F+jG+DL\big)
 +Q\big(F+(1+j)G\big)+z\big((1+j)F+G\big)\big\rangle=j .
$$

This contradicts $j^2=-1$. We conclude that $X$ and $Y$ are both nonzero. After removing the marked coordinate the remaining three columns of the row array on the triple span the polynomials of degree at most two in $i$, since $X,d,\eta$ are nonzero. The column array has the same property using $Y,d,\eta$. Evaluation at the three field elements is invertible, proving both basis assertions.

## Exact check

The [coefficient checker](../checks/proportion_singular.py) expands the four equations and both cubic combinations over $\mathbb F_3[j]/(j^2+1)$. It rejects any remaining mixed cubic before using the moment values. From the repository root, with SymPy installed and Python assertions enabled, run

~~~sh
python -B checks/proportion_singular.py
~~~
