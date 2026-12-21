# Excluding the level parameter $j=1$

Assume [the normalization](parallel-levels.md) over the algebraic closure of $\mathbb F_3$. We show that $j=1$ is impossible. The six labels on the zero level suffice. Their moments force an extra linear relation, and the remaining coordinates are determined by a cubic and a choice of sign. The two labels with opposite signs violate reciprocity.

## The zero level

If $j=1$, then $\beta=t^2$, $\eta=1/t$, $D=d^2/t^2=1$, $H=0$ and $XY=-1$. On the fifteen unmarked labels put

$$
U=u/t,\quad V=v/t,\quad H'=th,\quad C'=tc,\quad
A=x/X,\quad B=y/Y,\quad S=U-V .
$$

Here the coordinates include the shears of the normalization. The values of $S$ are $1,0,-1$ with multiplicities $3,6,6$. On the triple replace the parameter $i$ by $(d/t)i$, which just permutes $\mathbb F_3$. The triple is then

$$
U=-1+i,\qquad V=1+i,\qquad A=B=1,\qquad H'=i+i^2,\qquad C'=i-i^2 .
$$

For any two unmarked labels $l,m$, the Gram entry is

$$
G_{lm}=-1+U_l H'_m-A_l B_m+C'_l V_m .
\tag{1}
$$

Define
$$
p=-(H'+C'),\qquad q=C'-H',\qquad o=B-A,\qquad n=-A-B .
$$
Thus $H'=p+q$, $C'=p-q$, $A=n+o$ and $B=n-o$. On $S=0$ write $L=U=V$.

Let $m_a$ denote summation on $S=a$ and $m$ summation over the fifteen unmarked labels. The Gram matrix of $1,L,p,o,n,q$ for the pairing $m_0(fg)$ is

$$
\begin{pmatrix}
0&0&0&0&0&0\\
0&-1&1&0&0&0\\
0&1&P&0&0&0\\
0&0&0&-1&0&0\\
0&0&0&0&1&-1\\
0&0&0&0&-1&P
\end{pmatrix},
\qquad P=t-1 .
\tag{2}
$$

To see this, the level indicators give $m_0(f)=m_1(f)+m(f)+m(Sf)$. On the triple $p=i$, $q=i^2$, $o=0$ and $n=1$. The first moments of $L,p,o,n,q$ on the zero level all vanish. For the ordinary second moments on all fifteen labels we have $m(UH')=m(VC')=1$, $m(AB)=-1$ and the remaining pairings of $U,V,H',C',A,B$ vanish. Thus the only nonzero ordinary pairings in the list $U,p,o,n,q$ are

$$
m(Up)=m(Uq)=-1,\qquad m(o^2)=-1,\qquad m(n^2)=1 .
$$

For the cubic correction $m(Sf)$ on products of two of those five functions, the only nonzero entries are $m(Sp^2)=m(Sq^2)=t$. Indeed $m(S(H')^2)=m(S(C')^2)=-t$. In the marked cubic tables contraction with $u$ on the row side leaves only the $c,c$ entry and contraction with $-v$ on the column side only the $h,h$ entry, both $-1$. The shears preserve these two entries, and all mixed third moments vanish. Combining these sums gives (2).

The constant vector on six labels is isotropic. Its orthogonal complement modulo the constant vector has dimension four. The $L,p$ block has determinant $-P-1=-t\ne0$, and $o$ has norm square $-1$. Thus the $n,q$ block must be singular. This forces $P=1$, hence $t=-1$. Moreover $L,p,o,n$ span that four-dimensional quotient. Since $q+n$ is orthogonal to those four functions and to $1$, it is constant. Put $a=1+q+n$.

## A cubic for the six labels

On the zero level write $w=p-o$, $T=L+p$ and $D_0=L+w$. The two directed Gram entries between such a label and triple index $i$, by (1), are

$$
-a+w+i(T-q)+i^2 L,\qquad -a-w+i(T+q)-i^2 L .
$$

The products at $i=0,1,-1$ must equal $-1$. At $i=\pm1$ the two entries become $-a+D_0+i(T-q)$ and $-a-D_0+i(T+q)$. Taking the even and odd parts of their product, and also using the diagonal equation in (1), gives

$$
w^2=1+a^2,\qquad T^2-D_0^2=q^2-w^2,\qquad aT=qD_0,
\qquad 1-Lp-n^2+o^2=0 .
$$

Substitute $L=D_0-w$, $o=T-D_0$, $p=w+T-D_0$ and $n=a-1-q$ in the diagonal. After using $T^2-D_0^2$ we obtain

$$
w(T+D_0)=a^2+a+(a-1)q=:M .
$$

Since $m_0(Lw)=1$ by (2), $w$ is not identically zero. Its square is constant so it never vanishes. From $aT=qD_0$,

$$
(a+q)(T-D_0)=(q-a)(T+D_0).
$$

Multiplying by $w^2(T+D_0)$ and using the preceding equations gives

$$
\begin{aligned}
0&=(q-a)M^2-(q+a)(1+a^2)(q^2-1-a^2)\\
 &=a q^3-(a^2+a)q^2+(1-a^3-a^2)q+a^4+a^3+a .
\end{aligned}
\tag{3}
$$

If $a=0$, (3) would give $q=0$ identically, contrary to (2). For $a\ne0$ the first line of (3) excludes $q=-a$, since $M=2a$ there. Thus $q,w$ fix all coordinates by

$$
T=\frac{qM}{(q+a)w},\qquad D_0=\frac{aM}{(q+a)w}.
$$

There are at most three values of $q$ and two signs of $w$ at each one. The six labels have distinct coordinates by reciprocity. Hence all three distinct roots occur, twice each. Since $m_0(q)=0$, Viète's formula gives $0=2(a+1)$, or $a=-1$.

## The two labels with the same root

Now $q^3-q+1=0$, $w^2=-1$ and $M=q$. The two signs of $w$ at a fixed $q$ give opposite $L,p,o$ and the same $n,q$, with

$$
L=\frac{-1}{(q-1)w},\qquad
o=\frac{q(q+1)}{(q-1)w},\qquad n=1-q .
$$

By (1) and the diagonal equation, the two entries between these labels are $n^2\pm(no-Lq)$. The cubic gives $no-Lq=(q+1)/((q-1)w)$. Multiplying their product plus one by $(q-1)^2$ gives

$$
(q-1)^6+(q+1)^2+(q-1)^2=(q^3-1)^2-q^2-1=-q .
$$

This is nonzero by the cubic, contradicting the required product $-1$. Thus $j=1$ cannot occur.

The [symbolic checker](../checks/proportion_unit.py) verifies the moment arithmetic in (2), the two directed anchor entries, the formation of (3) and the final reduction. From the repository root with SymPy installed and assertions enabled, run `python -B checks/proportion_unit.py`.
