# Two triples and four doubles over the nine-element field

Use the [two-anchor coordinates](two-anchor-recovery.md) in characteristic three. An array of rank four on sixteen labels has diagonal one and off-diagonal opposite products $-1$. Dephase at $h$ and put $\lambda_j=G_{jk}$ on the fourteen exterior labels. Call an element rational if it belongs to $\mathbb F_9$.

**Proposition.** Suppose all the levels $\lambda_j$ are rational and their multiplicities are $3,3,2,2,2,2$. Then a rational principal quartet contains $h,k$.

Assume to the contrary that no off-diagonal entry between exterior labels is rational. Write $i^2=-1$. By the [scalar moments](edge-levels.md), the four doubled levels have sum $1$, pair sum $0$ and sum of reciprocals $-1$, since the two triples have multiplicity zero in the field. Thus the doubles are the roots of $Z^4-Z^3+mZ+m$, for their nonzero product $m$. Reducing $Z^8-1$ modulo this polynomial gives leading cubic coefficient $1+m$. All four roots are distinct in $\mathbb F_9^*$, so $m=-1$. Factoring gives
$$
 a=i,\qquad b=-i,\qquad c=-1+i,\qquad d=-1-i .
$$
The tripled levels $e,f$ are two of $1,-1,1+i,1-i$.

For labels $j,k'$ on levels $l,n$ we use $L_{jk'}=u_j w_{k'}^{\mathsf T}$ with two-entry rows $u_j,w_j$. Write $A(l,n)=1+l+n-ln$ and $q_l=l^2-l-1$. Then $L_{jj}=q_l$ and for distinct labels
$$
 (A(l,n)+L_{jk'})(A(l,n)+L_{k'j})=-ln.
 \tag{1}
$$
Within a double, both cross entries of $L$ must be nonrational. Put $U_l=\sum u_j$, $W_l=\sum w_j$ on a level and use the notation
$$
 M_{ln}=U_l W_n^{\mathsf T},\qquad
 B_l=\sum_{\lambda_j=l}(w_j^{\mathsf T}u_j-q_l I_2/2).
$$
All basis changes on $u$ are accompanied by the dual basis changes on $w$. We may interchange the roles of the lists since (1), the moment identities and the nonrationality of the cross entries are symmetric in them.

## 1. The grid at $a,b$

Set $p=d$, $p'=c$, $q=q_a=ap$, $q'=q_b=bp'$. We have $p+p'=1$, $p^2=p+1$, $(p')^2=p'+1$, $qq'=-1$. If $q\alpha,q\beta$ are the cross entries at $a$, set $x=\alpha\beta\ne0$. Equation (1) becomes
$$
 \alpha+\beta=(p+1)x-p .
 \tag{2}
$$
The analogous identity holds at $b$. At either level, a proportional pair of $u$ or $w$ rows makes $x=1$ in the corresponding equation by the two-by-two determinant. This forces both normalized cross entries to be $-1$, contrary to nonrationality.

Since $A(a,b)=0$ and $qq'=-ab$, the two-by-two principal determinant in $L$ at any labels on opposite levels vanishes. Thus they share a $u$ direction or a $w$ direction. Within each level neither direction repeats. Consequently a label at $b$ shares one direction with each of the two labels at $a$, and the other label at $b$ has the complementary choice. We can write the four pairs of rows as
$$
\begin{array}{c|c|c}
 & u & w\\ \hline
 a & (1,0) & q(1,\beta)\\
 a & (0,1) & q(\alpha,1)\\
 b & (r,0) & q'(1,1/\alpha)/r\\
 b & (0,s) & q'(1/\beta,1)/s
\end{array}
$$
for nonzero $r,s$. The normalized cross entries at $b$ have product $1/x$. It follows that
$$
 A_0=M_{aa}=q(p+1)(x-1),\qquad
 B_0=M_{bb}=q'(p+1)(x-1)/x,\qquad A_0B_0=(x-1)^2/x.
 \tag{3}
$$
In fact $M_{ab}M_{ba}=0$. Put $u=\alpha+\beta$ and $v=(p'+1)/x-p'=r/(s\beta)+s/(r\alpha)$. Expanding $M_{ab}M_{ba}/(qq')$ gives
$$
 1+u(1+1/x)+(1+u+x)v=0
$$
by (2). After interchanging the two lists if needed take $M_{ba}=0$. This interchange still gives the same grid form after a basis change and reordering within the levels. Denote $M_{ab}$ by $C$.

We record two more grid identities:
$$
 B_a=q\begin{pmatrix}0&\alpha\\ \beta&0\end{pmatrix},
 \qquad B_b=\frac{q'}{qx}B_a,\qquad
 U_aB_aW_a^{\mathsf T}=a A_0,\qquad U_bB_bW_b^{\mathsf T}=b B_0 .
 \tag{4}
$$
For instance the first contraction is $q^2(u+2x)=q^2p(x-1)$.

## 2. The two null levels $c,d$

Here $A(c,d)=0$, $cd=-1$ and $q_c=q_d=0$. Each $u,w$ pair at one label is orthogonal. Two proportional $u$ vectors within a level would give two zero cross entries, so the two directions are distinct. Using fresh paired bases, the four pairs have the form
$$
 \begin{array}{c|c|c}
 &u&w\\ \hline
 c&(1,0)&(0,t)\\
 c&(0,1)&(v,0)\\
 d&R(1,h')&K(-h',1)\\
 d&S(1,-h')&J(h',1)
 \end{array}
 \qquad v=-(h')^2t,\qquad RK=SJ=1/v .
$$
Indeed, a vector $(1,h')$ up to scale at $d$ requires $RKv=-RK(h')^2t=1$ by (1). The second direction must take the other root. All the displayed parameters are nonzero.

Write $P=tv=c^2 y$. The products of the cross entries at $c,d$ are $P,1/P$, respectively. Applying (1) within each pair yields
$$
 L=M_{cc}=c(1-y),\qquad L'=M_{dd}=d(1-1/y).
 \tag{5}
$$
Here $L=t+v$ and $L'=(h'/v)(S/R-R/S)$. Also
$$
 M_{cd}M_{dc}=1-LL',\quad
 B_c=\begin{pmatrix}0&v\\t&0\end{pmatrix},\quad B_d=-B_c/P,\quad
 U_cB_cW_c^{\mathsf T}=-P,\qquad U_dB_cW_d^{\mathsf T}=1 .
 \tag{6}
$$
For the first identity write $U_d=(j,k')=(R+S,h'(R-S))$ and $W_d=(k',j)/(vRS)$. Then $vj^2+t(k')^2=vRS$ and $L'=-jk'/(vRS)$.

The values $y=1,i,-i$ are forbidden. Indeed the cross entries at $c$ are the roots of $Z^2-LZ+P$, with discriminant $c^2(1+y^2)$, which is either zero or a square in $\mathbb F_9$ in these three cases.

## 3. Comparing the two pairs of levels

Let $D(Z)=\prod_l(Z-l)$ over the six levels, $k_l=l^2/D'(l)$. By [six-level interpolation](six-levels.md), $(U_l,W_l)/k_l$ is affine in $l$. Therefore, simultaneously for $V_l=U_l$ and $V_l=W_l$,
$$
 V_c=m_c(V_a+t_0 V_b),\qquad V_d=m_d(V_a-t_0 V_b),\qquad
 m_l=\frac{k_l(b-l)}{k_a(b-a)},\qquad
 t_0=\frac{k_a(c-a)}{k_b(b-c)} .
$$
The minus sign uses $(d-a)/(b-d)=-(c-a)/(b-c)$. Put $W=m_c^2$, $V=m_d^2$, $T=t_0^2$. The diagonal entries and the determinant of the pairing matrix on $c,d$ now give
$$
 \frac{c(1-y)}W+\frac{d(1-1/y)}V+A_0+TB_0=0,
 \qquad WVT\,\frac{(x-1)^2}{x}+\frac{(y+1)^2}{y}=0.
 \tag{7}
$$
Indeed, the two diagonal terms divided by $W,V$ are $A_0+TB_0\pm t_0 C$. By (6) the determinant is $2LL'-1=-(y+1)^2/y$.

For $g_l=(1-e/l)(1-f/l)$ the traceless two-factor moments give $\sum_l g_l B_l=0$. By (4) and (6),
$$
 (g_a+g_b q'/(qx))B_a+(g_c-g_d/P)B_c=0.
$$
If the matrices are independent then $x=X=-g_b q'/(g_a q)$ and $y=Y=g_d/(g_c c^2)$. The table gives the left side $E$ of the second equation of (7) at $X,Y$, which is nonzero in each case.

| $e,f$ | $W$ | $V$ | $T$ | $X$ | $Y$ | $E$ |
| --- | --- | --- | --- | --- | --- | --- |
| $1,-1$ | $1$ | $i$ | $-i$ | $-i$ | $-1$ | $1$ |
| $1,1+i$ | $-i$ | $i$ | $-1$ | $1-i$ | $1+i$ | $1+i$ |
| $1,1-i$ | $i$ | $-i$ | $-1$ | $c$ | $d$ | $1-i$ |
| $-1,1+i$ | $-1$ | $-1$ | $-1$ | $c$ | $1-i$ | $1-i$ |
| $-1,1-i$ | $1$ | $1$ | $-1$ | $1-i$ | $c$ | $1+i$ |
| $1+i,1-i$ | $-i$ | $1$ | $i$ | $-1$ | $-1$ | $-1$ |

Thus $B_c=\rho B_a$. Squaring gives $\rho^2 q^2 x=P$. Taking the sum of the contractions on $c,d$ in (6) after dividing by $W,V$, and then applying (4) and the interpolation formulas, gives
$$
 c^2y/W-1/V=\rho A_0(a+Tb).
$$
Squaring and using (3), (7) and $(p+1)^2=-1$ yields
$$
 \left(\frac{c^2y}{W}-\frac1V\right)^2-
 \frac{c^2(y+1)^2(a+Tb)^2}{WVT}=0 .
 \tag{8}
$$

In rows two and three of the table (8) factors as $(1-i)(y-1)(y+i)=0$. In rows four and five it factors as $(-1-i)(y-1)(y-i)=0$. All these roots are forbidden.

In the first and last rows $WVT=1$. The second equation of (7) gives $(x+y)(xy+1)=0$. Let $F$ be $xy$ times the left side of the first equation of (7). Direct substitution gives

| $e,f$ | $F(-y,y)$ | $y F(-1/y,y)$ |
| --- | --- | --- |
| $1,-1$ | $y(y-1)(y+i)$ | $(1-y)(iy+1)$ |
| $1+i,1-i$ | $(1+i)y(y^2+1)$ | $(1+i)(y^2+1)$ |

Since $y\ne0$, again only forbidden values remain. This proves the proposition.

The [arithmetic check](../checks/edge_field.py) verifies the six table rows and the polynomial factorizations by interpolation at eight distinct nonzero field elements. The parameter being eliminated can range over the algebraic closure.
