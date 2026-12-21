# Two quartets among six edge levels in characteristic three

Work over the algebraic closure of $\mathbb F_3$. Let $G$ have size 16, rank four, diagonal one, and $G_{ij}G_{ji}=-1$ off the diagonal. Choose any two anchors $h,k$.

**Proposition.** If the fourteen exterior triangle products at $h,k$ take exactly six values, their multiplicities in decreasing order must be
$$
 (4,2,2,2,2,2)\quad\text{or}\quad (3,3,2,2,2,2).
$$
The [five-double factorization](five-doubles.md) excludes the first of these. The [seven-product theorem](seven-products.md) excludes the remaining profile $(3,3,2,2,2,2)$.

## Residual notation and the scalar sieve

Use [two-anchor coordinates](two-anchor-recovery.md), Sections 1–2. The levels $l=\lambda_i$ are the negatives of the triangle products. Put $r_i=(u_i,w_i)$, $Q(r_i)=u_iw_i^\mathsf T$, $H$ its polar form, $F(u,w)=(u,-w)$ and $K(v,v')=H(Fv,v')$. Write
$$
 q_l=l^2-l-1,\qquad A(l,m)=1+l+m-lm .
$$
Thus $Q(r_i)=q_l$ and, for $i\ne j$ on levels $l,m$ respectively,
$$
 (A(l,m)+u_iw_j^\mathsf T)(A(l,m)+u_jw_i^\mathsf T)=-lm,
 \qquad K(r_i,r_j)^2=(A(l,m)-H(r_i,r_j))^2+lm.             \tag{1}
$$
Within any one level every three $u_i$ are affinely independent, and so are every three $w_i$, by triple independence of the full factors.

The [edge-level argument](edge-levels.md) bounds multiplicities by four and excludes the positive/negative counts $(3,1),(2,0),(2,3),(1,2)$ using just the scalar moments. A positive means size one or four, a negative size two, and a triple has weight zero. The explicit partition list below makes the sieve precise.

| Multiplicities | Positive, negative | Result |
| --- | --- | --- |
| 443111 | 5,0 | Section 1 |
| 442211 | 4,2 | Sections 2–3 |
| 433211 | 3,1 | scalar sieve |
| 333311 | 2,0 | scalar sieve |
| 432221 | 2,3 | scalar sieve |
| 333221 | 1,2 | scalar sieve |
| 422222 | 1,5 | [factorization](five-doubles.md) |
| 332222 | 0,4 | [half-differences](seven-products.md) |

Write $P(X)=\prod_l(X-l)$ over the six distinct levels, $s_l=\sum_{\lambda_i=l}r_i$, $C_l v=\sum_{\lambda_i=l}H(v,r_i)r_i$. The four one-factor identities $\sum l^j s_l=0$ for $-2\le j\le1$ give
$$
 s_l=\frac{l^2}{P'(l)}(v_0+l v_1),\qquad
 T=\langle v_0,v_1\rangle=\langle s_l:l\rangle,\qquad N=T^\perp .
 \tag{2}
$$
Indeed the two indicated scalar coefficient lists span the kernel by interpolation and Vandermonde rank. Here and below orthogonality in the residual four-space refers to $H$. The two-factor identities give $\sum_l l^{-j}C_l=\epsilon_j I$ for $j=0,1,2$ with $\epsilon=(-1,1,1)$. In particular
$$
 \sum_l(1-a/l)(1-b/l)C_l=-A(a,b)I.                        \tag{3}
$$
On $N$ each singleton term vanishes. At a double $d$ write $r_i=M_d\pm D_d$ so $M_d=-s_d\in T$, $H(M_d,D_d)=0$. Then $C_d v=-H(v,D_d)D_d$ for $v\in N$.

## 1. Two quartets, a triple and three singletons

Call the quartets $a,b$, the triple $r$, and the singletons $x,y,z$. By the scalar moments the five positive levels are the roots of
$$
 P_5(X)=X^3(X-1)^2-c(X+1)^2,\quad c\ne0,
 \qquad (x^2/P_5'(x))^2=x/c
$$
and likewise for all five roots. None equals $0,\pm1$.

If $A(a,b)\ne0$, (3) on $N$ says $C_r$ acts there by a nonzero scalar. The map $v\mapsto(H(v,r_i))_{\lambda_i=r}$ on $N$ is injective into the sum-zero plane, hence bijective since $\dim N\ge2$. The constant vector of ones lies in that plane in characteristic three. Thus $s_r=C_r v$ for some $v\in N$ and belongs to $N$. Also $s_r\ne0$ by affine independence on the triple. By (2), $v_0+r v_1$ is in the radical of $T$, so $Q(v_0+l v_1)=(l-r)^2 Q(v_1)$. Since $P=(X-r)P_5$, each singleton satisfies $q_x=xQ(v_1)/c$. A monic quadratic cannot vanish at three distinct points.

Now $A(a,b)=0$, so $b=(a+1)/(a-1)$ and $a^3/b^2=c=b^3/a^2$. The relation $a^5=b^5$ factors using
$$
 (a+1)^5-a^5(a-1)^5=-(a^2+a-1)(a^4+a^3-a+1)(a^4-a^3+a+1).
$$
The quadratic is the excluded case $a=b$. The eight remaining roots are in $\mathbb F_{81}$, with ordered pairs in one orbit under Frobenius and swapping the quartets. The exact check below exhibits eight such distinct pairs, so this reduction places no field restriction on $G$.

For $i=x,y,z$ put $k_i=(i-a)(i-b)(i-r)/i^2$ and $f_i=k_i^2q_i$. Equation (2) gives $\sum k_i r_i=0$ by interpolation on these three points. Consequently the three-by-three matrix $L_{ij}=k_i k_j u_i w_j^\mathsf T$ has zero row and column sums and diagonal $f_i$. For distinct $i,j,t$ in this triple, $L_{ij}+L_{ji}=f_t-f_i-f_j$, and the three cyclic skew differences are equal. Their squares, by (1), are
$$
 E_{ij}(r)=(A(i,j)k_i k_j+f_i+f_j-f_t)^2+ij(k_i k_j)^2 .
$$
These are polynomials of degree at most four in the unrestricted triple level $r$. The two differences $E_{xy}-E_{yz}$ and $E_{yz}-E_{zx}$ have gcd one. The accompanying [exact check](../checks/six_levels.py) verifies this over $\mathbb F_{81^3}$, where the three singleton roots split. Permuting these roots leaves the condition unchanged. The gcd excludes all $r$ in the algebraic closure.

## 2. Two quartets, two doubles and two singletons, with $A(a,b)=0$

Denote the quartets by $a,b$, the doubles by $d,e$, and the singletons by $x,y$. The block $(u_i w_j^\mathsf T)_{i\in a,j\in b}$ and its entrywise reciprocal have rank two by affine independence and (1). Thus one of the lists $(u_i)_{i\in a},(w_j)_{j\in b}$ has at most two directions. Otherwise choose three different directions on each side. The reciprocal three-by-three determinant is nonzero by the Cauchy determinant identity, after coordinates putting the two lists in the forms $(1,t_i)$ and $(s_j,1)$ up to scale. By interchanging quartets and, if necessary, switching $u,w$ as in the two-anchor coordinates, take $u$ on $a$ to have two directions, each twice.

In paired bases take $u_1=e_1,u_2=t e_1,u_3=e_2,u_4=s e_2$, with $s,t\ne0,1$. Equation (1) against $b$ and the spanning property of its $u$-rows give $w_2=w_1/t,w_4=w_3/s$. Put $B=u_1w_3^\mathsf T$, $C=u_3w_1^\mathsf T$, and $A=A(a,a)=a-q_a$. The within-direction pair forces $Aq_a\ne0$ since otherwise the product would equal $a^2$. The cross-direction pairs give
$$
 (A+B h)(A+C/h)=-a^2,\qquad h\in\{1,t,1/s,t/s\}.
$$
Three different $h$ would give $B=C=0$ by the degree-two equation after clearing denominators. In that case $w_1=q_a e_1,w_3=q_a e_2$, and each coordinate product $u_{j,\nu}w_{j,\nu}$ on $b$ equals $-ab/q_a$ by (1). Thus $q_a q_b=ab$. But $p_l=q_l/l$ satisfies $p_b=-p_a/(1+p_a)$ when $b=(a+1)/(a-1)$, so $p_a p_b=1$ implies $(p_a-1)^2=0$, contrary to $A\ne0$.

Hence $t=s=-1$: the set contains $1,t$, so $1/s=t$ and $t^2=1$. Now $s_a=0$, and $(A-q_a)^2=-a^2$ gives $(a^2+1)^2=0$, hence $b=-a$. Put $S=x+y$, $p=xy$. The four scalar moments become
$$
 d+e=S+1,\quad de=p+S+1,\quad
 (d+e)/(de)=S/p-1,\quad 1/(de)=(p+1-S)/p .
$$
After clearing denominators these imply $(p-1)(S+1)=0$ and $p^2+p-S^2+1=0$. If $p=1$ then $S=0$ and the singletons duplicate $a,b$. Thus $S=-1,p=-1$ and $\{d,e\}=\{1,-1\}$. Order the singletons as $x=1+a,y=1-a$. Because $s_a=0$, (2) gives $r_y=t' r_x$ with
$$
 t'=-\frac{y^2(x-b)(x^2-1)}{x^2(y-b)(y^2-1)}=\frac{-a}{1+a}.
$$
But $(1+a)^2((A(x,y)+t'q_x)^2+xy)=1+a\ne0$, contradicting (1).

## 3. The same multiplicities with $A(a,b)\ne0$

On $N$ only the two double terms survive in (3). Therefore $N=\langle D_d,D_e\rangle$ has dimension two. Applying (3) to each basis vector shows
$$
 H(D_d,D_e)=0,\quad
 B_d:=Q(D_d)=-\frac{d^2 A(a,b)}{(d-a)(d-b)}\ne0
 \tag{4}
$$
and similarly for $B_e$. Both $N,T$ are nondegenerate. For a quartet or singleton put $M_l=s_l$, its mean, and keep $M_d=-s_d,M_e=-s_e$. Every two means are independent by (2). For $\{\ell,\ell'\}=\{a,b\}$, applying (3) with roots $\ell',d$ to $D_d$ gives
$$
 (1-\ell'/\ell)(1-d/\ell) C_\ell D_d=-A(\ell',d) D_d,
 \tag{5}
$$
since $C_eD_d=0$. The analogous formula holds for $D_e$. In particular the two coordinate lists of the $N$ components on a quartet, taken along $D_d,D_e$, are orthogonal to each other, to constants and to the coordinates of the $T$ components there (ordinary list dot product).

The internal double equation (1) reads
$$
 K(M_d,D_d)^2=(d+B_d)^2+d^2.                                 \tag{6}
$$
For use below, equality of the right side with $-B_d Q(M_d)$ is equivalent to
$$
 B_d(d^2+d-1)=d^2
 \quad\Longleftrightarrow\quad A(a,d)A(b,d)=0 .               \tag{7}
$$
Indeed $Q(M_d)=q_d-B_d$, and the second equivalence follows from (4) and
$(d-a)(d-b)+A(a,b)(d^2+d-1)=-A(a,d)A(b,d)$.
Whenever (7) holds, $Q(M_d)=(d^2+1)^2/(d^2+d-1)$.

### 3.1. The restriction of $K$ to $T$ is nonzero

For a singleton $x$ and a double $d$, the two opposite-product equations (1) have the same right side in their skew-square form since $H(r_x,D_d)=0$. Subtracting gives $K(r_x,M_d)K(r_x,D_d)=0$. The first factor is nonzero by independence of the means. Using both singletons and both doubles gives $K(T,N)=0$, so $T,N$ are $F$-stable. Since each plane is nondegenerate and the two eigenspaces of $F$ are totally isotropic, paired bases realize $T$ as the first $u,w$ coordinate pair and $N$ as the second.

At least one quartet has both eigenvalues in (5) nonzero. Indeed if $A(a,d)=0$ then (6) has left side zero, so (7) gives $Q(M_d)=0$, $d^2=-1$ and $a=-d$. The same implication holds for all four possible incidences, and no second one is possible with distinct levels (the two square roots of $-1$ have been used).

Choose such a quartet. The two $N$-coordinate lists there span a nondegenerate two-space by (5), orthogonal to the nonisotropic constant list. Hence the centered first coordinates of $u,w$ are both multiples of one nonconstant list $\theta$ with sum zero. Both multiples are nonzero by affine independence on triples. Write $u=(u_1,u_2)$, $w=(w_1,w_2)$ as lists. The mixed cubic frame sums of $u_1^2 w_2$ and $u_2 w_1^2$ vanish for weights $l^{-1},l^{-2}$. The singletons and doubles contribute zero separately, so the two sums vanish separately on each quartet by the invertible two-by-two weight matrix. Thus $\theta^2$ is orthogonal to $u_2,w_2$ on the chosen quartet, hence belongs to $\langle1,\theta\rangle$. The list $\theta$ takes just two values, each twice by triple independence. Since $u_2,w_2$ are orthogonal to $1,\theta$, their sums vanish on each of the two pairs.

Consequently conjugation by $D=\operatorname{diag}(1,1,1,-1)$ permutes the dyads $P_i=y_i x_i$ on the two anchors, the two singletons, both doubles and the chosen quartet. By [nine-common rigidity](nine-common.md) this conjugation permutes all sixteen dyads. The negative eigenspace on matrices has dimension six, so there are six transpositions on the dyad basis. The four fixed dyads are those at the anchors and singletons, and their last diagonal entries vanish. On every moved dyad put $\beta_i=(P_i)_{44}$. Then
$$
 -1=\operatorname{tr}(P_i D P_i D)=(1-2\beta_i)^2 ,
$$
so $\beta_i=-1\pm\sqrt{-1}$. The sum of twelve such terms belongs to $\mathbb F_3\sqrt{-1}$, contradicting $\sum P_i=I$.

### 3.2. The restriction of $K$ to $T$ is zero

Here $F$ exchanges $T,N$. The projection from $T$ to either $u$ or $w$ is invertible: a vector in its kernel would be a simultaneous member of $T$ and $FT=N$. Hence $T$ is the graph of an invertible symmetric matrix by $K|_T=0$. Over the algebraic closure, paired bases give $T=\{(t,t)\}$ and $N=\{(n,-n)\}$. An orthogonal basis change puts $D_d,D_e$ on the first and second axes of $N$ by (4).

The four equations between the doubles have constant $H$, while $K$ on $N$ also vanishes. Hence $K(M_d,D_e)K(D_d,M_e)=0$. Interchange $d,e$ if necessary to write $M_d=(m e_1,m e_1)$ and $D_d=(n e_1,-n e_1)$ with $mn\ne0$. Then $K(M_d,D_d)^2=-Q(M_d)B_d$, and (7) applies. Take $A(a,d)=0$, so $A(b,d)\ne0$.

For a row on $b$ write $r_i=(t+v,t-v)$ and use (1) against the two signs at $d$. Subtraction gives $A(b,d)n v_1=0$ and substitution yields
$$
 v_1=0,\qquad q_d t_1^2-A(b,d)m t_1+A(b,d)^2+bd=0 .
$$
The linear coefficient is nonzero. The common first coordinates $u_1=w_1=t_1$ therefore take two values, each twice by affine independence.

Write $M_e=(g,k;g,k)$ and $D_e=(0,n';0,-n')$, where $kn'\ne0$ by independence of the means and (4). On a pair with common $t_1$, put $C=A(b,e)+gt_1$. Equation (1) against the two signs at $e$ gives
$$
 C^2+2C(kt_2\mp n'v_2)+(k^2-(n')^2)(t_2^2-v_2^2)=-be .
$$
The last product is constant on the pair, since $t_2^2-v_2^2=q_b-t_1^2$. If some $v_2\ne0$, subtract the two signs to get $C=0$. Otherwise the two $t_2$ values are distinct by independence of the original rows, and subtracting the two rows gives the same conclusion. Both values of $t_1$ therefore give $C=0$, so $g=A(b,e)=0$. The residual coordinates of the doubles at $d,e$ now lie on separate axes. In particular
$$
 A(a,d)=A(b,e)=0,\qquad A(d,e)^2=-de.
 \tag{8}
$$

### 3.3. The scalar obstruction

Write $p=ab$, $s=a+b$, $h=p-1$, $S=x+y$, $P=xy$. By (8) we have $d=(a+1)/(a-1)$ and $e=(b+1)/(b-1)$. Clearing denominators in the last equation of (8) yields
$$
 (s-h)^2+(p+1)^2-s^2=0,\qquad hs=1+p^2 .
$$
In particular $h\ne0$ and $h(p+1-s)=1$. This gives $d+e=-h^2$, $de=-p^2$. The moments of degrees one and two give
$$
 S=-h^2-1-s,\qquad P=-p^2+h^2+1-p-sS.
$$
Hence $hS=F(p)$ and $h^2P=B(p)$, where
$$
 F(p)=1-p^3-p^2-p,\qquad B(p)=p^5+p^4-p^3-p^2+1.
$$
Replacing every level $l$ by $-1/l$ preserves the four scalar moments and (8), since $A(-1/l,-1/m)=-A(l,m)/(lm)$. In the equation for $hS$, this sends $p$ to $1/p$ and $S$ to $-S/P$, so $P(p^3-p^2-p-1)=p^2 h S$. We obtain
$$
 0=(p^3-p^2-p-1)B(p)-p^2h^2F(p)
  =C(p):=p^8+p^7-p^6+p^5-p^4-p^2-p-1 .
$$
By the same substitution $C^*(p)=p^8C(1/p)$ must vanish. This contradicts the identity in characteristic three
$$
 (p^7+p^5+p^4-p^2+p) C(p)
 +(p^7-p^5+p^4+p^3+p^2+1) C^*(p)=1 .
$$

## Verification

[Lean](../lean/Sic4/SixLevels.lean) checks the two-sign cancellation, the reduction from the displayed moment equations to $C$, the reciprocal identity and the final Bézout certificate. The geometric steps are written proofs. For the finite-field check in Section 1 run `python -B checks/six_levels.py` from the repository root with NumPy installed.
