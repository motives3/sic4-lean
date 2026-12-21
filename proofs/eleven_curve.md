# A curve bound for the eleven-pair parameters

**Proposition.** The locus of possible tuples $(e,k,a,r,p,j)$ in the eleven-pair case has dimension at most one.

We use the normalized parameters of [Eleven endpoint pairs](eleven-pairs.md), equations (7) and (8). All calculations are over an algebraic closure of $\mathbb F_3$. Recall that

$$
\begin{aligned}
 P&=1+\rho Z,& Q&=Z(\rho Z-1)-\rho^2,\\
 H&=PQ S^2+Z(P^2+Q) Sg^2+(\rho-1)ZQ g=0 .
\end{aligned}
$$

The normalized variables satisfy $S X N Z g P Q (g-1)(S-1)\rho(\rho-1)\ne0$. To clear denominators write

$$
\begin{aligned}
 D&=g-1,& T&=S-1,& x&=gS-1,&y&=gT,\\
 X&=x/D,& Y&=y/D,& \tau&=T/D,& N&=y/(DP),\\
 a_0&=T^3(1-\rho),& b_0&=SxD,& A&=a_0/b_0,& B&=y^2 ZP/(D^2Q).
\end{aligned}
$$

The symbols $D,T,x,y$ are local to this calculation. Let $E_1,E_2$ denote the two right sides of (7), in order. With $\theta=NA(N-Y+NA^3)$ as there, put

$$
 \Theta=(DP)^2 b_0^4,\qquad
 \Theta\theta=y^2 a_0\big((1-P)b_0^3+a_0^3\big).
$$

Define two polynomials by exact division,

$$
 C_1=\frac{D^6\Theta(D^2Q)^2 E_1}{g^2D^4T^6},\qquad
 C_2=\frac{D^3\Theta(D^2Q)^2 E_2}{g^2D T^5}.
$$

The divisors are nonzero on the parameter locus. The degrees of $C_1,C_2$ in $S$ are $16,17$. Form

$$
 U=\operatorname{Res}_S(C_1,H),\qquad V=\operatorname{Res}_S(C_2,H).
$$

A common solution of (7) and (8) projects to a common zero of $U,V$. The separate degrees in $(\rho,Z,g)$ are $(64,60,40)$ and $(67,63,41)$ respectively. The [exact calculation](../checks/eleven_curve.py) gives, up to a nonzero constant,

$$
                  \gcd(U,V)=gZQ(\rho-1)^4 .
$$

This gcd is computed over $\mathbb F_3$. Any additional common irreducible factor over its algebraic closure, normalized to be monic in a fixed monomial order, would give an additional factor over $\mathbb F_3$ by taking the product of its distinct Frobenius conjugates. Hence after inverting $gZQ(\rho-1)$ the two resultants have no common hypersurface component. Their common zero set in this open subset of three-space has dimension at most one.

After also inverting $P$, the equation $H=0$ divided by $PQ$ is monic of degree two in $S$. The corresponding map to $(\rho,Z,g)$ is finite. Thus taking the inverse image of the common zero set and restricting to the original parameter locus preserves the dimension bound. No assumption on the discriminant of this quadratic is needed.

Finally $K^2=S$ and $w^2=N/K$ leave finitely many choices for $K,w$. Recover $e=1-K$, $b=e+1$, $p=X/K$, $\ell=Aw/K$, $d=w/K$, $j=B/K^3$, $r=K(\ell+d)$, $k=1/(\ell eb)$ and $a=r^3-1/k-(p-1/K)w$. This proves the proposition. The resultant conditions are necessary and do not establish that the eleven-pair locus is nonempty.
