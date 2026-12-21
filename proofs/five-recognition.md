# A five-ray criterion for unique completion

Let $S$ be a SIC in $\mathbb C^4$, with unit representatives and squared overlap $1/5$. Select five rays $B$, write $A_i=5P_i-I$ for their measurements, and let $X$ be the eleven remaining representatives. Thus $x^*A_i x=0$ on $X$. Choose a nonzero column $z$ and a nonzero row $w$ satisfying

$$
 wz=0,\qquad wA_i z=0\quad (i\in B).
$$

The row $w$ is a separate variable. To find a candidate, take $z$ orthogonal to three of the rays and take $w$ annihilating the last two and $z$.

For four complex matrices $N_j$ of size four write $N(u)=\sum_j u_jN_j$, $d_x=(x^*N_jx)_j$ as a row, and $f_N(x)=d_x x$. Define the bordered derivative

$$
 J_N(x)=\det\begin{pmatrix}
 x^*A_1 & (A_1x)^t\\
 \vdots & \vdots\\
 x^*A_5 & (A_5x)^t\\
 x^*N(x)+d_x & (N(x)x)^t\\
 x^* & 0\\
 0 & x^t
 \end{pmatrix}.
$$

Here $t$ is ordinary transpose. Differentiating $f_N$ in the column variables with the conjugate row fixed contributes the extra $d_x$.

**Test.** For a linear form $\ell$ consider the following linear map on 68 complex coordinates.

$$
 (N,\ell)\longmapsto
 \left(
 (f_N(x))_{x\in X},\
 (J_N(x)-\ell x)_{x\in X},\
 wN(z)z,\ \ell z
 \right).
$$

Rank 24 suffices. The exact [surjectivity hypothesis](../lean/Sic4/FiveSurjection.lean) only asks that every output $(0,y,0,b)$ be attained.

**Theorem.** If the test holds, every SIC containing $B$ has at least seven rays in common with $S$. If any four columns of $S$ are independent, $B$ determines $S$ as an unordered set of rays. In this case fix $a\in B$. Then $S$ is standard precisely when one injection $\tau$ of $B$ into its sixteen labels gives

$$
 T(a,i,j)=\overline{T(\tau a,\tau i,\tau j)}
 \qquad(i<j,\ i,j\in B\setminus\{a\})
$$

for the six marked triple products $T(a,i,j)=\operatorname{tr}(P_aP_iP_j)$.

The last two assertions follow from [seven-ray uniqueness and Gram alignment](six-recognition.md). The [Lean statements](../lean/Sic4/FiveRecognition.lean) separate the first assertion from four-column independence. By the [classification](unrestricted.md) one can choose unitary coordinates and phases in which the configuration equals the reference array. The [minor below](#a-reproducible-minor) then gives a passing five-set. Restricting an antiunitary symmetry to those five labels supplies the simultaneous match.

## Why eight cubics suffice

Inside $\mathbb C^{12}$ quotient by all vectors $((Lx)_{x\in X},-Lz)$ as $L$ runs through linear forms. This leaves dimension at least eight. Choose eight independent classes and use the test to realize representatives $(y,b)$. The resulting [eight pencils](../lean/Sic4/FiveSurjectionProof.lean) vanish in the sense $f_N(X)=0$, $wN(z)z=0$. Their vectors $((J_N(x))_{x\in X},0)$ give the same eight classes. Hence no nontrivial combination can have $J_N(x)=Lx$ on $X$ with $Lz=0$.

Suppose a second SIC shares exactly $5+e$ rays with $S$, where $e=0$ or $1$. Delete all common rays. Denote the two lists by $X',Y$, each of size $11-e$, and the difference of their sums by $\Delta$. The SIC second moment gives $\Delta$ zero on bidegree $(2,2)$. In particular

$$
 \sum_{y\in Y} f_N(y)y^*u=0
$$

for all $u$ and each of the eight pencils. The four constraints are independent. Indeed, if a unit $u$ were orthogonal to $Y$, its sixteen squared overlaps in the second SIC would be supported on at most six labels. Their sum is $4$ and their sum of squares is $8/5$, contradicting Cauchy–Schwarz. This is the [residual span argument](../lean/Sic4/FiveRank.lean).

Thus the evaluations on $Y$ have rank at most $7-e$. When $e=1$ impose the [one extra equation](../lean/Sic4/FiveExtraRank.lean) $J_N(p)=0$ at the extra common representative $p\in X$. In either case a nontrivial combination vanishes on $Y$ and satisfies all imposed equations. It remains to produce the forbidden linear form $L$.

## A linear form from the two lists

For a fixed matrix $M$ use the determinant $H_M(x,u;a)$ with first five rows $(x^*A_i,(A_i u)^t)$, sixth row $(x^*M,(Mu)^t)$ and final rows $(a,0),(0,x^t)$. Define

$$
 D_M(a,b,c;u)=\Delta_x (bx)(cx)H_M(x,u;a).
$$

The first six rows kill $(u,-\bar x)$. The [border exchange identity](../lean/Sic4/SixCompare.lean) gives

$$
 (au)D_M(b,c,d;u)=(bu)D_M(a,c,d;u).
$$

Indeed the exchanged determinant has both border rows supported on the left. Its two remaining left columns contribute two factors of $\bar x$. After multiplication by $(cx)(dx)$ the second moment cancels the difference. This works for each $M$, even if $x^*Mx$ is nonzero.

Write $e_j$ for coordinate rows. Consider the [quartic](../lean/Sic4/FiveQuartic.lean)

$$
 F(a,b,c;u)=(au)\sum_j D_{N_j}(b,e_j,c;u)
           =(au)\Delta_x(cx)H_{N(x)}(x,u;b).
$$

The exchange identity gives symmetry in $a,b$. Since $f_N$ vanishes on both lists, the first six rows in the last expression annihilate $(x,0)$. Exchanging the row $b$ with $c$ gives symmetry in $b,c$.

Consequently $F(a,a,a;u)=(au)^3 L(u)$, where for $u\ne0$ we can use any row with $au=1$ to define $L(u)$. Indeed each argument scales with its evaluation at $u$ by symmetry and the first factor of $F$. Put $L(0)=0$. Homogeneity gives $L(tu)=tL(u)$. To see additivity for independent $u,v$, choose dual rows $a,b$ with $au=bv=1$ and $av=bu=0$. Then

$$
 F(b,b,b;u+tv)=t^3 F(a,a,a;u+tv).
$$

The left side has degree at most four, with leading degree-four coefficient $L(v)$. Hence the last factor on the right equals $L(u)+tL(v)$. This proves [linearity](../lean/Sic4/FiveLinear.lean).

## Evaluating the linear form

In $H_{N(u)}(x,u;a)$ replace the sixth row by

$$
 (ax)\big(x^*N(u),(N(u)u)^t\big)+(au)(d_x,0).
$$

Call the result $C(x,u;a)$. The [row correction](../lean/Sic4/FiveCorrection.lean) gives

$$
 F(a,a,a;u)=\Delta_x (ax) C(x,u;a).
$$

To check it, write $K_j$ for the determinant with sixth row $(e_j,0)$. Applying row exchange to the first five rows and $(x,0)$ gives

$$
 (x^*N_j x) K_j
   = x_j H_{N_j}(x,u;a)-(ax)H_{N_j}(x,u;e_j).
$$

After expansion the terms $u_j D_{N_j}(a,a,a;u)$ cancel against $(au)D_{N_j}(e_j,a,a;u)$, leaving $F$.

Take $au=1$ and a nonzero row $v$ with $v A_i u=vN(u)u=0$ for all five measurements. Set $h=vx$. The corrected matrix has the [kernel vector](../lean/Sic4/FiveKernel.lean)

$$
 \left(h((ax)u-x),\ (ax)(v^t-h\bar x)\right).
$$

The first five rows vanish by the two measurement equations. In the sixth, $d_x x=0$ and $d_x u=x^*N(u)x$ cancel the remaining terms. The two border rows vanish since $x^*x=1$ and $au=1$.

If $ax=0$ the summand already vanishes. Otherwise the vector is nonzero unless $u$ is parallel to $x$ and $v=h x^*$. At a physical point take $v=a=u^*$. Only the same ray can contribute. On $X'$ its contribution is $J_N(u)$, while at a removed common point the sum is zero. At $u=z,v=w$ the exception is impossible since $wz=0$ and $w\ne0$. Thus $Lz=0$.

We have proved $Lx=J_N(x)$ on $X'$ and, by the extra equation when needed, also at $p$. This contradicts independence in the quotient and proves the [five-to-seven implication](../lean/Sic4/FiveCompare.lean).

## A reproducible minor

The [reference array](../lean/Sic4/Example.lean) passes the test on labels $0,1,2,3,4$. For a $3\times4$ matrix use the null column of alternating maximal minors, beginning with a positive sign. Use the rows $v_0^*,v_1^*,v_2^*$ to construct $z$, then the rows $v_3^t,v_4^t,z^t$ to construct $w^t$. These complex formulas give the boundary equations by expansion of a determinant with a repeated row.

Run `python -I -B checks/five_jet.py` from the repository root. The [checker](../checks/five_jet.py) reduces the formulas with

$$
 \sqrt5\mapsto11,\quad \sqrt{2+\sqrt5}\mapsto10,\quad
 \sqrt{5+\sqrt5}\mapsto4,\quad i\mapsto12\pmod {29}.
$$

Over $\mathbb Q(\sqrt5)$ the two real radicands and their ratio have nonsquare norms $-1,20,-1/20$, so their square classes are independent. The resulting real field excludes $i$. The displayed roots therefore define a reduction on the ring generated by these numbers and the inverse of the normalizer. Conjugate the complex coefficients before reducing.

Use the output order displayed above and list $X$ in increasing label order. Number the entries of $N_j$ by $16j+4r+c$ starting at zero, then use columns 64 through 67 for $\ell$. On columns $0$ through $10$, $17,18,19,21,22,23,26,34,35$ and $64$ through $67$, the determinant is $20$ modulo $29$. Both boundary vectors also have nonzero reductions. This proves nonvanishing over $\mathbb C$. The minor is checked by separate exact arithmetic. Lean proves the implications from the test.
