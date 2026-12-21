# A restriction on a pure critical quadrangle above two

Use $v(2)=1$ on an unramified dyadic field. Let $T$ be a sixteen-label scaled reciprocal Gram of rank four with diagonal $q$, $q^2=5$, and opposite off-diagonal products one. Write pole weights $w_{xy}=-v(T_{xy})$ after passing to a balanced diagonal gauge. Thus $w_{xy}=-w_{yx}$. The original weights before the gauge were integers. Cycle sums stay integral.

Assume that the maximum cycle mean $\rho>0$ is attained on a quadrangle and that the strict critical layer contains no triangle. The rank-four pivot argument and the divided second moment in [the four-class lemma](dyadic-slopes.md#the-four-class-lemma) give the following setting. There are four classes $A,B,C,D$ in cyclic order. Each has at least three members. Consecutive rectangles have weight $\rho$ and rank-one leading coefficients. All other steps, including those meeting labels outside the four classes, have strictly smaller weight.

**Proposition.** The value $\rho=1/4$ is impossible. At $\rho=3/4$ every internal block has rank one on reduction. More precisely, write $r_i$ and $v_i$ for the outgoing and incoming leading factors at a class, so that each forward rectangle has entries $r_i v_j$ on reduction after scaling. On each class the internal residue $H$ satisfies one of
$$
H_{ij}=r_i/r_j,\qquad H_{ij}=v_j/v_i.
$$
Furthermore, if the weights $w_{ac}$ with fixed $c\in C$ take both signs on $A$, then every $w_{bd}$ is $-1/2$. Consequently all four opposite directed rectangles have uniform weights except possibly a single opposite pair, where variation can occur at one end only. The argument applies independently of the size of the residue field.

These conclusions are necessary conditions. The [three-quarters argument](dyadic-quarters.md) uses them to exclude this slope.

## 1. The four weight profiles

It is convenient to work over a valued extension containing an element $\pi$ of valuation $1/4$, with $\pi^4=2$. All critical core weights belong to $\frac14\mathbb Z$ as follows by comparing gauged and original entries along paths in the core. For an entry of core weight $s$ write its leading coefficient as the residue of $\pi^{4s}T_{xy}$. The class indices are $0,1,2,3$ in the order $A,B,C,D$. A forward step has weight $\rho$. The weight between classes at distance $d$ is congruent to $d\rho$ modulo integers, by closing a path around the cycle. In particular opposite weights are half-integral when the denominator of $\rho$ is four. They must have absolute value strictly below $\rho$, which rules out $1/4$. For the rest of the proof take $\rho=3/4$. Internal weights are zero and opposite weights are $\pm1/2$.

Choose one representative $a_j$ per class. For any label $x$, put $z_j=w_{x a_j}$ and $g_j=z_{j+1}-z_j$ with indices modulo four. These differences are congruent to $\rho$ modulo integers. For a core label $x$ of class $j$, the profile starting at its own class is
$$
(z_j,z_{j+1},z_{j+2},z_{j+3})=(0,3/4,\pm1/2,-3/4).
$$
Hence $g_{j-1}=g_j=3/4$. Of the other two differences one is $-5/4$ and one is $-1/4$.

For an exterior label the spread $\max z_j-\min z_j$ is strictly less than $3/2$. The four residues modulo one are distinct, spaced in quarters. After subtracting the minimum, their values as an unordered set can only be
$$
\{0,1/4,1/2,3/4\}\quad\text{or}\quad\{0,1/2,3/4,5/4\}.
$$
Indeed $0,1/2,3/4$ are forced and $1/4$ may be replaced by $5/4$. In the first case exactly one $g_j$ equals $3/4$, and each other $g_j$ is $-1/4$. In the second case there is one $g_j=-5/4$, both $g_{j-1},g_{j+1}$ equal $3/4$, and $g_{j+2}=-1/4$. Write $S_j$ for the exterior labels of this second type with $g_j=-5/4$.

## 2. Supports of divided evaluations

For a path evaluation $Z_x=\lambda T_{i x}T_{x k}$ with $v(\lambda)\ge 3/4$ assume $Z$ is integral. The exact identities
$$
\sum_x Z_x=4q\lambda T_{ik},\qquad
\sum_x Z_x Z'_x=4\lambda\lambda'(T_{ik}T_{i'k'}+T_{ik'}T_{i'k})
$$
follow from the first two moments of the scaled Gram. In particular the first sum and every pairwise dot product have valuation at least two. The same holds for any integral linear combination of such path evaluations and its square sum. As $v(2)=1$, reducing *after* taking the quotient in
$$
e_2(Z)=\left((\sum_x Z_x)^2-\sum_xZ_x^2\right)/2
$$
gives zero. All these reduced vectors therefore have zero sum, have $e_2=0$, and are pairwise orthogonal. A nonzero such vector has weight at least three. At weight three its entries are distinct, since their monic root polynomial is $X^3+c$ with $c\ne0$ in characteristic two.

Use the following vectors, with brackets denoting reduction.
$$
L_j(x)=[\pi^3 T_{a_j x}T_{x a_{j+1}}],\qquad
R_j(x)=[\pi^5 T_{a_{j+1}x}T_{x a_j}],\qquad
W_j(x)=[\pi^6 T_{a_{j-1}x}T_{x a_{j+1}}].
$$
The profiles show that $L_j$ is supported exactly where $g_j=3/4$ and $R_j$ exactly where $g_j=-5/4$. The support of $W_j$ is the whole class $j$, and its entries there are a single nonzero multiple of $w_i=r_i v_i$.

Two properties follow.

* The supports of $L_{j-1}$ and $L_{j+1}$ intersect exactly in $S_j\cup S_{j+2}$. Orthogonality prohibits this union from having size one.
* Fix $a_2=c$ and put $P=\{i\in A:w_{ic}=1/2\}$ and $N=A\setminus P$. The supports of $R_1$ and $R_2$ on $A$ are $N$ and $P$ respectively. Since each is orthogonal to $W_0$, neither nonempty part can have just one label.

These observations hold for every choice of representatives, even though the arguments below only use a fixed quadruple.

## 3. A bordered identity on one class

By a unit gauge on $A$, take $r_i=1$ there. Then $v_i=w_i$. Write $u_i=1/w_i$, and normalize the internal block by $H'_{ij}=H_{ij}/w_j$. It satisfies
$$
H'_{ii}=u_i,\qquad H'_{ij}H'_{ji}=u_i u_j.
$$

For fixed representatives $b,c,d$ define $X_i$ to be the leading coefficient of $T_{ic}$ when $i\in P$ and zero otherwise. Let $Y_j$ be the leading coefficient of $T_{cj}$ on $N$ and zero otherwise. Suppose $Y_{bd}$ is the leading coefficient of $T_{bd}$ when $w_{bd}=1/2$, and zero otherwise. There are scalars $p_i,q_j'$ such that
$$
H'_{ij}=p_i+q'_j+\lambda X_i Y_j u_j,\qquad
\lambda=\frac{Y_{bd}}{r_b v_c r_c v_d}. \tag{1}
$$

To see this take two rows $i,i'$ of $A$ and two columns $j,j'$ of $A$ and append $b,c,d$ as both rows and columns. In the determinant the only terms reaching weight three have one of two forms.

* Four forward steps and one internal step in $A$.
* A step from $A$ to $b$, followed by $b$ to $d$ and $d$ to $A$, with the other row and column of $A$ connected through $c$ using two opposite steps of weight $1/2$.

Indeed with fewer than two forward steps the upper bound is below three. Three forward steps have total weight $9/4$, and the remaining weights are $0,\pm1/2$ or reverse consecutive. Two positive half steps would exceed three by a quarter, impossible since the row and column labels have matching class counts, so the total weight is integral. Four forward steps use each of the four rectangles once, leaving an internal step. Five forward steps are impossible by class counts. Scaling the determinant by $\pi^{12}$, reducing and factoring out $v_b r_d r_b v_c r_c v_d w_jw_{j'}$ gives
$$
 H'_{ij}+H'_{ij'}+H'_{i'j}+H'_{i'j'}
 =\lambda (X_i+X_{i'})(Y_j u_j+Y_{j'}u_{j'}).
$$
The signs are all positive in the residue field. Vanishing rectangular differences give (1).

## 4. If a bordered difference is nonzero

Suppose a rectangular difference of $H'$ is nonzero. Equation (1) then requires $w_{bd}=1/2$ for all $b,d$ and both $N,P$ nonempty for the fixed $c$. They have sizes at least two. The positive $B$ to $D$ direction gives the *full* supports
$$
\operatorname{supp}R_1=N\sqcup S_1,\qquad
\operatorname{supp}R_2=P\sqcup S_2.
$$
Indeed a path from $c$ to $b$ through $D$ would use the negative $D$ to $B$ direction, and a path from $d$ to $c$ through $B$ also uses this direction.

A side of size two needs at least one exterior label in its corresponding $S_j$. This uses at least two exterior labels by the first support property in Section 2. If both sides have size two, the two parity groups of $S_j$ use at least four exterior labels, impossible because at most $16-4-9=3$ remain. If one side has size two and the other at least four, at most one exterior label is available. If the sides have sizes two and three, exactly two exterior labels are needed and none can belong to the parity group associated with the three. If both sides have size at least three, one must have size three and no $S_j$ can be nonempty since at most one exterior label remains.

Thus one side always has size three and its corresponding $R$ has support *only* on that side. By transposing the matrix and reversing the order of the four classes if necessary, let this be $N$. The new $B$ to $D$ direction is still positive, and $P,N$ interchange in this operation. The nonzero bordered difference property is preserved: the normalized internal block transposes, and normalizing the new outgoing factors by a unit gauge preserves the normalized block.

Write $\alpha_n=Y_n$ for $n\in N$ and $\beta_p=w_p X_p$ for $p\in P$. These are the nonzero entries of $R_1$ and the core part of $R_2$ up to scalar factors. Thus
$$
 \sum_N\alpha_n=e_2(\alpha)=0,\qquad
 \sum_N w_n\alpha_n=0.
$$
The three distinct $\alpha_n$ have sum zero and square sum zero, so their orthogonal plane is spanned by $1$ and $\alpha$. Hence $w_n=a+b\alpha_n$ on $N$.

## 5. The reciprocal identity

Use the notation of (1). For $n,n'\in N$, reciprocity gives
$$
(p_n+p_{n'})(q'_n+q'_{n'})=0.
$$
Therefore all $p_n$ are constant or all $q'_n$ are constant. If two $p_n$ differ their $q'_n$ agree, and every third point has to share that $q'$ with one of them.

For $i\in P,n\in N$, reciprocity now gives
$$
 (p_i+p_n)(q'_i+q'_n)=\lambda X_i\alpha_n u_n H'_{ni}\ne0.
$$
In particular all cross differences of both kinds are nonzero.

Suppose first $q'_n=Q$ for all $n\in N$. Fix $i\in P$ and write $s=Q+q'_i$, $t=p_i+Q$. Then $s\ne0$. Using $H'_{ni}=u_n+s$ and $H'_{in}=t+\lambda X_i\alpha_n u_n$ yields
$$
 (1+s w_n)(t w_n+\lambda X_i\alpha_n)=u_i w_n.
$$
Substitute $w_n=a+b\alpha_n$. A polynomial of degree at most two vanishes at three distinct values, so this is an identity in the indeterminate $\alpha$. For $b=0$ the linear coefficient is nonzero since $1+s w_n\ne0$. For $b\ne0$ evaluate at the point giving $w=1/s$. The left side is zero and the right side is nonzero. Thus this case is impossible.

We must have $p_n=P_0$ on $N$. Set $h_i=P_0+q'_i$ and $t_i=p_i+P_0$ for $i\in P$. Both are nonzero by $H'_{ni}\ne0$ and the cross differences. Now $u_i=h_i+t_i$ and
$$
 h_i(t_i w_n+1+\lambda X_i\alpha_n)=u_i,\qquad
 w_n=h_i^{-1}+\frac{\lambda X_i}{t_i}\alpha_n.
$$
The affine functions representing the same three values have identical coefficients. Thus $h_i$ is constant, say $h$, $a=1/h\ne0$, and $b=\lambda X_i/t_i\ne0$. Rearranging the second identity also gives
$$
 w_i=a+\frac{\lambda}{b h}\beta_i\qquad(i\in P).
$$

On the side $N$ one has $\sum_N w_n=a$ and $e_2(w|_N)=a^2$. The entire class has $\sum_A w=e_2(w|_A)=0$ by $W_0$. Consequently
$$
 \sum_P w_i=a,\qquad e_2(w|_P)=0.
$$
If $|P|=2$, the second equality contradicts the nonzero entries. If $|P|=3$ or $4$, then all $S_j$ are empty as shown above, so $\sum_P\beta=e_2(\beta)=0$. For $|P|=3$ this gives $e_2(w|_P)=a^2\ne0$, and for $|P|=4$ it gives $\sum_Pw_i=0$. All cases are impossible.

## 6. Consequences

The normalized internal block has all rectangular differences zero. Applying the same reciprocity identity to $H'_{ij}=p_i+q'_j$ forces $p$ or $q'$ constant on the entire class. This gives one of the two rank-one residue forms after undoing the gauge.

If one column of the $A$ to $C$ weights takes both signs, then $X$ and $(Y_j u_j)_j$ are both nonconstant. By the displayed rectangular difference equation every $w_{bd}$ must be negative. Similarly one varying row would force all $w_{db}$ to be negative by applying the result with $C$ as the first class. Both types of variation cannot coexist. The same argument applies after a cyclic shift. This proves the proposition.
