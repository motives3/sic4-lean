# Odd coefficients exclude both remaining power-chain cases

Use the notation of [the intersection test](intersection-test.md), under the same hypotheses $\lambda^\sigma=\lambda$ and $\dim(Q\cap Q^\sigma)\ge2$, with $\sigma$ the 81st power. We prove that if $L=\operatorname{im}(P^\sigma-P)$ contains no nonzero $D$-invariant subspace then $G^\sigma=G$. By the intersection test it remains to exclude $r=4$ and $r=6$, with the stated support restrictions. Put $M=P^\sigma-P$.

## 1. Odd coefficients

For any quadratic polynomial $Z(X)=1+bX+cX^2$ put $T=Z(D)$. The weighted moments give $PTP=(1+c)P$ and $P^\sigma T P^\sigma=(1+c)P^\sigma$. Thus for $c\ne-1$, $MT$ is a scalar times the difference of two projections of rank four. Its characteristic polynomial is even. Indeed factor these projections as $XY$ and $UV$ with $YX=VU=I_4$. The nontrivial determinant reduces by the product identity to that of
$$
 \begin{pmatrix}(t-1)I&-YU\\ VX&(t+1)I\end{pmatrix},
$$
which equals $\det((t^2-1)I+VX YU)$, with the additional factor $t^6$ for the original size. The assertion follows identically in $b,c$ since the algebraic closure is infinite.

Write $\mathcal D$ for the distinct values of $d_i=D_{ii}$ on the support of $L$, and put $\gamma_d=\sum_{i:d_i=d}v_i^2$ using the chain generator $v$. Each nonzero principal minor of $M$ uses at most one label at each level, by $M_{ij}=v_i v_j K(d_i,d_j)$. Thus for $j=3,5$ we have polynomial identities
$$
 \sum_{\substack{U\subseteq\mathcal D\\ |U|=j}}
   \det K[U,U] \prod_{d\in U}\gamma_d Z(d)=0 ,
 \tag{1}
$$
where $K[U,U]$ is the evaluation matrix. The homogeneous version with arbitrary constant coefficient follows by scaling.

## 2. Rank six

Here $\mathcal D$ consists of five pairs $\{x,-1/x\}$ and all ten values are finite, nonzero and different from the fixed points. Recall
$$
 (1+XY)K(X,Y)=p(X)q(Y)+p(Y)q(X).
$$
The product $pq$ has the ten supported roots and the two fixed roots, all simple. The polynomials $p,q$ have degree six and disjoint roots. Each root set is stable under $x\mapsto-1/x$, so one set contains both fixed points and two of the five pairs. The other contains the three remaining pairs. Up to overall scale we can take both polynomials monic. This gives ten choices. At a complementary pair $d,e$ the value of $K(d,e)$ is obtained by differentiating the displayed identity with respect to the second variable and dividing by $d$.

The ten sums $w_d=\sum_{i:d_i=d}v_i$ do not all vanish. The interpolation conditions in the intersection test annihilate powers zero through eight against $w_d/(d-1)$. Consequently, after a common rescaling,
$$
 w_d=\frac{d-1}{\prod_{e\in\mathcal D\setminus\{d\}}(d-e)} .
$$
Scaling $K$ or all the $w_d$ by common nonzero factors has no effect on (1). For a level with just one label, $\gamma_d=w_d^2$. At each repeated level on this support, introduce an unrestricted variable $\gamma_d/w_d^2$. There are at most four such variables.

### Candidate levels

Work now with the original $\lambda$ values. Choose five of the 38 complementary pairs described in the intersection test. Write $s,t$ for the sum and sum of squares of their five products, and $s',t'$ for the analogous sums of inverse products. There are four further labels counting multiplicity. For their levels let $u,v$ be the elementary symmetric functions of degrees one and two, and $r',w$ the corresponding functions for the four reciprocals. By the four edge moments,
$$
 u=1-s,\quad v=-1-t-s^2,\qquad
 r'=s'-1,\quad w=-1-t'-(s')^2 .
$$
For example the five pairs contribute $s-5$ to the sum and $t-s+5$ to the sum of squares. If $p_0$ is the product of the four further values, then $v=p_0 w$ and those values are the roots of
$$
 X^4-uX^3+vX^2+p_0(1-r'X).
$$
Test all 80 nonzero products when $v=w=0$, otherwise use the unique nonzero product if it exists. Require splitting into four nonzero roots with multiplicities, each total level multiplicity at most four, and at least two of these four values among the ten selected ones since at least twelve labels belong to the support.

If two further labels have values outside the ten levels, their residual rows $(u_i,w_i)$ are proportional by the intersection test. They cannot have equal levels by the no-active-level argument there. At distinct levels $x,y$, put $q_x=x^2-x-1$ and $A=1+x+y-xy$. The residual cross entries agree, say with value $h$, so $h^2=q_x q_y$ and $(A+h)^2=-xy$. In particular
$$
 (A^2+q_x q_y+xy)^2=A^2 q_x q_y .
$$
These are necessary tests only; labels at a supported level may have individual coordinate $v_i=0$.

### Coefficient check

The [exact checker](../checks/chain_six.py) retains 2143 profiles before the proportionality test and 288 afterwards. For each of the ten choices of $p,q$, it forms (1) with the matrices $K(d,e)w_dw_e$. The coefficients of the powers of $b,c$ are linear in the squarefree monomials in the variables $\gamma_d/w_d^2$, including the empty product. The checker uses one column for each such monomial. It eliminates every column except the empty product. In all 2880 systems the resulting constant column is nonzero while all other entries vanish. This contradicts (1) over every extension. Run `python -B checks/chain_six.py` with NumPy installed.

## 3. Rank four

Here five or six distinct levels occur on the support. All are repeated and $v$ sums to zero within each level. If a level has two supported labels then $\gamma_d\ne0$ since their nonzero coordinates are opposite. For six levels there are at most thirteen supported labels by the [seven-level bound](seven-products.md), so at most one $\gamma_d$ could vanish.

When there are five levels, all $\gamma_d$ are nonzero. To see this, put $W=L+DL$, of dimension five. By interpolation it has a basis consisting of the separate restrictions $v^{(d)}$ of $v$ to these levels, each extended by zero. Its radical is spanned by the $v^{(d)}$ with $\gamma_d=0$. There are at most twelve supported labels, so the radical has dimension at most two.

The projection $P$ preserves $L$, since it preserves $\ker M=S\oplus(R+R^\sigma)^\perp$. Also $PDL\subset L$: for $x\in L$, $Dx$ is orthogonal to $S$ by the residual moments, hence $PDx\in R\cap S^\perp\subset L$. Thus $PW\subset L$ and $P$ preserves the radical of $W$ by self-adjointness.

Suppose $\gamma_d=0$. If $Pv^{(d)}=0$, then also $PDv^{(d)}=0$. Since $v^{(d)}\perp\langle 1,\lambda,z\rangle$, this gives $v^{(d)}\in Q$. By [the residual description of $Q$](residual-complement.md#1-the-two-isometric-copies), this vector is $(z_i u_i B w_i^{\mathsf T})_i$ for a nonzero traceless matrix $B$ of size two. Its squared norm is $-\operatorname{tr}(B^2)$ by the [frame identity](two-anchor-recovery.md#1-the-residual-coordinates). Vanishing forces $B$ to have rank one. Thus each zero of this vector has either one prescribed $u$ direction or one prescribed $w$ direction. This covers at most eight labels, but $v^{(d)}$ has at least ten zeros.

Therefore $x=Pv^{(d)}$ is nonzero and belongs to both $L$ and the radical of $W$. It must use two levels since $L$ has no nonzero invariant subspace. Thus $x,Dx$ span the radical. Both belong to $E=R+DR$, so $v^{(d)}\in E$ contrary to [absence of active levels](no-active-levels.md).

### The cubic coefficient

Regard $p,q$ as homogeneous forms of degree four and $K$ as bihomogeneous of degrees $(3,3)$. As in the intersection test, $p,q$ have no common projective root by nonsingularity of the coefficient matrix of $K$. Their ratio is negated by $x\mapsto-1/x$ on the projective line, with $0,\infty$ exchanged. Thus each root set is stable under that involution, and both fixed points occur with odd multiplicity in $pq$. The diagonal sextic of $K$ is proportional to $pq$ with one copy of each fixed point removed. It has at least five distinct roots. There are just two possibilities.

* Six distinct roots, three complementary pairs. One form takes both fixed roots and one pair, the other takes two pairs. The supported levels comprise all six or omit one.
* Five distinct roots, one double root at a fixed point and two complementary pairs. The form with a triple fixed root also takes the other fixed root; the other form takes both complementary pairs.

Call the two groups of supported levels $A,B$, where $B$ corresponds to the form taking two pairs. In all cases entries of $K$ across the groups are nonzero, while within a group off-diagonal entries vanish except at complementary pairs, where they are nonzero by the derivative formula. The diagonal entries vanish on the support. Thus a three-element principal determinant is nonzero exactly for a full pair and one vertex in the opposite group: the determinant is twice the product of the three off-diagonal entries.

If one group consists of only one supported level, the other consists of two full pairs. Use (1) with a linear $Z$ killing a member of one full pair. Just one nonzero term survives since all five $\gamma_d$ are nonzero. Otherwise $A$ has two levels, $B$ has three or four. Select a member of $A$ and a full pair of $B$ with nonzero $\gamma_d$ throughout. This is possible even for six levels since at most one $\gamma_d$ vanishes. Use a quadratic $Z$ killing the other member of $A$ and one level of $B$ outside the chosen pair. Again exactly one nonzero term survives. These contradictions exclude rank four and finish the proof.
