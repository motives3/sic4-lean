# At most five vertices in a binary component

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$, fraction field $K$ and residue field $F$. A bar denotes reduction to $F$. Let $T$ be a matrix of order sixteen over $K$ with rank at most four, diagonal $q$, $q^2=5$, and $T_{ij}T_{ji}=1$ for $i\ne j$. Recall that $ij$ is a binary edge if its sixteen values
$$
 y_{ij}(x)=qT_{ix}T_{xj}T_{ji}
$$
are units with exactly two residues.

**Theorem.** Every connected component containing a binary edge is a complete bipartite graph on at most five vertices.

The [incidence theorem](dyadic-incidence.md) gives the bipartition. It also places the vertices in a set of eight labels. We show that six vertices would force all eight to have one of two contact profiles. On these eight labels the second elementary sum of a particular column would have to be both zero and one.

The [cardinal bound](../lean/Sic4/DyadicBinarySize.lean) and [exclusion of six vertices](../lean/Sic4/DyadicNoSix.lean) use no hypothesis about poles. The proof also gives a [shorter route at a pole](../lean/Sic4/DyadicFive.lean) that works without assuming that any two elements of the ring are comparable under divisibility.

## Six vertices and a marked matrix

Fix a binary edge $ab$. Assume its component has at least six vertices. Select six including $a,b$ and mark $a$. Write $I$ for the five remaining labels and $s$ for the position of $b$ in $I$. On nonmarked labels put
$$
 H_{ij}=y_{ia}(j)-1 .
$$
Use zeros on the marked row and column. The [Schur complement at the mark](../lean/Sic4/DyadicFiveMinor.lean) gives rank at most three. On nonmarked labels
$$
 H_{ii}=4,\qquad H_{ij}+H_{ji}+H_{ij}H_{ji}=4\quad(i\ne j).
 \tag{1}
$$

Write $Y$ for the eight labels where $y_{ab}$ has residue one and $X$ for the other eight. Define $\alpha_x=\bar y_{ba}(x)-1$ and $\beta_x=\bar y_{ab}(x)-1$. Both vanish on $Y$, both are nonzero on $X$, and $\alpha_x+\beta_x+\alpha_x\beta_x=0$. Let $z_i$ be one on the side of $b$ and zero on the side of $a$. The incidence theorem, applied in the two orientations, shows that the following contacts are integral and have reductions
$$
 \bar H_{ix}=\alpha_x z_i,\qquad
 \bar H_{xi}=\beta_x z_i \qquad(i\in I).
 \tag{2}
$$
All six chosen vertices lie in $Y$. In particular $H[I,I]=2G$ for an integral matrix $G$. On dividing (1) we have $G_{ii}=2$ and $G_{ij}+G_{ji}+2G_{ij}G_{ji}=2$ for distinct $i,j$. The [extraction of these data](../lean/Sic4/DyadicFive.lean) uses no integrality assumption on the remaining entries.

## A five-coordinate obstruction

Write $L_n=I_n+J_n$ over $F$, where $J_n$ has every entry one. For odd $n$, $L_n$ is an idempotent of rank $n-1$. Thus if $AB=L_n$ with inner dimension $n-1$, then $BA=I_{n-1}$, since $A$ is injective and $B$ is surjective. Every column of $A$ and row of $B$ has zero sum. We use $v\wedge w=vw^{\mathsf T}+wv^{\mathsf T}$ in characteristic two.

The reduction $D=\bar G$ is alternating. Border $I$ by one label of $X$, divide the first five rows by two and multiply the last column by two. After reduction and scaling the border by units we obtain
$$
 \begin{pmatrix}D&z\\z^{\mathsf T}&0\end{pmatrix}
$$
of rank at most three. The four-minors on $s,i,j$ and the border give
$$
 D=p\wedge z,\qquad p_i=D_{is}.
 \tag{3}
$$
Indeed their determinants are $(D_{ij}+p_i z_j+z_i p_j)^2$.

**The vector $p$ is nonzero.** Otherwise $G=2M$ and we may use the same border with division and multiplication by four. The resulting block has $\bar M$ in place of $D$. With $z_s=1$, eliminating the two indices $s$ and the border shows that
$$
 \bar M_{ij}-z_i\bar M_{sj}-\bar M_{is}z_j+z_i\bar M_{ss}z_j
$$
has rank at most one. Hence $\bar M=z c^{\mathsf T}+d z^{\mathsf T}+u v^{\mathsf T}$. Equation (1) gives diagonal one and $\bar M+\bar M^{\mathsf T}=L_5$. The latter factorization through four coordinates makes $z$ and $u$ have zero sum. Thus the sum of all entries of $\bar M$ vanishes. The diagonal and ten unordered pairs give $5+10=1$ in $F$, a contradiction. See [the zero case](../lean/Sic4/DyadicFiveZero.lean) and [the border argument](../lean/Sic4/DyadicFiveFirst.lean).

Choose $r$ with $p_r\ne0$, let $P=(r,s)$ and put $d=\det G[P,P]$. This is a unit since $\bar d=p_r^2$. For any $i,j\in I$ write $N_{ij}$ for the three-minor on rows $r,s,i$ and columns $r,s,j$ of $G$. Each $N_{ij}$ is even by (3).

**Some $N_{ij}$ is twice a unit.** To see this, put $U_i=G_{is}$, $V_i=G_{ir}$ and $e=G_{rs}$. Expansion of the minor gives
$$
 dG_{ij}=N_{ij}+e(U_iV_j-V_iU_j)+2(U_i c_j+V_i h_j)
 \tag{4}
$$
for integral $c,h$. The coefficients of $U_i,V_i$ before separating the skew part are $G_{rr}G_{sj}-G_{sr}G_{rj}$ and $G_{ss}G_{rj}-G_{rs}G_{sj}$. Their reductions are those of $eV_j,-eU_j$ because $D$ is alternating. Here $\bar U=p$ and $\bar V=z_r p+p_r z$.

Suppose all $N_{ij}$ are divisible by four. Divide the diagonal and the symmetrization of (4) by $2d$ and reduce. With $A=(\bar c+z_r\bar h)/\bar d$ and $B=p_r\bar h/\bar d$, we get
$$
 p_i A_i+z_i B_i=1,\qquad
 L_5=p\wedge A+z\wedge(B+p^{\circ2}).
 \tag{5}
$$
Here $p^{\circ2}$ denotes coordinatewise squaring. The last term uses $z_i^2=z_i$ in the square of (3). Taking the reverse product of the four-coordinate factorization gives
$$
 p\cdot A=z\cdot(B+p^{\circ2})=1,\qquad p\cdot z=0 .
$$
But $z\cdot p^{\circ2}=(z\cdot p)^2=0$. The sum of the five diagonal equations is now $0=1$. This proves the claim by the [five-coordinate trace calculation](../lean/Sic4/DyadicFiveSecond.lean).

## The residual matrix

Use the nonsingular pivot $H[P,P]=2G[P,P]$. Define
$$
 W_{xy}=dH_{xy}-\tfrac12 H[x,P]\operatorname{adj}(G[P,P])H[P,y].
 \tag{6}
$$
This is $d$ times the Schur remainder, so it has rank at most one. The second term is integral. Indeed, on reduction the vectors on both sides of the adjugate are proportional to $z|_P$, and the adjugate reduces to an alternating matrix. For $i,j\in I$ we have $W_{ij}=2N_{ij}$. Also $W_{ix},W_{xi}\in2O$ for every $i\in I$ and every $x$. To see this, substitute $H[i,P]=2G[i,P]$ in (6). The projection reproduces $\alpha_x z_i$ on reduction because $z$ belongs to the image of $D$ and $D[P,P]$ is invertible. The transpose gives the other assertion.

Choose $i,j\in I$ with $W_{ij}$ four times a unit. Then
$$
 W_{ij}W_{xy}=W_{iy}W_{xj}\in4O .
$$
All $W_{xy}$ and hence all $H_{xy}$ are integral. For distinct $a,k,x$ we have $y_{ak}(x)=1+H_{xk}$, excluding a pole through $a$. The [Lean proof](../lean/Sic4/DyadicFivePole.lean) clears the pivot denominators in the equivalent identity for three-minors of $H$.

**Extending (2).** Set $t_a=0$ since the marked row and column vanish. For $k\in Y\setminus\{a\}$ both contact lists $H[k,I]$ and $H[I,k]$ are even. At distinct labels their halves agree on reduction by (1), and the diagonal terms agree directly. Consequently $W_{kk}$ is even and $W_{ik}/2,W_{ki}/2$ agree on reduction for every $i\in I$, by (6) and symmetry of $D$. As
$$
 (W_{ik}/2)(W_{ki}/2)=(W_{ii}/4)W_{kk},
$$
both halves reduce to zero. Returning to the entry $W_{ij}$ that is four times a unit now gives $W_{kx},W_{xk}\in2O$ for every $x$. This is the [second divisibility argument](../lean/Sic4/DyadicFiveResidual.lean).

Reduce (6) on these rows and columns. For $k\in Y\setminus\{a\}$ write $v_k$ for the reduction of $H[k,P]/2$, and put $t_k=v_k D[P,P]^{-1}z|_P$. We get
$$
 \bar H_{kx}=\alpha_x t_k,\qquad \bar H_{xk}=\beta_x t_k.
$$
Using (1) at any $x\in X$ gives $\alpha_x\beta_x(t_k^2+t_k)=0$, so $t_k^2=t_k$. In particular (2) extends to all seven nonmarked members of $Y$, with $t_s=1$. See [extension of the contacts](../lean/Sic4/DyadicFiveExtend.lean).

## The seventh coordinate

Use $G=H[Y\setminus\{a\},Y\setminus\{a\}]/2$ and write $z=t$ on these seven positions. We keep $s$ at the label $b$ and set $D=\bar G$ for this larger matrix. The same border gives (3) with $p_i=\bar G_{is}$. This vector is nonzero. Indeed $H_{is}=y_{ab}(i)-1$, so the [single-edge theorem](dyadic-incidence.md#the-two-parts-of-one-edge) gives
$$
 e_2(p)=\sum_{i<j}p_ip_j=1.
 \tag{7}
$$
Removing $a$ does not change this sum since its deviation is $(5-1)/2=2$. The [relabeling proof](../lean/Sic4/DyadicSevenPairs.lean) checks this step.

Repeat (4) with a pivot on these seven labels. The matrix $(N_{ij}/2)$ is integral of rank at most one by the same Schur complement identity. Its reduction divided by $\bar d$ can be written $u v^{\mathsf T}$. The [seven-coordinate calculation](../lean/Sic4/DyadicSevenSecond.lean) now gives
$$
 p_i A_i+z_i B_i+u_i v_i=1,\qquad
 L_7=p\wedge A+z\wedge(B+p^{\circ2})+u\wedge v .
$$
The six-coordinate reverse product gives $p\cdot z=p\cdot u=p\cdot v=0$ and $\sum p_i=0$. Consider
$$
 C_{ij}=p_i p_j\big(p_i A_j+z_i(B_j+p_j^2)+u_i v_j\big).
$$
Its total sum is zero since $\sum p_i^2=\sum p_i z_i=\sum p_i u_i=0$. Its diagonal sum is also zero, being $\sum p_i^2+\sum(p_i z_i)^4$. On the other hand, $C_{ij}+C_{ji}=p_i p_j$ off the diagonal. Thus $e_2(p)=0$, contradicting (7). The [polarization](../lean/Sic4/DyadicSevenTrace.lean) and [edge comparison](../lean/Sic4/DyadicSevenLink.lean) complete the proof.

In the formalization the passage from a field rank bound to a three-coordinate factorization over $O$ uses [comparability of divisibility](../lean/Sic4/DyadicDivide.lean). This holds in every discrete valuation ring. The theorem gives an upper bound on the size of one component. It does not assert existence of a component of size five.
