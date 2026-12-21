# An obstruction at every unramified dyadic place

**Theorem.** Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$ and let $q\in O$ satisfy $q^2=5$. There is no matrix $T\in M_{16}(O)$ of rank at most four over the fraction field satisfying

$$
T_{ii}=q,\qquad T_{ij}T_{ji}=1\quad(i\ne j).
$$

No conjugation on the fraction field is required. The uniformizer assumption matters in the divided block and tangent calculations.

For a complex SIC put $u_{ijk}=\operatorname{tr}(P_iP_jP_k)$ and $t_{ijk}=5\sqrt5\,u_{ijk}$ for distinct labels. Let $K=\mathbb Q(t_{ijk}:i,j,k\ \text{distinct})$. These phases are algebraic by [global finiteness](finiteness-status.md), and $\sqrt5\in K$ since their sum on each directed edge is $2\sqrt5$. Conversely the raw triple field contains $\sqrt5$ by the determinant calculation below. At **every** prime of $K$ over two with absolute ramification index one, some normalized phase has a pole. In fact for each mark $a$ some $t_{aij}$ has a pole there. Otherwise dephase at $a$ and multiply the Gram matrix by $\sqrt5$ to get the forbidden integral matrix. Reversing the orientation gives a phase of positive valuation. Since complex conjugation interchanges a phase and its inverse, it cannot preserve such a prime.

Writing $F=K\cap\mathbb R$, [every dyadic prime of $F$ of absolute ramification index one splits in $K$](#splitting-over-the-real-field). This also requires excluding relative ramification, which we do below. At each prime above such a split place, [some normalized oriented triangle has pole order at least three](dyadic-third-order.md).

For the determinant calculation, rescale one representative of each line to have scalar product $1/5$ with the marked unit vector, leaving the marked vector unchanged. The Gram entries are then raw triples or rational numbers. Coordinates in a basis of four representatives, the Hermitian form in that basis, and the rank-one projector matrices all lie in the raw triple field. If $B$ has the sixteen vectorized projectors as columns and $S$ represents the trace pairing in the matrix-unit basis, then $B^{\mathsf T} S B=(4I+J)/5$. Since $S$ permutes six pairs of coordinates, $(\det B)^2=4^{16}/5^{15}$. This recovers $\sqrt5$ up to sign.

## Splitting over the real field

In fact **every** dyadic prime of $F$ of absolute ramification index one splits in $K$. Here are the details needed in addition to the matrix theorem. We have $[K:F]=2$ since reversal of the oriented triples induces complex conjugation and they cannot all be real. Otherwise a dephased real Gram matrix would give sixteen independent symmetric rank-one matrices in a space of dimension ten.

The inert case is excluded above. Suppose the extension of completions is ramified quadratic, with involution $*$, valuation $v(\pi)=1$ on a uniformizer $\pi$ upstairs, and $v(2)=2$. All phases are units since $z^*=z^{-1}$. A dephased Gram matrix with marked entries $1/q$ realizes the lines over the local field, by quotienting out its radical. Let $\Lambda$ be the lattice spanned by its unit representatives $v_i$. Write $H$ for the matrix of the Hermitian form in a lattice basis and $h=v(\det H)$, an even nonnegative integer. Let $\Delta$ be the determinant with columns the flattened matrices $v_i v_i^*$ in this basis. Right multiplication by $H$ has determinant $(\det H)^4$. Applying the trace Gram calculation in the introduction to $v_i v_i^* H$ gives

$$
v(\Delta)+4h=32.
$$

Put $\delta=v(\pi^*-\pi)$. The minimal polynomial of $\pi$ is Eisenstein, so $\delta=v(2\pi-\operatorname{Tr}\pi)$ is two or three. Every integral element has the form $a+b\pi$ over the lower ring, so its conjugate differs by a multiple of $\pi^\delta$. Subtract each of the six off-diagonal rows in the determinant from its conjugate partner to get $v(\Delta)\ge6\delta$. Hence $h\le4$.

A norm-one scalar $z$ equals $y^*/y$ by taking $y=1+z^*$, or $y=\pi-\pi^*$ for $z=-1$. Removing a power of two from $y$ leaves a unit or $\pi$ times a unit. Thus $z$ is congruent to $1$ or $\pi^*/\pi$ modulo $\pi^\delta$. Also $q\equiv1\bmod 2$ since $(q-1)/2$ is integral. Project the vectors off a marked unit vector. They generate its orthogonal rank-three summand, with Gram entries $4/5$ on the diagonal and $(qz-1)/5$ off it for appropriate triangle phases $z$. If every entry were divisible by $\pi^2$ we would have $h\ge6$. Thus $\delta=2$, and the reduction after division by $\pi$ is a fixed nonzero scalar times an alternating binary matrix of rank two. Here binary means entries in $\{0,1\}$, and the rank is even and at most three.

Choose two generators with nonzero reduced pairing. Their plane splits off integrally after dividing the form by $\pi$, since its pivot is a unit. Its original determinant has valuation two. The remaining orthogonal line has even scale at least two by integrality after division. Therefore its scale is exactly two and $h=4$. The two plane coordinates of every projected generator reduce to binary values $x_i,y_i$ by inversion of the scaled pivot. Give the mark the pair $(0,0)$. The reduced binary value for a pair of labels is $x_i y_j-x_j y_i$. On a triangle it is the sum of its three pair values: the two possible phase classes modulo $\pi^2$ multiply as a group of order two. Thus labels of the same color $(x_i,y_i)$ give the trivial class on every triangle containing both.

Mark the first of two labels of equal color. Changing the dephasing multiplies vectors by units reducing to one. The same pivot argument applies at this mark. The second label now projects to a vector pairing into $\pi^2$ with the whole summand, so its plane coordinates are divisible by $\pi$. Its line coordinate must also be divisible by $\pi$, since a unit coordinate would contribute valuation two to its norm, and the plane contributes valuation at least three, contrary to $v(4/5)=4$. The two representatives therefore agree on reduction, their marked components both reducing to one.

There are at most four vector residues. In the determinant for $\Delta$, after taking out the six factors $\pi^2$ above, the ten untouched rows have reduced rank at most four: their columns depend only on the four residues. Thus $v(\Delta)\ge12+6=18$, contradicting $v(\Delta)=32-4h=16$. This excludes ramification and proves the splitting assertion.

## The reduced points

Suppose such a lift exists. Denote the residue field by $k$ and take scalar extensions to its algebraic closure for the geometric arguments. We use four facts established in the companion proofs.

1. [Rank and copies](dyadic-pivots.md) give an integral rank factorization lifting $G_{ij}=f_i x_j$, where $G=T\bmod 2$ has rank four. Each point occurs at most four times. Equality of projective columns, equality of projective rows and equality of the dyads $P_i=x_i f_i$ are equivalent.
2. The [divided block argument](dyadic-blocks.md) excludes a pair of blocks of eight with all internal entries one and reciprocal rank-one rectangles with at least three different values in each factor.
3. [The line bound](dyadic-lines.md) gives rank at least three for any four distinct columns, and full rank for any five. The same holds for rows.
4. [The reduced moments](dyadic-pivots.md#moment-identities-on-reduction) give

$$
\sum_i P_i=0,\qquad \sum_i P_i\otimes P_i=0,\qquad
\sum_{i<j}\ell(P_i)\ell(P_j)=0
$$

for every linear functional $\ell$ on matrices. Here each sum counts labels with their multiplicities.

Any seven or fewer **distinct** dyads are independent. Indeed a dependence with $h$ nonzero coefficients gives a zero matrix product of a column matrix, an invertible diagonal of order $h$ and a row matrix. The two outer ranks must sum to at most $h$. For $h=1,2,3,4,5,6,7$, each rank is at least $1,2,2,3,4,4,4$, respectively.

## Multiplicity and tangent directions

Let $W$ be the span of the distinct dyads. Write $Q(X)$ for the sum of the principal two-minors, with polar form

$$
\beta(X,Y)=\operatorname{tr}(X)\operatorname{tr}(Y)+\operatorname{tr}(XY).
$$

This form is nondegenerate: a radical vector would be $\operatorname{tr}(X)I$ and hence have trace zero in dimension four. We have $Q(W)=0$ because the dyads have rank one, trace one and pairwise trace products one. Thus $\dim W\le8$.

For every repeated point choose two of its lifted dyads and set

$$
D_i=(\widetilde P_i-\widetilde P_{i'})/2\bmod 2.
$$

Before reduction $\operatorname{tr}(\widetilde P_i\widetilde P_j)=1+4\delta_{ij}$ and $\operatorname{tr}\widetilde P_i=q$. Thus $D_i$ has trace zero, is orthogonal for $\beta$ to all of $W$, and $\beta(D_i,D_j)=0$ for different repeated points. The square of the divided difference has trace two **before** reduction. The characteristic-zero identity $2Q(X)=\operatorname{tr}(X)^2-\operatorname{tr}(X^2)$ therefore gives $Q(D_i)=1$ on reduction. In particular $D_i\notin W$. It is a tangent direction to the rank-one cone at $P_i$, by expanding each two-minor of the two lifts modulo four. Its projective tangent direction is nonzero.

Let $L$ be the span of $W$ and these chosen tangent vectors. It is totally isotropic for $\beta$, so $\dim L\le8$. In the presence of repetition $\dim W\le7$. If equality holds, all rank-one elements in $L$ lie in $W$, since $Q(w+aD_i)=a^2$.

Let $h$ count the distinct points with odd multiplicity. On these $h$ points the evaluation space of linear forms on the dyads is self-orthogonal by the tensor moment. Its dimension is at least $\min(h,7)$, so $h=0$ or $h\ge14$.

* If $h\ge14$, there are at least fourteen distinct points. For $h=16$ the sixteen projective dyads lie in $\mathbb P(L)$. For $h=14$ at least one point repeats, $\dim W=7$, and $\mathbb P(W)$ already contains fourteen distinct points.
* If $h=0$, all multiplicities are two or four. The last moment becomes $\sum_{m_i=2}\ell(P_i)^2=0$ over the distinct points of multiplicity two, hence their dyads sum to zero. If none occurs twice, four points each occur four times. Taking one representative of each gives an invertible principal quartet by rank four, contradicting the [repeated-point test](dyadic-pivots.md). Otherwise independence forces at least eight points of multiplicity two, so precisely eight occur twice. The sum of the eight distinct dyads is zero, $\dim W=7$, and $\mathbb P(L)$ contains eight length-two subschemes of the rank-one variety supported at different points, using the directions $D_i$.

## No rank-one point of trace zero

Use $V=L$ in the cases $h=16,0$ and $V=W$ for $h=14$. For any rank-one $X=x f\in V$ with trace zero we have $\operatorname{tr}(XP_i)=0$ for every $i$, since $\beta$ vanishes on $V$. Thus

$$
(f x_i)(f_i x)=0.
$$

Each factor can vanish at at most four distinct points by the spanning assertion. This excludes $X$ for $h\ge14$.

In the eight-point case $X\in W$. Write $X=\sum c_i P_i$ on the eight representatives. Since their sum vanishes, subtract any common scalar from the coefficients. These coefficients must be pairwise distinct. Otherwise a shift would give at most six nonzero terms. A single term has nonzero trace. On $2,3,4,5,6$ terms the product rank lower bounds from the column and row ranks are $2,1,2,3,2$. We treat the possible three-term case explicitly. Rank one there would require both the three columns and the three rows to be collinear. This is impossible by the next paragraph.

Mark one of three such points. The three columns have the line form $e_0+t e_1$ from the [line proof](dyadic-lines.md#contacts-on-a-line). Since the corresponding rows have rank two, the Cauchy matrix forces exactly two distinct values of $c_j'=f_j e_1$. On the three line rows the entries equal one at labels where $c_j'=0$ and equal $\lambda_i=(1+c_j't_i)^{-1}$ at the other labels. There must be exactly three zero-class representatives. Indeed, after rescaling the nonzero value to one the three rows span a plane. Only a nonzero parameter and this row rank are needed in the coordinate argument. Choose the last two coordinates as in [the two-value argument](dyadic-lines.md#two-values). Either all zero-class columns or all zero-class rows lie on a line. Each alternative allows at most three points. Now restrict $G$ to the eight representatives. Its square vanishes because their dyads sum to zero. But between two different line labels $i,j$ the square entry is $3+5\lambda_i/\lambda_j\ne0$, impossible.

We now have distinct $c_i$. The vector $w=(f_i x)_i$ is nonzero and supported on at most four points since $f$ kills at most four of the $x_i$. Both $w$ and $(c_i w_i)_i$ are relations on the columns: the first by $\sum P_i=0$, the second by $Xx=0$. They are independent since a relation needs more than one term. On any four or fewer columns the relation space has dimension at most one by the rank bounds. This gives the contradiction.

## The finite linear section

Let $\Sigma=\mathbb P^3\times\mathbb P^3\subset\mathbb P^{15}$ denote the rank-one matrices under the Segre embedding. The preceding argument implies $\mathbb P(V)\cap\Sigma$ is finite, since a positive-dimensional projective component would meet the trace-zero hyperplane. Let $X$ be the specified subscheme of length $n$, supported on the distinct dyads above. In the case $h=14$ choose just fourteen of them. Thus $(n,\dim V)$ is either $(16,\le8)$ or $(14,7)$.

Take six general hyperplanes through $\mathbb P(V)$ cutting $\Sigma$ in a finite scheme $Z$. This is possible by avoiding each positive-dimensional component in turn, since the base locus is finite and we work over an algebraically closed field. The intersection is a complete intersection on the smooth sixfold and has length $\binom{6}{3}=20$. We recall the duality calculation including the nonreduced case.

Write $\mathcal O(1)=\mathcal O(1,1)$ on $\Sigma$. Adjunction gives $\omega_Z=\mathcal O_Z(2)$ since $\omega_\Sigma=\mathcal O(-4)$. Let $H$ be the image of ambient linear forms in $H^0(Z,\mathcal O_Z(1))$. It has dimension ten: the only ambient linear forms vanishing on $Z$ are the six cutting equations, by the Koszul resolution twisted by one. Indeed the earlier terms are sums of $\mathcal O(-j)$ with $1\le j\le5$, whose cohomology in degrees zero through five vanishes by the projective space formula on each factor and Künneth.

Trivialize $\mathcal O_Z(1)$ by a linear form missing the finite support. In the length-twenty algebra $R=H^0(Z,\mathcal O_Z)$, the trace functional from duality on $\omega_Z$ gives a perfect multiplication pairing. It kills restrictions of ambient quadrics: in the Koszul resolution twisted by two, the connecting map from $H^0(Z,\omega_Z)$ to $H^6(\Sigma,\omega_\Sigma)$ is dual to restriction of constants by the self-duality of the Koszul complex. A section extending to $\Sigma$ dies at the first connecting map. Hence $H$ is self-orthogonal, and its dimension gives $H^\perp=H$.

Let $I$ be the ideal of $X$ in $R$. Its dimension is $20-n$. Since $X\subseteq\mathbb P(V)$, $\dim(H\cap I)\ge10-\dim V$. The residual scheme cut out on $Z$ by $\operatorname{Ann}(I)$ has length $20-n$, since $\operatorname{Ann}(I)=I^\perp$ by perfection of the multiplication pairing. On this residual scheme the linear forms have rank

$$
\dim H-\dim(H\cap I^\perp)=\dim I-\dim(I\cap H^\perp)
\le (20-n)-(10-\dim V).
$$

For $n=16$ this is at most two, so a length-four subscheme lies on a line. All two-minors vanish on it, hence identically on the line. The line lies in all six hyperplanes as well, contradicting finiteness. For $n=14$ the residual length is six and the rank is at most three. A line is again impossible. In the remaining plane the restricted two-minors have finite common zero set because the plane spanned by the residual scheme lies in all six cutting hyperplanes. Two general linear combinations therefore have no common curve, so their intersection has length four by Bézout and cannot contain a length-six subscheme. This proves the theorem.

The proof here and in the two incidence notes is a written argument. Lean checks the [first divided block](../lean/Sic4/DyadicFirst.lean) and [the final characteristic-two matrix obstruction](../lean/Sic4/DyadicPair.lean) at the hypotheses given there. The reduction from an arbitrary lift to those identities and the linear-section argument are outside Lean.
