# Rank and repeated points at an unramified dyadic place

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$, residue field $k$, and $q=\sqrt5\in O$. Suppose $T\in M_{16}(O)$ has rank at most four over the fraction field, diagonal $q$, and $T_{ij}T_{ji}=1$ for $i\ne j$. Write $G$ for its reduction. Thus $G_{ii}=1$. We allow diagonal similarity by units and do not assume that $T$ is Hermitian.

**Proposition.** The following properties hold.

1. A principal subarray of $G$ that can be made all ones by diagonal similarity has at most ten labels.
2. $G$ has rank four and an invertible principal submatrix of order four.
3. In a rank factorization $G_{ij}=f_i x_j$, each projective column occurs at most four times. Equality of projective columns, equality of projective rows, and equality of the dyads $P_i=x_i f_i$ give the same partition.
4. Suppose two labels $a,b$ of an invertible principal four-set each occur with multiplicity at least three. Then the two directed triangle products $G_{ab}G_{bc}G_{ca}$ and $G_{ab}G_{bd}G_{da}$ on that edge within the four-set are reciprocal. No such four-set contains three labels of multiplicity at least three.

## An all-ones subarray

Mark a label $a$ by making all off-diagonal entries in its row and column equal to one, already over $O$. This is possible by reciprocity. On the other labels the scaled Schur complement $C$ at $a$ satisfies

$$
C_{ij}=qT_{ij}-1,\qquad
C_{ii}=4,\qquad
C_{ij}+C_{ji}+C_{ij}C_{ji}=4\quad(i\ne j).
$$

It has rank at most three. If a principal subarray on $m$ labels can be made all ones on reduction, choose the mark in it. The marking preserves this property, and all its reduced entries are now one. Restrict $C$ to the remaining $m-1$ of these labels. Its entries are divisible by two. The reduction $H$ of $C/2$ on this block is symmetric with zero diagonal by the displayed identity. Its rank is even and at most three, hence at most two.

On the same block $(C+C^{\mathsf T})/4$ is integral and reduces to

$$
I+J+H^{\circ 2}, \tag{1}
$$

where $J$ is the all-ones matrix of the indicated size and the exponent denotes entrywise squaring. Its rank is at most six, while Frobenius preserves the rank of $H$. Thus $\operatorname{rank}(I+J)\le8$. In characteristic two the rank of $I+J$ of size $n$ is $n$ for $n$ even and $n-1$ for $n$ odd. This gives $m\le10$. If $m=10$, the rank of $H$ is exactly two.

## Ruling out rank loss

A principal triple of $G$ with directed product $t$ has determinant $t+t^{-1}$. If all such products were one then marking any label would make the whole matrix all ones. Thus $G$ has rank at least three. Suppose for contradiction that its rank is three.

### The two parts in rank three

The reduction $\bar C$ of the full marked complement has rank two. Its nonzero pattern is symmetric and its diagonal vanishes. A nonzero off-diagonal entry gives an invertible principal pair. Interpolation through this pair shows that zero rows and zero columns have the same indices.

Factor the active part of $\bar C$ through $k^2$ with columns $b_i\ne0$. Its row at $i$ has the form $c_i\det(b_i,-)$ with $c_i\ne0$ since it kills $b_i$. Hence within a projective direction $G_{ij}=1$. On distinct directions,

$$
G_{ij}=\frac{G_{ij}-1}{G_{ji}-1}
=\frac{\bar C_{ij}}{\bar C_{ji}}=\frac{c_i}{c_j}.
$$

If the $c_i$ are constant on each direction, put the mark and the inactive labels in $A$, and all the active labels in $B$. Otherwise choose $i,h$ in one direction with $c_i\ne c_h$. The two corresponding rows of $\bar C$ are proportional. For $j$ outside that direction among the active labels the ratio

$$
\frac{c_i-c_j}{c_h-c_j}
$$

is therefore constant. This fractional linear map is injective where defined. The other active labels all have the same $c_j$ and form one direction, since $c_j=c_l$ is impossible on distinct directions. Take that constant direction as $A$ and all remaining labels as $B$. In this case $G[B,B]$ is all ones and the rows from $A$ to $B$ coincide. Marking a member of $A$ makes the cross entries one and changes $G[B,B]$ into a matrix of ratios.

In either case there is a marking with

$$
G_{ij}=1\ \text{if }i\in A\ \text{or }j\in A,\qquad
G_{ij}=d_i/d_j\quad(i,j\in B).
$$

There are at least two distinct $d_i$ since $G$ has rank three. The first bound gives $|B|\le10$ and $|A|\ge6$.

### Interpolation at a triple

Use a mark $a\in A$ over $O$ and put $I_0=A\setminus\{a\}$. Choose $b,c\in B$ with $d_b\ne d_c$. For $U=\{b,c\}$ the block $L=C[U,U]$ is invertible over $O$. The remainder

$$
R=C-C[:,U]L^{-1}C[U,:]
$$

has rank at most one and reduces to zero. Every entry of $C$ incident with $I_0$ is even. By the off-diagonal identity the reductions of $C[I_0,U]/2$ and $C[U,I_0]^{\mathsf T}/2$ coincide. Denote the common matrix by $E$.

The interpolant on $I_0\times I_0$ is divisible by four. Thus $C[I_0,I_0]/2$ reduces to an alternating matrix of rank at most one, the reduction of $R[I_0,I_0]/2$. It vanishes. Let $D$ be the reduction of $R[I_0,I_0]/4$ and $M$ that of $L^{-1}$. Applying (1) with $H=0$ gives

$$
I+J=E(M+M^{\mathsf T})E^{\mathsf T}+D+D^{\mathsf T}.
$$

The rank on the right is at most four, so $|A|\le6$. Hence $|A|=6$, $|B|=10$ and the left side has rank four. It follows that $D=uv^{\mathsf T}$ is nonzero and the two columns of $E$ together with $u,v$ are independent.

For $j\in B$ the reduction of $R[I_0,j]/2$ belongs to the line of $u$. Indeed appending this integral column to $R[I_0,I_0]/4$ preserves rank at most one. Likewise $R[j,I_0]^{\mathsf T}/2$ reduces into the line of $v$. The sum of the two reductions lies in the column space of $E$, since the terms from $C$ cancel and both divided interpolants reduce into that space. Independence forces both reductions to vanish. Consequently $R$ is divisible by four also on the two cross blocks. Some entry on $I_0\times I_0$ has valuation exactly two. The vanishing two-by-two minors of $R$ using that entry now give divisibility by four on $B\times B$ as well.

### Changing the mark

Mark $b$ instead, writing primes for the new matrices. The corresponding remainder for $C'$ with pivot $\{a,c\}$ is still divisible by four. In either order we have eliminated the same three labels. On the other labels both remainders are $q$ times the Schur complement of $T$ at that triple, up to diagonal similarity by units. The pivot rows and columns in each remainder vanish.

The new reduced principal block on $B$ is all ones. On $K=B\setminus\{b\}$ put $H'=\overline{C'[K,K]/2}$. Its rank is two since $|B|=10$. For $i\in K$ put

$$
u_i=\bar C'_{ia},\quad w_i=\bar C'_{ai},\quad
1+u_i=d_b/d_i,\quad 1+w_i=(1+u_i)^{-1},\quad
v_i=H'_{ic}=H'_{ci}.
$$

Here $u_c,w_c$ are nonzero. The inverse pivot on $a,c$ has diagonal entries divisible by four and off-diagonal reductions $1/u_c,1/w_c$, in that order. Dividing the interpolant by two and reducing gives

$$
H'=(u/u_c)v^{\mathsf T}+v(w/w_c)^{\mathsf T}.
$$

Thus $v\ne0$. Symmetry makes $u/u_c-w/w_c$ a multiple of $v$. A nonzero coordinate of $v$ and the zero diagonal of $H'$ force this multiple to vanish. Since $w_i=u_i/(1+u_i)$, every nonzero $u_i$ equals $u_c$. The $d_i$ therefore have exactly two values, splitting $B$ into $B_1,B_2$. Each union of two of $A,B_1,B_2$ becomes all ones after a unit gauge, so each has size at most ten. Summing gives $32\le30$, a contradiction. This proves $\operatorname{rank}G=4$.

## A principal pivot

On a marked principal four-set the reduced matrix has the form

$$
W=\begin{pmatrix}
1&1&1&1\\
1&1&x&y\\
1&x^{-1}&1&z\\
1&y^{-1}&z^{-1}&1
\end{pmatrix},\qquad
\det W=\frac{(1+x)(1+y)(1+z)(xz+y)}{xyz}. \tag{2}
$$

The formula follows by subtracting the first row from the others. In particular a four-set gives an invertible pivot precisely when all four directed triangle products differ from one.

Mark any label in the full matrix. On the other vertices draw the support graph of $\bar C$, now of rank three. The weight $\bar C_{ij}/\bar C_{ji}=G_{ij}$ on an oriented edge inverts on reversal. If every cycle product were one, the weights would be vertex ratios, by propagation along a spanning tree of each component. Row scaling would make $\bar C$ symmetric with zero diagonal, contradicting its odd rank.

A shortest cycle of product different from one has no chord. A triangle gives an invertible principal triple of $\bar C$, since its two directed monomials differ. Adjoining the mark gives the desired pivot. A cycle of length at least five is impossible since four consecutive vertices induce a path with a unique perfect matching, giving a nonzero principal determinant of order four in $\bar C$.

For a chordless four-cycle, order the two bipartition classes together. The block of $\bar C$ has the form $\left(\begin{smallmatrix}0&X\\Y&0\end{smallmatrix}\right)$ with both off-diagonal blocks of size two. Since their ranks add to at most three, one of them has rank one. After interchanging classes write $X_{ij}=a_i b_j$. The corresponding entries of $G$ are $1+a_i b_j$ with reciprocals in the reverse direction, and the within-class entries are one. If either factor were constant the cycle product would be one. Thus both the rows and the columns of $1+a_i b_j$ have distinct entries. Every triangle product on these four labels is a ratio of two such distinct entries, up to inversion. Formula (2) gives an invertible principal four-set, possibly avoiding the original mark.

## Repeated points and divided differences

Choose a principal pivot and use its columns as a basis. Interpolation gives a factorization $T_{ij}=\tilde f_i\tilde x_j$ over $O$ because the pivot determinant is a unit. Write $x_i,f_i$ for the reductions, $\tilde P_i=\tilde x_i\tilde f_i$ and $P_i=x_i f_i$. Then

$$
\operatorname{tr}\tilde P_i=q,\qquad
\operatorname{tr}(\tilde P_i\tilde P_j)=4\delta_{ij}+1.
$$

In a marked gauge, proportional columns $x_i,x_j$ are equal by evaluating at the marked row. Reciprocity then makes the two rows agree on all the columns, which span. The reverse implication is identical. Equality of dyads is consequently equivalent to equality of either projective factor.

If $i$ is another occurrence of a point $a$, set

$$
D_i=\overline{(\tilde P_i-\tilde P_a)/2}.
$$

In the marked gauge both factor differences are even. Expanding their product and using the trace identities gives

$$
D_i=u f_a+x_a v,\qquad f_a u=v x_a=0,\qquad
\operatorname{tr}(D_iP_j)=0\quad\text{for all }j. \tag{3}
$$

For the middle condition, trace zero first gives $f_a u+v x_a=0$. Adding the same scalar multiples of $x_a,f_a$ to $u,v$ leaves $D_i$ unchanged in characteristic two and allows both pairings to be set to zero. The final condition follows because the difference of the two trace pairings before division is a multiple of four.

For any $u$ in the three-space $\ker f_a$, the last equations of (3) determine $v$ on a basis of columns, since

$$
(f_j u)(f_a x_j)+(v x_j)(f_j x_a)=0
$$

and every contact is nonzero. The space of possible differences thus has dimension at most three. For $m$ occurrences the trace Gram on the $m-1$ differences relative to one representative is $I+J$. Indeed the corresponding undivided pairings are eight on the diagonal and four off it. Hence $m\le4$. Differences belonging to distinct points pair to zero, by the same trace identity.

## Two repeated points in a pivot

Reorder and mark the pivot so that the two repeated points are $0,1$ in (2). In these coordinates the pivot columns are $e_j$ and the pivot rows are $W_j$. At a pivot point $a$, (3) gives parameters $t_j$ with $t_a=0$ and

$$
W_j u=W_{ja}t_j,\qquad v_j=W_{aj}t_j.
$$

Indeed $W_{aj}W_{ja}=1$. The three free parameters determine $u,v$ and the tangent matrix, and the parametrization is injective since $D_i e_a=u$ and $W_aD_i=v$ in this gauge. Each repeated point of multiplicity at least three therefore supplies a subspace of dimension at least two in its own three-dimensional parameter space, by the trace Gram just computed.

Let $K=\operatorname{adj} W$ and let $W_{:1}$ denote column 1. In the parameters at $0,1$ the matrix of the mixed trace pairing, multiplied by $\det W$, is

$$
N=\left[K\operatorname{diag}(W_{:1})+
 K^{\mathsf T}\operatorname{diag}(W_1)\right]_{\{1,2,3\},\{0,2,3\}}.
$$

In fact the two products of evaluations on the opposite pivot label cancel in the trace. The remaining terms are $v u'+v'u$ for the two pairs of parameters, giving the formula by substitution.

Here is an explicit factorization for the determinant computation. Put $d=xz+y$. Taking the indicated cofactors gives

$$
xyz\,N=\operatorname{diag}(1+z,1+y,1+x)
\begin{pmatrix}
1+xy&x^2z+y&xz+y^2\\
x+z&z(1+x^2)&z(1+xy)\\
1+yz&z(1+xy)&z(1+y^2)
\end{pmatrix}
\operatorname{diag}(d,1+y,1+x).
$$

Expanding the middle determinant in characteristic two gives $z(1+x)(1+y)(1+z)d(1+xy)$. Hence

$$
\det N=(\det W)^2\frac{(1+x)(1+y)(1+xy)}{xy}.
$$

If the pairing were nondegenerate, the annihilator of a two-dimensional subspace on one side would have dimension one on the other. The two repeated subspaces instead annihilate each other and each has dimension at least two. Thus $\det N=0$, so $xy=1$ by (2). These are the two directed triangle products based at $01$.

If the points at $0,1,2$ all had multiplicity at least three, the same test on $02$ and $12$ would give $z/x=1$ and $x(xz/y)=1$. Together with $xy=1$ these force $x^4=1$ and hence $x=1$ in characteristic two, contrary to (2).

## Moment identities on reduction

For later use the dyads also satisfy

$$
\sum_i P_i=0,\qquad \sum_i P_i\otimes P_i=0,\qquad
\sum_{i<j}\ell(P_i)\ell(P_j)=0
$$

for any linear functional $\ell$ over $k$. To see this, the trace Gram $4I+J$ of the lifted dyads is nonsingular over the fraction field, so the dyads form a basis there. Testing against that basis and then on that basis gives

$$
\sum_i \tilde P_i=4qI,\qquad
\sum_i \operatorname{tr}(L\tilde P_i)\tilde P_i=4(L+\operatorname{tr}(L)I).
$$

The first two reduced identities follow. Lift $\ell$ to the trace functional of an integral matrix $L$ and put $z_i=\operatorname{tr}(L\tilde P_i)$. Both $\sum z_i$ and $\sum z_i^2$ are divisible by four. Thus $\big((\sum z_i)^2-\sum z_i^2\big)/2$ vanishes on reduction, giving the third identity.
