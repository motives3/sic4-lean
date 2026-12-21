# Full three-part core with arbitrary internal weights

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$, residue field $k$, and $q^2=5$. Assume a sixteen-label matrix $T$ of rank at most four over the fraction field, diagonal $q$, reciprocal off the diagonal. Write weight for the negative valuation. Suppose its strict maximum-mean critical graph consists of three cyclic classes $A,B,C$ covering all sixteen labels, with all three successive leading blocks of rank one. Write $\rho=m/3$ for the maximum cycle mean. Every active row and column has a nonzero entry, so the three forward rectangles are full. The integer $m$ is positive since it is the weight of an extremal triangle.

**Theorem.** No such matrix exists. We use the [two-profile obstruction](dyadic-edges.md) at every height.

## 1. Normalization and internal poles

Work in the strict gauge where forward weights are $\rho$ and all other weights strictly below $\rho$. On each class the potentials differ by integers, by comparing the weights of edges from a common predecessor. Thus every internal weight is integral and has absolute value strictly below $m/3$. Moving the potentials by class constants allows us to distribute the total weight $m$ among the three forward blocks in any integer amounts summing to $m$. In these gauges all potential differences are integral, so all arguments can be made in the original valuation field. None changes the internal weights.

Two different classes cannot have internal poles. Otherwise rename the cycle so that $a_1\to a_2$ in $A$ and $b_1\to b_2$ in $B$ have positive weights $u,v$. Put all weight $m$ on the forward block $C\to A$. Choose any $c\in C$. In the principal determinant on these five labels the maximum possible weight is $m+u+v$. To attain it a permutation needs both internal positive edges and the edge from $c$ to $a_1$. It must avoid the three reverse negative contacts. The remaining rows $a_2,b_2$ and columns $b_1,c$ can only give the two edges $a_2\to b_1,b_2\to c$. Thus there is one highest-weight permutation, the forward five-cycle. Its determinant cannot vanish, contrary to the rank bound.

For $m=1$ the internal entries are automatically units. For $m\ge2$ first assume some internal pole, necessarily in just one class which we call $B$. Let $t$ be its maximum internal weight. Then $1\le t<m/3$. Write $N=\overline{2^t T[B,B]}$. This is a nonzero matrix with zero diagonal and $N_{ij}N_{ji}=0$.

## 2. Two regular classes

Use the following convention for leading coefficients, dividing out the chosen weights on the forward rectangles:
$$
A\to B:\ \alpha\beta^{\mathsf T},\qquad
B\to C:\ \gamma\delta^{\mathsf T},\qquad
C\to A:\ \epsilon\zeta^{\mathsf T}.
$$
Every coordinate of each profile is nonzero. Call a class regular if its internal entries are units, its internal reduction has rank one, and in a gauge making its internal reduction all ones one or both incident profiles are constant on the class.

Choose positive integers $h_A,h_C$ with $h_A+h_C=m-t$ and put $h_B=t$. Prescribe the weight on each forward rectangle ending in class $Y$ to be $h_Y$. Now multiply all columns of each class $Y$ by $2^{h_Y}$. The resulting matrix is integral, with reduction
$$
\begin{pmatrix}
0 &\alpha\beta^{\mathsf T}&0\\
0 &N&\gamma\delta^{\mathsf T}\\
\epsilon\zeta^{\mathsf T}&0&0
\end{pmatrix}.
$$
Indeed the reverse blocks have positive valuations $h_Y+h_Z$. This reduction has rank three plus the rank of the restriction of $N$ to $\gamma^\perp\times\beta^\perp$ for the ordinary dot products. The restriction cannot be zero. Otherwise $N=\gamma h^{\mathsf T}+\ell\beta^{\mathsf T}$ and the zero diagonal gives $N_{ij}=\gamma_i\beta_j(a_i+a_j)$ for $a_i=\ell_i/\gamma_i=h_i/\beta_i$. This has symmetric support, impossible for our nonzero $N$. Thus the scaled matrix preserves rank four.

Take $h_A=1$. In an integral factorization through a unit four-pivot the left and right factors reduce to spanning families. The row at $a\in A$ therefore reduces to $\alpha_a f$ and the column to $\zeta_a x$ for fixed factors. With unit lifts of coefficients this gives factors $\tilde\alpha_a f_0+2r_a,\ \tilde\zeta_a x_0+2s_a$ with $f_0 x_0$ even. Multiplication and division by two on $A$ show that the original internal reduction $G_A$ is of the form
$$
G_A=\alpha h^{\mathsf T}+\ell\zeta^{\mathsf T}.
$$
It has rank at most two and hence one. Indeed a reciprocal unit block with diagonal one over $k$ has rank one if every triangle product is one, by dephasing at one label. Otherwise the triple determinant $z+1/z$ at a product $z\ne1$ is nonzero. Gauge $G_A$ to $J$. Either $\alpha$ or $\zeta$ is now constant, since otherwise the image of $J$ in the tensor product of the quotients by these two lines would be nonzero. This proves regularity of $A$. Choosing $h_C=1$ instead proves regularity of $C$. Both choices are possible as $m-t\ge2$.

If there is no internal pole and $m\ge2$, take any nonregular class $B$, if it exists. Set $h_B=0$ and use the same matrix with $N$ replaced by $G_B$. The restriction is nonzero because its vanishing would prove regularity of $B$ by exactly the preceding rank-one argument. Again the other two classes are regular. Thus for every $m\ge2$ there are at least two regular classes.

## 3. Every regular class needs eight labels when $m\ge2$

Fix a regular class $A$ and an edge $b\to c$ on the opposite forward rectangle. Explicitly the other possibilities are treated by cycling the labels. For each of the other fourteen labels put $t_i=T_{bc}T_{ci}T_{ib}$. The exact moments
$$
\sum_i t_i=2q,\qquad \sum_i t_i^2=-2
$$
follow from the trace basis identities in [the common argument](dyadic-slopes.md#exact-and-divided-moments). For $i\in A$, $2^m t_i$ reduces to a fixed nonzero scalar times $\alpha_i\zeta_i$. The entries for $i$ in the other two classes are divisible by four after the same scaling. Indeed the only weight that survives there is an internal one, at most zero if all blocks are units, and otherwise at most $t$ with $m-t\ge2$.

Thus the nonzero list $\chi_i=\alpha_i\zeta_i$ on $A$ has zero sum and zero second elementary sum, the latter by taking half the difference of the squared sum and the sum of squares before reduction. If its values are all identical, divide the scaled list by a lift of the common nonzero residue. The entries are now $1+2a_i$ on $A$ and multiples of four elsewhere. The two elementary sums first imply $4\mid |A|$. The first exact moment modulo four then gives $\sum\bar a_i=0$. The exact square sum modulo eight now gives $8\mid |A|$, since both $\sum\bar a_i$ and $\sum\bar a_i^2$ vanish.

If $\chi$ varies, one incident profile is constant and the other varies. In the gauge making $G_A=J$, all sixteen columns on $A$ have common valuation within each column. After removing those scales there are just two projective residue profiles, one constant and the other proportional to the varying profile or its entrywise inverse. This last assertion uses reciprocity on the reverse rectangle. The direct two-profile obstruction in [the edge argument](dyadic-edges.md) says the varying profile has exactly two distinct entries as values. Thus $\chi$ takes exactly two distinct nonzero values. Its zero sum forces both multiplicities even. Its zero second elementary sum forces both halves even by injectivity of squaring. Each value occurs at least four times.

Either way a regular class contains at least eight labels. Two such classes leave none for the third, a contradiction.

## 4. The smallest height

Suppose now $m=1$. The internal blocks are all units. To establish two regular classes, move the pole to $A\to B$ and multiply the $B$ columns by two. The reduction has block rows
$$
(G_A,\alpha\beta^{\mathsf T},\zeta^{-1}(\epsilon^{-1})^{\mathsf T}),\qquad
(0,0,\gamma\delta^{\mathsf T}),\qquad
(\epsilon\zeta^{\mathsf T},0,G_C).
$$
It has rank three or four. In rank four the one-power factorization above makes $B$ regular. In rank three, any combination of $A$ rows killing $\alpha$ restricts on the $A$ columns to a multiple of $\zeta^{\mathsf T}$. Indeed the $B$ rows supply a dimension supported on $C$, the $C$ rows one more dimension on projection to $A$, and any $A$ row a third by its $B$ entries. Thus $G_A=\alpha h^{\mathsf T}+\ell\zeta^{\mathsf T}$ and $A$ is regular. The column argument makes $C$ regular. Taking any nonregular class for $B$ proves that at least two classes are regular.

As before each weight list has zero sum and zero second elementary sum. These two statements use only that the other entries of the scaled fourteen-term list are even. A regular class with a varying profile would need at least eight labels as in Section 3. But the two-profile result also says that exactly eight columns carry the varying profile, all outside that class on a single neighboring class. That would leave no room for the third class. Thus the regular classes have both profiles constant and sizes divisible by four. Any two regular classes can be put in an integral gauge making their union all ones on reduction. By the ten-label bound in [the pivot argument](dyadic-pivots.md) their sizes must be four each. Label them $A,C$ and put the remaining eight labels in $B$. Take $G_A=G_C=J$, $\alpha=\delta=\epsilon=\zeta=1$ by normalizing the common profiles.

Write $D=G_B$ and $p=\beta^{-1}$. On an edge $a\to b$, the four terms with labels in $C$ are the only poles and have common leading coefficient $h=\beta_b\gamma_b$ after scaling by two. Divide the scaled list by a lift of $h$. Its four leading entries are $1+2a_i$ and its other entries are $2u_i$. Its sum is divisible by four and its square sum by eight. Reducing the first equality modulo four gives $\sum\bar a_i=\sum\bar u_i$. Reducing the second modulo eight gives $1+\sum\bar a_i+\sum\bar a_i^2+\sum\bar u_i^2=0$, so $\sum\bar u_i=1$. The original sum of the unit terms therefore reduces to $h$. Those from $A$ reduce to three ones, and the remaining seven to $\beta_b D_{bj}/\beta_j$ for $j\ne b$. Reinstating the diagonal gives
$$
Dp=\gamma.
$$
Thus $D$ cannot have rank one. Otherwise normalize it to $J$ and $\gamma$ is constant, making the size-eight class $B$ regular, already excluded.

The scaled matrix at the start of this section consequently has reduced rank three. Subtract the interpolant at a unit three-minor. The remainder is divisible by two and has rank at most one. For a row supported on $B$ annihilating $\gamma$ and a column supported there annihilated by $\beta$, the interpolant contributes a multiple of four because each outer factor is even. Dividing by two and reducing shows that $D$ restricted to $\gamma^\perp\times\beta^\perp$ has rank at most one, so $D$ has rank at most three. It must have rank three.

By the rank-three partition in [the pivot argument](dyadic-pivots.md) take a unit gauge with a partition $B=E\cup H$ such that all entries of $D$ incident with $E$ are one and the other block consists of ratios $d_i/d_j$ with at least two distinct $d$ values. Both parts are nonempty. For any pair in $B$, the sixteen unit products through the pair have zero sum and zero second elementary sum on reduction by tightness and its square analogue. The eight exterior terms occur in two groups of four identical entries, so the eight interior terms alone have these same vanishing sums. This remains true under regauging.

A pair in $H$ with different $d$ values gives two constant groups with distinct values, so both multiplicities are divisible by four and $|E|=|H|=4$. A pair across the partition in both orientations now gives $\sum d=\sum d^{-1}=e_2(d)=0$. Thus the monic polynomial of the four $d$ values is $X^4+\prod d_i$. They all coincide in characteristic two, the last contradiction.
