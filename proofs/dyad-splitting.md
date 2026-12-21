# Splitting the dyads of a critical matrix

Work over the characteristic-zero residue field. Let $N$ be the active matrix of a [strict leading witness](finiteness-status.md). Its rows and columns are nonzero. Put
$$
 D_i=N_{\cdot i}N_{i\cdot},\quad
 L(H)=\operatorname{span}\{D_i:i\in H\},\quad s(H)=\dim L(H).
$$
Use $r(H),c(H)$ for the ranks of the rows and columns indexed by $H$. If $N=XY$ is a full rank factorization, $D_i=X(Y_{\cdot i}X_{i\cdot})Y$. The [sandwich map](../lean/Sic4/DyadBridge.lean) is injective, so these two descriptions have the same span dimensions and the same direct splittings.

A split divides the labels into two nonempty parts with disjoint dyad spans. Here disjoint subspaces intersect only at zero.

## The factor bound

We need the two-factor case of [Lovitz and Petrov, Theorem 4](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/generalization-of-kruskals-theorem-on-tensor-decomposition/515357D904DD4AD1042F37BBCBC95B35). If a nonempty family cannot split then
$$
  r(H)+c(H)\le s(H)+1.
$$
We give the matrix argument used in [Lean](../lean/Sic4/DyadDecomposition.lean). It constructs a partition with the inequality on each part. Each part's span intersects the sum of all the others trivially.

First consider two matrices $A,B$ whose rows belong to $R,S$ and whose columns belong to $C,D$, respectively. Then
$$
 \operatorname{rank} A+\operatorname{rank} B
 \le \operatorname{rank}(A+B)+\dim(R\cap S)+\dim(C\cap D).
$$
Indeed, the stacked map $x\mapsto(Ax,Bx)$ has rank at least the sum of the ranks less $\dim(R\cap S)$. On its image the kernel of addition consists of pairs $(u,-u)$ with $u\in C\cap D$. This proves the [rank estimate](../lean/Sic4/DyadSylvester.lean).

Construct a binary tree. A leaf satisfies the factor bound. At each join the two dyad spans are disjoint. The empty family is allowed during the construction. We use a stronger [induction on a tree](../lean/Sic4/DyadGather.lean). For any $M\in L(H)$ we can collect a subfamily $U$ such that
$$
 M\in L(U),\quad L(U)\cap L(H\setminus U)=0,\quad
 r(U)+c(U)\le s(U)+\operatorname{rank} M,
$$
leaving a tree on the remaining labels. For a leaf choose the whole leaf if $M\ne0$, or the empty set if $M=0$. At a join write $M=A+B$ in the two spans and apply the assertion to each. In the union of the collected subfamilies the dyad dimensions add. The two factor dimensions lose exactly the dimensions of their respective intersections. By the rank estimate these losses compensate for the difference between $\operatorname{rank} A+\operatorname{rank} B$ and $\operatorname{rank} M$. The uncollected subfamilies still form a direct join.

Now insert $D_i$. If independent of the preceding span, it forms its own leaf. Otherwise collect the subfamily associated with $M=D_i$, of rank one. Inserting $i$ there changes no dimension. Indeed, each row and column of a sum of dyads lies in the corresponding factor span. A nonzero row and column of $D_i$ recover its factors up to nonzero scalars. The enlarged subfamily is a leaf. This completes the construction. The [nonempty leaves](../lean/Sic4/DyadFlatten.lean) cover each label exactly once since $D_i\ne0$. Given any initial split we can run this construction on each side, keeping all final parts proper.

## At least one split exists

Otherwise the factor bound on the whole set gives $s\ge4+4-1=7$. The moment bound gives $s\le7$. The [triangle argument](triangle-dyads.md) rules out this possibility. Hence a partition into proper parts exists.

## Counting the parts

Write $r_i,c_i,s_i,n_i$ for the two factor ranks, dyad dimension and number of labels in part $i$. The [moment and deletion estimates](row-deletion.md) give
$$
 r_i+c_i\le s_i+1,\qquad 2s_i+1\le n_i,\qquad
 1\le r_i,c_i\le3.
$$
The complement of each part has both ranks at least two. Every part carries both moments with arbitrary outer labels. For $k$ parts,
$$
 \sum_i(r_i+c_i)\le\left\lfloor\frac{16+k}{2}\right\rfloor,\qquad 2\le k\le5.
$$
If some $r_i=1$, deleting the corresponding rows leaves rank four, so $\sum r_i\ge5$. If no $r_i=1$, the sum is at least $2k$. The same holds for columns. For $k=3$ this gives a combined minimum ten, exceeding nine. For $k=4$ both sums are exactly five.

## A part with two independent factors on each side

We first show that no cover carrying both moments on every member can consist of sets each having row rank or column rank one. This [obstruction](../lean/Sic4/DyadShared.lean) allows overlapping sets. Each such set has identical outgoing neighborhoods or identical incoming neighborhoods. Therefore there are no internal edges, and an arc between two sets forbids every reverse arc. For example, with two sets of proportional rows, opposite arcs would give an opposite pair at their two targets by replacing the sources. With one of each kind, one direction is either complete or empty.

Choose a quadrangle $a,b,c,d$ and covering sets $A,B,C,D$ through its vertices. The rectangle $A\times B$ has rank one. Indeed choose any two rows $u,v$ in $A$ and two columns $x,y$ in $B$. The determinant of the minor on rows $u,v,b,c,d$ and columns $x,y,c,d,a$ is the product of the selected two-by-two determinant and $N_{bc}N_{cd}N_{da}$. To see this, if $N_{ca}\ne0$ the first two rows vanish in the last three columns. If $N_{ca}=0$, put rows $b,c$ and columns $c,d$ first. The resulting upper right block is zero, and $N_{ua}=N_{va}=0$ gives the same product. The five-row determinant vanishes. Rotate to obtain the other three rank-one rectangles.

In each set retain exactly those labels receiving an edge from the preceding set and sending one to the next. The four selected vertices remain. The consecutive rectangles are now full by rank one. The retained sets are disjoint, since overlap would give a loop or a digon. For any two consecutive steps, a discarded intermediate contributes zero to both moment sums of its original set. This contradicts the [four-rectangle exclusion](four-critical-rectangles.md).

Consequently some part has both ranks at least two. If $k=5$ every part has $s_i=1$, which is impossible. If $k=4$, each factor total is five, so the part with both ranks at least two has both ranks exactly two. Each other part uses at least three labels. Hence $n_i\le7$ and $s_i=3$ on this part. If $k=2$, each part is the complement of the other, so all four factor ranks are at least two. At least one part has $s_i\le3$ by the size bound, and then $s_i=3$ and $r_i=c_i=2$.

Thus a [mixed part](../lean/Sic4/DyadMixed.lean) with $(r,c,s)=(2,2,3)$ is unavoidable. The [last exclusion](mixed-plane.md) treats this part without assumptions on the other parts.
