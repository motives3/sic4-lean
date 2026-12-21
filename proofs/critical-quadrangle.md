# Why a critical quadrangle must exist

Let $N$ be the restriction of a [strict leading matrix](finiteness-status.md) to its active labels. We know that it has [rank four](leading-rank-four.md) and contains a [directed triangle](four-critical-rectangles.md). Write $x\to y$ for $N_{xy}\ne0$.

**Theorem.** The same $N$ contains a directed quadrangle. In particular a pole cannot have cyclically tripartite support, even with missing entries in the rectangles.

The [formal statement](../lean/Sic4/PoleQuadrangle.lean) starts with an infinite chart of normalized complex matrices. The pivot argument below works over any field. We use residue characteristic zero in the moment and Fourier arguments.

## A triangle and a rank-one remainder

Suppose there is no quadrangle. Choose a triangle $t_i\to t_{i+1}$ with indices modulo three. Set
$$
 A_i(x)=N_{x,t_{i+1}}/N_{t_i,t_{i+1}},\quad
 B_i(x)=N_{t_i,x},\qquad
 R_{xy}=N_{xy}-\sum_i A_i(x)B_i(y).
$$
The rows $t_i$ and shifted columns $t_{i+1}$ form a diagonal pivot. Adjoining two arbitrary rows and two arbitrary columns gives a zero determinant. The [Schur complement formula](../lean/Sic4/PoleTriangleResidual.lean) gives $R_{xy}R_{zw}=R_{xw}R_{zy}$ for all indices.

If $B_i(x)A_j(x)\ne0$, then $j=i+1$. Indeed $j=i-1$ gives a digon and $j=i$ gives a quadrangle through the other two triangle vertices. Thus $R_{xx}=0$. A nonzero $R_{xy}$ forces $R_{yz}=R_{zx}=0$ for every $z$.

For such an $R_{xy}$, choose nonzero $B_i(x)$ and $A_j(y)$. They exist since the column of $x$ and row of $y$ in $N$ are nonzero. We claim $j=i+2$. Otherwise every product $A_k(x)B_k(y)$ vanishes by the preceding rule, so $N_{xy}=R_{xy}\ne0$. Now $j=i+1$ would give the quadrangle $t_i,x,y,t_{i+2}$. In the remaining case $j=i$, the same quadrangle test forces $A_{i+1}(y)=B_{i-1}(x)=0$. Hence $N_{yx}=A_i(y)B_i(x)\ne0$, a digon.

[Assign color](../lean/Sic4/PoleTriangleColors.lean) $j$ to $x$ if $A_j(x)\ne0$ and color $i+1$ if $B_i(x)\ne0$. When both lists have entries, they agree and specify a unique color. If the first list is empty, the row of $x$ contains a nonzero residual entry. The rule $j=i+2$ at that entry fixes a unique $i$ in the second list. The argument with the roles reversed uses the column of $x$. Every nonzero summand in the expansion of $N_{xy}$ advances the color by one, including the residual term. Each color is represented by its triangle vertex.

The residual is nonzero since $N$ has rank four. Every nonzero residual entry goes between consecutive colors. Its vanishing two-by-two minors force all such entries into the same rectangle, say $U\times W$. Its nonzero entry and the corresponding triangle pivot witness a nonzero two-by-two minor of $N_{UW}$. For the remaining color $Z$, both $N_{WZ}$ and $N_{ZU}$ are outer products with no zero row or column, so they are full of rank one. This proves the [support reduction](../lean/Sic4/PoleTripartition.lean).

## The two large classes

Fix $z\in Z$ and two columns $w,w'\in W$ witnessing the minor. The two vectors on $U$ with coordinates $N_{zu}N_{uw}$ and $N_{zu}N_{uw'}$ are independent. Their coordinate sums vanish, as do the sums of all pairwise products, including squares. The global moments apply because every two-step walk from $Z$ to $W$ passes through $U$. The span is totally isotropic inside the orthogonal complement of the all-ones vector for the bilinear dot product. This complement is nondegenerate in characteristic zero. It has dimension at least four, giving $|U|\ge5$. Using the two rows of the minor gives $|W|\ge5$ by the [same argument](../lean/Sic4/PoleTripartiteSize.lean).

Write $N_{wz}=r_w v_z$ and $N_{zu}=r_z v_u$, with all factors nonzero. The two-step moments on $Z$ give $\sum r_zv_z=\sum (r_zv_z)^2=0$ and hence $|Z|\ge3$.

## A five-row test at the opposite class

Return to the common diagonal gauge $N=[\delta G]$. Choose $t$ integral with $E=[tG_{ZZ}]$ defined and nonzero and $[\delta/t]=0$, as in the [internal scaling argument](leading-rank-four.md). Let $M$ be the nonzero-determinant submatrix on rows $u,u'$ and columns $w,w'$ of $N_{UW}$.

Select rows $u,u',w,i,i'$ and columns $w,w',u,j,j'$ with $i,i',j,j'\in Z$. Multiply the rows by $\delta,\delta,\delta,t,t$ and the columns by $1,1,\delta/t,1,1$. The [reduced matrix](../lean/Sic4/PoleTripartiteCut.lean) is block diagonal with blocks $M$ and
$$
 H=\begin{pmatrix}
 0&r_wv_j&r_wv_{j'}\\
 r_iv_u&E_{ij}&E_{ij'}\\
 r_{i'}v_u&E_{i'j}&E_{i'j'}
 \end{pmatrix}.
$$
Indeed, the column multiplier $\delta/t$ kills every bounded scaled entry from the first three rows in column $u$. The edges from $W$ to $Z$ are critical, so the reversed unscaled entries reduce to zero by reciprocity. The remaining zero blocks follow from independence of $W$ and orientation. No reciprocal of an entry of $M$ is used.

The rank bound gives $0=\det M\det H$. But $\det H=-r_wv_u\Delta_{ii'jj'}(E;r,v)$. Thus all bordered differences vanish. The [balance lemma](../lean/Sic4/PoleBalance.lean) forces $Z$ to be a compatible triple. This step treats full and incomplete $U\times W$ by the same determinant.

## Counting both sides in one gauge

Normalize the outgoing profile of $Z$ to ones. The internal residue is $H_{ij}=k+(1-k)m_i/m_j$ for $m=(1,e^2,e)$, with $e^2+e+1=0$ and $15k(1-k)=4$. Set $w_i=r_iv_i$ on the triple. Its border equation gives
$$
 (H_{2i}-H_{0i})w_j=(H_{2j}-H_{0j})w_i.
$$
Since $H_{2i}-H_{0i}=(1-k)(e-1)/m_i$, this gives $w_j/w_i=m_i/m_j$. All labels of $U$ now have constant column profile on the triple. All labels of $W$ have profile proportional to $m$ by reciprocity. They count toward the [same endpoint bound](../lean/Sic4/PoleBothModes.lean). The [Fourier tail argument](fourier-endpoints.md) gives $|U|+|W|\le7$, contradicting the lower bound ten.

In this last obstruction, the classes need not cover the active labels. It suffices that the relevant two-step walks localize to their prescribed middle class and that the rectangle, minor and independence hypotheses of [the local theorem](../lean/Sic4/PoleQuadrangle.lean) hold.
