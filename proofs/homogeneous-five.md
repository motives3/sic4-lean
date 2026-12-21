# A homogeneous five-set

Suppose two labelled complex SICs in dimension four have the same squared triple products at a single mark. Color a triangle negative if its cyclic triple product changes sign, positive otherwise. [Dephasing at the mark](square-rigidity.md#from-squares-to-signs) makes this a coloring of unordered triples in which each quartet has an even number of negative faces.

**Theorem.** Some five labels have all ten triangles of the same color. The proof uses the geometry of the lines as well as the parity rule. [FaceFive](../lean/Sic4/FaceFive.lean) gives the Lean statement.

## An incidence count

Suppose there is no such five-set. For each triangle $t$ let $U_t$ consist of the outside labels extending it to a quartet of its color. Write $n_t=|U_t|$.

For distinct $x,y\in U_t$ the triangles $\{x,y,i\}$ for $i\in t$ all have the same color, by parity on $\{x,y,i,j\}$ with $i,j\in t$. This color must be opposite to that of $t$, or $t\cup\{x,y\}$ would be homogeneous. Parity also gives the opposite color on every triple in $U_t$. Hence $n_t\le 3$, since four such labels and a vertex of $t$ would give an opposite five-set. If $n_t=3$, then $U_t$ is itself a triangle with $U_{U_t}=t$. Call triangles with three extensions *tight*. This [involution](../lean/Sic4/TightFace.lean) gives the same number $T$ of tight triangles in each color.

Fix one color. Write $N$ for its triangle count, $Q$ for its homogeneous quartet count and $d_e$ for its triangle degree on the pair $e$. Put $A=\sum_t n_t=4Q$, summing over triangles of that color. For each such triangle,

$$
\sum_{e\subset t,\ |e|=2}d_e=16+2n_t.
$$

The triangle contributes three and each of the thirteen other vertices contributes one or three. [Summing](../lean/Sic4/TightFaceCount.lean) gives $\sum_e d_e^2=16N+2A$ and $\sum_e d_e=3N$. No triangle can have all three degrees equal to seven. The displayed sum is even for its own color, and the opposite degrees are $14-d_e$. Thus at least $560/14=40$ edges have degree different from seven. It follows that

$$
40\le\sum_e(d_e-7)^2=2A-26N+5880,
\qquad 13N-2920\le A\le 2N+T.
$$

Adding the bounds for the two colors gives $T\ge160$ since their triangle counts sum to $560$.

Take the negative color and let $R$ be the number of negative quartets with at least three tight faces. Counting incidences of tight faces with negative quartets gives $3T\le 2Q+2R$. If no two of the $R$ quartets shared a tight face, we would have $3R\le T$, hence $7T\le 6Q$. Using $4Q\le 2N+T$ gives $11T\le 6N$. But $11N\le2920+T$ would then imply $115T\le17520$, contradicting $T\ge160$. So [two different such quartets share a triangle](../lean/Sic4/TightFaceGlobal.lean).

## Tight negative triangles

For a tight negative triangle $t$, dephase the two Gram matrices at a vertex of $U_t$. The sign relations above give identical entries within $U_t$ and across $U_t\times t$, and opposite off-diagonal entries within $t$. The three vectors of $U_t$ are independent by strict diagonal dominance, since $2/\sqrt5<1$. After identifying their spans unitarily, corresponding vectors of $t$ have identical projections onto that span. Each residual Gram matrix has rank at most one. Thus the difference on $t$ has rank at most two.

Its diagonal vanishes and its off-diagonal entries are twice the original ones, so its determinant is $16\operatorname{Re}u_{ijk}$ for $t=\{i,j,k\}$. This proves [pure imaginarity](../lean/Sic4/FaceAnchor.lean). Three such faces in a quartet force the fourth, since

$$
u_{aij}u_{ajk}u_{aki}=u_{ijk}/125.
$$

Call a quartet *skew* if all its triple products are purely imaginary. The incidence argument has now produced two skew quartets sharing a triangle.

## A skew quartet has a unique extension of each face

Let $G$ denote the Gram matrix and set $C_{ij}=G_{ai}G_{ij}/G_{aj}$, a diagonal similarity. For a skew quartet $a,b,c,x$ its principal block has the form

$$
\begin{pmatrix}
1&1&1&1\\
1/5&1&p&q\\
1/5&-p&1&r\\
1/5&-q&-r&1
\end{pmatrix},\qquad p^2=q^2=r^2=-1/5.
$$

Its determinant is $2/5+p^2+q^2+r^2-(p-q+r)^2/5$. This equals $-4/25$ unless $r=p=-q$, when it equals $4/25$. Nonnegativity forces [the second case](../lean/Sic4/SkewChart.lean).

Suppose $y\ne x$ is a second extension. Set $z=C_{xy}$, $w=C_{yx}$ and $\alpha=(5z-3)/2$. The same signs apply to $y$. Multiplying the displayed block by the column

$$
(1-\alpha,\ -p(1-\alpha),\ p(1-\alpha),\ \alpha)^{\mathsf T}
$$

gives $(1,-p,p,z)^{\mathsf T}$. These coefficients therefore express column $y$ on the four basis columns of the rank-four matrix. Reading row $y$ gives $1=3(1-\alpha)/5+\alpha w$. Since $zw=1/5$, this simplifies to $3(z+w)=2$. Both entries are [integral at three](reduction-at-three.md), an impossibility after reduction. Thus [distinct skew quartets meet in at most two labels](../lean/Sic4/SkewUnique.lean). This contradicts the shared triangle above and proves the theorem.

The remaining [five-set exclusion](square-rigidity.md#the-remaining-case) uses the degree bounds for a genuinely different realization. Those bounds were unnecessary here.
