# Four critical rectangles and the maximal triangle

Let $G$ be a reciprocal Gram of size sixteen over a field with valuation ring $V$ containing $\mathbb Q$. Keep the [strict leading witness](finiteness-status.md) and absorb its diagonal gauge into $G$. Then $N=[\delta G]$, where $\delta$ is nonzero with residue zero, and every $\delta G_{ij}$ is integral. Brackets denote reduction modulo the maximal ideal.

**Theorem.** The active support of $N$ contains a directed triangle. If $v$ is the additive weight, positive at poles, and $\rho$ is the maximum cycle mean, then

$$
 \max_{i,j,k\ \mathrm{distinct}} v(G_{ij}G_{jk}G_{ki})=3\rho.
$$

The [Lean proof](../lean/Sic4/PoleTriangle.lean) also excludes a configuration that can occur as a proper subgraph in a proposed component decomposition.

## The four classes

Suppose $A,B,C,D$ are disjoint nonempty classes with zero internal blocks in $N$. Assume the four consecutive rectangles around the cycle are full of rank one. On each, write $N_{ij}=r_i v_j$ with nonzero factors, using $r_i$ on the outgoing side of a class and $v_i$ on its incoming side. Suppose also that on each class the weights $r_i v_i$ have vanishing sum and sum of squares. These conditions follow from the corresponding two-step moments restricted to the middle class by cancelling the common nonzero outer factors. We allow arbitrary chords and further labels. [Extraction](../lean/Sic4/PoleFourExtract.lean) keeps the same $G$ and $\delta$ for all classes.

Use the [compatibility condition and bordered difference](leading-rank-four.md) from the rank-three exclusion. The [Fourier argument](../lean/Sic4/PoleAdjacent.lean) gives a useful form of the obstruction. For two disjoint compatible classes $B,D$, no nonzero scalar $s$ can satisfy $[sG_{bd}]=r_b v_d$ for **every** $b\in B,d\in D$. In particular no consecutive pair can both be compatible.

## A minor with a free scale

Assume $A$ is incompatible. As in the three-class argument choose an integral $t\ne0$ so $E=[tG_{AA}]$ exists and is nonzero, with $[\delta/t]=0$. The [internal block lemma](../lean/Sic4/PoleBalance.lean) gives $i,i',j,j'\in A$ with $\Delta=\Delta_{ii'jj'}(E;r,v)\ne0$.

Fix $b\in B,c\in C,d\in D$. Take rows $i,i',b,c,d$ and columns $j,j',b,c,d$. For a nonzero $m$ with $m,\delta/m\in V$, use the multipliers

| Class | Row | Column |
| --- | --- | --- |
| $A$ | $t$ | $1$ |
| $B$ | $tm$ | $\delta/t$ |
| $C$ | $\delta$ | $\delta/(tm)$ |
| $D$ | $\delta$ | $1$ |

Set $P_l=[(\delta/m)G_{lc}]$, $Q_l=[\delta G_{cl}]$ for $l\in A$ and $z=[tmG_{bd}]$ whenever the displayed entries are integral. The [scaled matrix](../lean/Sic4/PoleSquareScale.lean) reduces to

$$
\begin{pmatrix}
 E_{ij}& E_{ij'}& r_i v_b &P_i&0\\
 E_{i'j}& E_{i'j'}& r_{i'} v_b &P_{i'}&0\\
 0&0&0&r_b v_c&z\\
 Q_j&Q_{j'}&0&0&r_c v_d\\
 r_d v_j&r_d v_{j'}&0&0&0
\end{pmatrix}.
$$

For instance, on a reversed consecutive edge $G_{ji}=\delta/(5\delta G_{ij})$ reduces to zero. On $D\times B$ the multiplier is $\delta(\delta/t)$, so even a critical chord disappears there. The determinant vanishes by rank. [Expansion](../lean/Sic4/PoleSquareCut.lean) and cancellation of $v_b r_d$ give

$$
 (r_b v_d)(v_c r_c)\Delta =
 z(r_iP_{i'}-r_{i'}P_i)(Q_j v_{j'}-Q_{j'}v_j). \tag{1}
$$

The left side is nonzero. We use this twice in the [chord argument](../lean/Sic4/PoleSquareObstruction.lean).

* **Consecutive failures.** If $G_{db}$ has a pole then $G_{bd}$ has zero residue. Equation (1) at $m=1$ has $z=0$, a contradiction. Thus every $G_{db}$ is integral. If $B$ also fails compatibility, rotate the four classes by one step and take $m=1$ in the rotated test. The new $Q$ is zero by integrality on $D\times B$. Hence each $G_{ca}$ must have a pole, since otherwise the rotated $z$ exists and (1) fails. Now every $G_{ac}$ reduces to zero. In the original test take $m=\delta$. Then $z$ exists by the global bound, and $P=0$, again impossible.
* **Opposite failures.** If $C$ also fails, rotation by two steps makes every $G_{bd}$ integral. Keep $c,i,i',j,j'$ fixed and take $m=1$. Both differences on the right of (1) are independent of $b,d$, and their product is nonzero. Hence $[tG_{bd}]=\lambda r_bv_d$ with one nonzero $\lambda$ for the entire rectangle. Multiplying $t$ by a lift of $\lambda^{-1}$ gives the forbidden scalar connection between $B$ and $D$, which are compatible by the preceding case.

Thus at most one class fails, leaving a consecutive compatible pair. This contradiction proves the four-class exclusion.

## Why a triangle is necessary

Suppose there is no triangle. The [short cycle lemma](../lean/Sic4/PoleCycles.lean) gives a quadrangle $p_0,p_1,p_2,p_3$. With indices modulo four the pivot $(N_{p_i,p_{j+1}})_{ij}$ is diagonal since chords would give either a triangle or a digon. Its four diagonal entries are nonzero. The rank bound implies

$$
 N_{xy}=\sum_i N_{x,p_{i+1}}\frac{N_{p_i,y}}{N_{p_i,p_{i+1}}}.
$$

Every active $x$ sends to some $p_{i+1}$ and receives from some $p_j$. The choices $j=i+1,i+2$ make a digon or triangle. If $j=i$, only term $i$ in the expression for $N_{xx}$ can survive. Indeed $p_{i+1}$ and $p_{i+2}$ cannot send to $x$, and $x$ cannot send to $p_i$. This contradicts the zero diagonal. Thus $j=i-1$, and both indices are unique. Grouping by $i$ gives [four independent classes](../lean/Sic4/PoleNoTriangle.lean) with full rank-one consecutive rectangles. All two-step walks between opposite classes pass through the prescribed middle class, so the global moments give both required local sums. This is the configuration just excluded.

Finally, any directed triangle in the leading support has all three scaled entries units. Multiplication cancels the diagonal gauge, and the scale contributes weight $-3\rho$. Every other triple has at least one scaled entry in the maximal ideal. Hence the displayed maximum is attained precisely on directed triangles, for the original Gram as well as for its regauging.
