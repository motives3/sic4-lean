# Every strict leading matrix has rank four

Let $G$ be a reciprocal Gram of size sixteen over a field with valuation ring $V$ containing $\mathbb Q$. Its diagonal is one, its opposite off-diagonal entries multiply to $1/5$, and its rank is at most four. The residue field $F$ has characteristic zero. Write $[x]$ for reduction of an integral element $x$.

**Theorem.** For any [strict leading witness](finiteness-status.md), the leading matrix $N$ and the submatrix on its active labels both have rank four. In any full four-dimensional factorization of the latter, the dyads span a space of dimension at most seven.

The [Lean statements](../lean/Sic4/PoleRankFour.lean) include the implication from infinitely many normalized complex Grams. The proof uses no constraint on the value group beyond those in the witness.

## The three classes

Absorb the diagonal gauge in $G$. Then $N=[\delta G]$ for a nonzero $\delta$ in the maximal ideal. In the rank-three alternative, the active support is a [complete cyclic tripartition](../lean/Sic4/PoleThreeBlocks.lean) with nonempty classes $A,B,C$. Each forward rectangle has rank one. On each class write $r_i$ for the outgoing and $v_i$ for the incoming factor. Thus on $A\times B$ we have $N_{ij}=r_i v_j$ and similarly after cycling the letters. All factors are nonzero.

The vanishing two-step sums and sums of squares give, on each class,

$$
 \sum_i w_i=\sum_i w_i^2=0,\qquad w_i=r_i v_i.
$$

Indeed fix the two outer labels in the preceding and following classes. Each intermediate contribution is $w_i$ times the same nonzero factor. Thus each class has at least three labels. The [extraction lemma](../lean/Sic4/PoleExtract.lean) uses one common factorization per rectangle.

Call a class **compatible** if it has size three, its internal entries are integral, and the residue $H$ satisfies

$$
 \Delta_{ii'jj'}(H;r,v)
 = H_{ij}r_{i'}v_{j'}-H_{ij'}r_{i'}v_j
   -H_{i'j}r_i v_{j'}+H_{i'j'}r_i v_j=0
$$

for all choices of the four indices. The proof rests on two implications. Every consecutive pair has a compatible member. No consecutive pair can have two. This is impossible on a triangle.

## A five-row cut

Choose a nonzero scalar $t_A$ so that $D=[t_A G_{AA}]$ exists and has a nonzero entry. One can take the inverse of an internal entry of largest valuation magnitude. Then $t_A$ is integral by the diagonal condition, and $\delta/t_A$ has zero residue because the internal block of $N$ vanishes. Make the same choice $t_B$ with residue matrix $E$ on $B$.

Choose rows $i,i'$ in $A$, $k,k'$ in $B$ and one label $c$ in $C$. Choose columns $j,j'$ in $A$, $l,l'$ in $B$ and the same $c$. The first two pairs of row and column selections need not agree. Use the following multipliers.

| Class | Row multiplier | Column multiplier |
| --- | --- | --- |
| $A$ | $t_A$ | $1$ |
| $B$ | $t_A t_B/\delta$ | $\delta/t_A$ |
| $C$ | $\delta$ | $\delta^2/(t_A t_B)$ |

On a reverse edge $j\to i$ the ratio $G_{ji}/\delta=1/(5\delta G_{ij})$ is a unit. Thus every selected entry becomes integral. The [scaled submatrix](../lean/Sic4/PoleRescaledCut.lean) reduces to

$$
 \begin{pmatrix}
  D & r_A v_B^{\mathsf T} & 0\\
  * & E & r_B v_c\\
  r_c v_A^{\mathsf T} & 0 & 0
 \end{pmatrix}
$$

with the indicated restrictions on the blocks. Its determinant is zero by rank. [Expanding it](../lean/Sic4/PoleCut.lean) gives

$$
 r_c v_c\,\Delta_{ii'jj'}(D;r_A,v_A)
             \Delta_{kk'll'}(E;r_B,v_B)=0.
$$

All entries of the reverse rectangle cancel. Since the choices in $A$ and $B$ are independent, every difference vanishes on one of the classes.

Suppose this happens on $A$. The array $D_{ij}/(r_i v_j)$ has zero ordinary double differences, so its entries have the form $p_i+q_j$. If $[t_A]=0$, the zero diagonal gives $q_i=-p_i$, while the opposite products vanish. This forces every difference $p_i-p_j$ to vanish, contradicting $D\ne0$. Thus $t_A$ is a unit and the actual internal residue has rank at most two.

A [reciprocal block of rank at most two](../lean/Sic4/PoleTwoDyads.lean) has at most three labels. Indeed the trace Gram of the associated rank-one dyads is invertible. Four dyads in dimension two would be a basis. Their sum would then be $(8/5)I$ by pairing against that basis, contradicting its trace of four. This proves compatibility.

## Why adjacent compatible classes are impossible

On a compatible class, the two sums of the $w_i$ show that, up to scale, $1/w_i$ runs through $u=(1,e^2,e)$ for a primitive cube root $e$. Conjugate the internal block by the diagonal with entries $1/r_i$. The double differences and diagonal give

$$
 H'_{ij}u_j=f_i-f_j+u_j .
$$

Using the opposite products gives
$(u_i-u_j)^2+15(2(f_i-f_j)-(u_i-u_j))^2=0$.
Polarization at the three points shows that all slopes agree. Hence the [internal block](../lean/Sic4/PoleFourierForm.lean) has the form

$$
 H'_{ij}=k+(1-k)u_i/u_j,\qquad 15k(1-k)=4.
$$

The row version follows by transposition and inversion of the primitive root. For consecutive compatible classes $A,B$, choose unit lifts with residues $1/r_i$ on $A$ and $v_j$ on $B$. Multiply the first set by $\delta$. This [single diagonal similarity](../lean/Sic4/PoleAdjacent.lean) gives the two displayed Fourier blocks and constant cross blocks $1$ and $1/5$. The [endpoint bound and pairing argument](fourier-endpoints.md) rule out this six-label chart in an actual sixteen-label system.

## Consequence for the pole

Applying the cut to $AB,BC,CA$ excludes rank three. The active matrix has rank at most four by reduction of minors and at least three by its short cycle. Its rank is therefore four, as is the rank on the full index set. For a full factorization the two [dyad moments](../lean/Sic4/PoleMoments.lean) give $2s+1\le 16$ for the dimension $s$ of their span.

The [next step](four-critical-rectangles.md) forces a directed triangle in this rank-four matrix.
