# Singular biforms and a lifting test

Let $P_i=y_i x_i$ be the $n^2$ trace-one dyads of the [reconstruction theorem](reconstruction.md). In this proof $k$ is algebraically closed, $2n(n+1)$ is invertible, $d=n/(n+1)$ and $c=1/(n+1)$. Write $r$ for the dimension of the infinitesimal deformations of the dyads that preserve these conditions, modulo simultaneous infinitesimal conjugation.

**Theorem.** The space of bidegree $(2,2)$ forms singular at every pair $([x_i],[y_i])$ has dimension

$$
\frac{n^2(n-3)^2}{4}-1+r.
$$

In particular, at least three independent forms exist in dimension four. We call their values after polarization on pairs of dyads *stresses*.

## The weighted moment equation

Introduce weights $w_i$ and put

$$
\sum_i w_i y_i^a y_i^b (x_i)_s (x_i)_t
=d(\delta^a_s\delta^b_t+\delta^a_t\delta^b_s).
\tag{1}
$$

The inputs are trace-one dyads together with weights near one. Partial trace gives $\sum_i w_iP_i=nI$. Test the frame operator in (1) on $P_j$ and subtract $c$ times that sum. This gives

$$
\sum_i w_i(\operatorname{tr}(P_iP_j)-c)P_i=dP_j .
$$

Since the dyads are a basis, comparison first gives $w_j=1$, then all the pairwise trace conditions. Conversely those conditions imply (1) by the frame identities. The same argument works over the dual numbers and over local Artinian lifts since the basis determinant stays a unit.

The input dimension is $n^2(2n-1)$, since each dyad varies in dimension $2n-2$. The kernel of the derivative has dimension $n^2-1+r$. Indeed the joint stabilizer in the matrix algebra consists of the scalars. The output dimension is $\binom{n+1}{2}^2$. Subtracting the derivative rank gives the dimension in the theorem.

To identify this cokernel dual, write its test as a polynomial $Q(x,y)=B(yx,yx)$, with the coefficient tensor of $B$ separately symmetric in the two row and the two column slots. Such a representative is unique because 2 is invertible. Differentiating the weights tests the values of $Q$. Differentiating the dyads tests the projective derivatives, and the missing scalar derivatives vanish by homogeneity. The conditions are exactly

$$
B(P_i,v x_i)=B(P_i,y_i u)=0
$$

for all columns $v$ and rows $u$. This also proves $B(I,Z)=0$: multiply the coefficient of $v^b$ in the first equation by $y_i^l$ and sum in $i$. Equation (1) gives $2d$ times the mixed contraction of the coefficient tensor with free indices $b,l$. Thus the contraction vanishes.

## The stress equations at three

Now let $n=4$ and $\operatorname{char} k=3$. Put $G_{ij}=x_i y_j$, $H_{ij}=B(P_i,P_j)$ and $Y=G\circ H$ with entrywise product $\circ$. The matrix $H$ is symmetric, hollow and has zero row sums. The frame identity gives

$$
B(R,S)=\sum_{ij} H_{ij}\operatorname{tr}(P_iR)\operatorname{tr}(P_jS).
$$

Antisymmetrizing the two row slots shows that separate symmetry is equivalent to

$$
\sum_{i<j} H_{ij}(y_i\wedge y_j)(x_i\wedge x_j)=0.
\tag{2}
$$

The differential conditions reduce to $GY=YG=0$ by the full ranks of the row and column factors. Conversely these equations give the zero row sums from the diagonal, so the displayed form recovers the prescribed values $H$ by the trace Gram $-I-J$. Thus (2) and the two matrix products characterize the stress space. They imply the equilibrium equations because $\sum_j H_{ij}P_j$ annihilates $y_i$ on the right and $x_i$ on the left.

For computation, the exterior dyads in (2) span the 36-dimensional endomorphism space of the second exterior power. A linear functional vanishing on them would give a linear combination of two-by-two minors vanishing on every matrix $\sum t_iP_i$, by expansion in the $t_i$. The minors are linearly independent by their monomials. Consequently one can test (2) by pairing with the same dyads. The entries of this pairing matrix are products of opposite two-by-two minors of $G$.

The [finite-field routines](../checks/field81.py) add the row sum times the corresponding original row or column to the differential conditions. This gives the same kernel. Indeed write $d_i=\sum_jH_{ij}$. Partial trace of (2) gives $\sum d_iP_i=\sum H_{ij}P_iP_j$. The modified equations make the right side $-\sum d_iP_i$, so the basis property forces every $d_i=0$.

## An obstruction modulo nine

For an array defined over a finite extension of $\mathbb F_3$, take the unramified lift of its field and work modulo nine. The coefficientwise cube gives the Frobenius image of the array in the residue field. To lift this image, choose any lifts of the original rows and columns and cube their coordinates. The residual of (1) at weights one is divisible by three. Dividing by three and reducing gives a vector defined modulo the image of the derivative, since changing a lift changes the divided residual by a derivative. Using unnormalized representatives is harmless here. Their scalar corrections are absorbed by the weights.

Write a singular form at the original array as $Q=\sum_m d_m m$ on the sorted monomials $m=y^a y^b x_s x_t$ with $a\le b$, $s\le t$. Denote the corresponding target entries of (1) by $E_m$. Pairing the divided residual with the cubed coefficients gives

$$
\sum_i e_3\big((d_m m(x_i,y_i))_m\big)
-e_3\big((d_m E_m)_m\big)
+\sum_a d_{aa,aa}^3 ,
$$

where $e_3$ is the third elementary symmetric polynomial. Indeed each list has sum zero modulo three. Newton's identity reduces its sum of cubes divided by three to $e_3$. The target correction $(E_m^3-E_m)/3$ reduces to one for $8/5$ and to zero for $4/5$ and zero. These pairings vanish for every singular form exactly when a correction modulo nine exists, by linear duality and the equivalence in (1).

The [reference certificate](../checks/stresses.py) checks the rank 97 of the moment derivative, the three independent stresses and the vanishing of the three obstruction coordinates for two Frobenius-related choices in $\mathbb F_{81}$. Lifting to higher precision requires further conditions.
