# Lifting the reference orbit at three

Let $V$ be a valuation ring of $\mathbb C$ with residue field $k$ of characteristic three. Fix a label $a$. We use the [row chart](reduction-at-three.md) $X_a$ with diagonal one, opposite products $1/5$, rank at most four and row $a$ equal to one. A physical chart comes from a set of sixteen unit vectors in $\mathbb C^4$ by diagonal similarity of its Gram matrix. All complex charts reduce at $V$.

The [reference matrices](../lean/Sic4/TernaryModelData.lean) over $k$ are formed from the four Walsh seeds with parameters $t,j$ satisfying

$$
j^2=-1,\qquad (t^2-2)^2=-1.
$$

Write $v_u(t,j)$ for the sixteen masked columns, $M_{uv}=v_u(t,-j)^{\mathsf T}v_v(t,j)/(t^2+3)$ and $C_x(u,v)=M_{xu}M_{uv}/M_{xv}$. A reference chart is $C_{e(a)}(e(u),e(v))$ for some permutation $e$. The two square roots are chosen independently.

**Theorem.** A reference chart has exactly one lift in $X_a(\mathbb C)$. It is physical precisely when $t^2-2$ is the residue of the positive real $\sqrt5$. For any physical input, agreement with a reference chart at a single place is equivalent to unitary equivalence with the standard SIC up to relabelling and phases. See the [fibre theorem](../lean/Sic4/TernaryReferenceFiber.lean) and [recognition theorem](../lean/Sic4/TernaryRecognition.lean).

## What a collision would imply

For a residue matrix $A$, put $C(x,z,y)=A_{xz}A_{zy}/A_{xy}$. Call $A$ rigid for the path equations if every skew function $h$ on ordered pairs satisfying

$$
\sum_z C(x,z,y)\big(h_{xz}+h_{zy}-h_{xy}\big)=0
$$

is a difference of vertex potentials. These coefficients are invariant under diagonal similarity.

Suppose two distinct matrices $G,H\in X_a(\mathbb C)$ reduce to $A$. Divide $H-G$ by a nonzero entry of largest valuation norm. Its residue after this division is a nonzero matrix $d$ with zero row $a$. This [choice of scale](../lean/Sic4/TernaryCollision.lean) works in any value group. Linearizing the opposite products gives $d_{xy}A_{yx}+A_{xy}d_{yx}=0$. The exact identity

$$
(H-G)G+H(H-G)=4(H-G)
$$

gives $dA+Ad=4d$ after division and reduction. Here the rank and reciprocity hypotheses imply the tightness identity even for complex matrices without Hermitian symmetry. Now $h_{xy}=d_{xy}/A_{xy}$ solves the displayed path equations, since $A^2=4A$. Rigidity and the zero row force $h=0$, a contradiction. This proves [uniqueness at every rigid residue](../lean/Sic4/TernaryLift.lean).

A permutation of labels that preserves all path ratios of a rigid reduction preserves the original complex chart after moving the anchor along with the labels. Indeed the reanchored and permuted matrix is another lift in the same chart. For physical matrices the [triple-product criterion](../lean/Sic4/Triple.lean) gives exactly a projective unitary permutation. The [symmetry transfer](../lean/Sic4/TernarySymmetry.lean) permits a permutation that moves the original anchor.

## The sixteen character systems

Only the explicit reference array is used here. On $L=(\mathbb Z/4)^2$ its paths are translation invariant by the [two known Weyl permutations](../lean/Sic4/TernaryModelAction.lean). Write $C(u,t')$ for the path from $0$ through $u$ to $t'$ in those coordinates. For each $t'$ the sum over $u$ is $4=1$ in $k$.

Subtract a vertex difference to make every row sum of $h$ zero. Indeed $16=1$ in $k$ and skew symmetry makes the sum of all row sums zero. For a character $\chi$ put

$$
v(t')=\sum_{x\in L}\chi(-x)h_{x,x+t'}.
$$

Skew symmetry gives $v(-t')+\chi(-t')v(t')=0$, and $\sum v=0$. Multiplying the path equation for $(x,x+t')$ by $\chi(-x)$ and summing over $x$ gives

$$
\sum_u \left(C(u,t')+\chi(t'-u)C(t'-u,t')\right)v(u)=v(t').
$$

In the second term the summation over the base point changes from $x$ to $x+u$ before the step variable is reversed. The [Fourier proof](../lean/Sic4/TernaryBlocks.lean) checks the change of variables, the mean and the signs. Adding the skew equation at $-t'$ and the zero sum produces a square homogeneous system with entries

$$
A_\chi(t',u)=C(u,t')+\chi(t'-u)C(t'-u,t')+
\chi(t')\,\mathbf 1_{u=-t'}+1.
$$

For $t^2=2+j$ we have $t^4=t^2+1$. The [data file](../lean/Sic4/TernaryCertData.lean) stores a left inverse for each of the sixteen matrices, one integer per row in base 81. A digit in base 81 has four ternary coefficients in the basis $1,t,t^2,t^3$. Lean checks [multiplication](../lean/Sic4/TernaryCertField.lean), the [chart entries against the Walsh vectors](../lean/Sic4/TernaryCertChart.lean) and each product of a left inverse with its matrix. The [kernel calculation](../lean/Sic4/TernaryCert.lean) then gives $v=0$ for every character. [Orthogonality](../lean/Sic4/TernaryFourier.lean) recovers the zero function in the chosen gauge.

The relation $t^9=-t$ and cubing show that the four roots for $t$ constitute a single Frobenius orbit. Changing $j$ alone transposes $M$ and reverses the paths. These operations preserve translation invariance and rigidity. Thus the computation covers [all parameter choices](../lean/Sic4/TernaryOrbit.lean), including the other sign of $j$. For any physical match the reference translation gives a nonidentity residue symmetry. The symmetry transfer and the [complex recognition theorem](recognition.md) prove standardness. Conversely the [complex model](../lean/Sic4/Example.lean) reduces to the stated reference chart at every place, with a permutation if the labels have been reordered.

## Existence and the sign

Choose complex roots $z,w$ lifting $t,j$, with $(z^2-2)^2=5$ and $w^2=-1$. This can be done at the specified place by choosing first the sign of $\sqrt5$, then those of the two outer roots. The [algebraic Walsh identity](../lean/Sic4/TernaryModelLiftShape.lean) gives a complex reciprocal matrix of rank at most four and the [lift](../lean/Sic4/TernaryModelLift.lean) respects the chosen row chart. Rigidity proves uniqueness. If the sign corresponds to $+\sqrt5$, $z$ is real and the two factors are Hermitian duals after normalization. The [unit vectors](../lean/Sic4/TernaryReal.lean) realize this chart.

To see why the other sign cannot occur physically, let $s=t^2-2$. Among all path ratios, $-s$ occurs and $s$ does not. For $s=j$ the first assertion uses the digit 20 at $(u,t')=((2,0),(0,2))$. For the second, the [sign calculation](../lean/Sic4/TernarySign.lean) verifies $(C(u,t')-s)^{80}=1$ at every entry. Translation and transposition give the full assertion. A physical match has already been proved standard. Reducing the actual complex standard model gives the same path set with $s$ equal to the residue of $+\sqrt5$. Since $s\ne-s$, this determines the sign.

## Period and counting

The [least entrywise Frobenius period](../lean/Sic4/TernaryExactPeriod.lean) is four. The fourth iterate fixes the parameters, while the second moves the path value $t+t^2$ at digit 12. Consequently every uniform period in the [descent theorem](reduction-at-three.md) is a multiple of four. By [classification](unrestricted.md), four works for all reductions of physical SICs. The question for arbitrary characteristic-three solutions remains open.

For fixed $V,a$ there are [exactly $16!/48$ labelled physical reference charts](../lean/Sic4/TernaryCount.lean). The 48 comes from the complex projective unitary group. Uniqueness of the lift ensures that reduction introduces no extra coincidences. [Cubing](../lean/Sic4/TernarySeparation.lean) exchanges the two signs, hence the reference set contains exactly $2(16!/48)$ labelled matrices. Each branch is a single orbit under relabelling with reanchoring. These counts concern the reference set. The [counting gap and word tests](odd-moments.md) give separate criteria for excluding further physical orbits.
