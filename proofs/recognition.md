# Recognition by one symmetry

Let $v_1,\ldots,v_{16}$ be unit representatives of distinct equiangular lines in $\mathbb C^4$. Two configurations are equivalent if a unitary map carries one set of lines onto the other. The ordering and the phases of the representatives are immaterial.

**Theorem.** If a unitary map preserves the set and moves at least one line, the configuration is equivalent to the [reference array](../lean/Sic4/Example.lean). Its projective unitary group has order 48. A single antiunitary symmetry also suffices.

The proof below assembles the reductions. The links give the Lean proofs of the individual lemmas, including the polynomial eliminations.

## From angles to a permutation group

Write $P_i=v_iv_i^*$ and let $c$ be the common squared overlap. The trace Gram matrix $(1-c)I+c\mathbf 1\mathbf 1^T$ is invertible since $0\le c<1$. The projectors form a basis, and their sum has constant trace pairing $1+15c$ with every basis element. It equals $(1+15c)I$. Taking the trace gives $c=1/5$. In particular

$$
\sum_i P_i=4I,\qquad
\sum_i \operatorname{tr}(P_i X)P_i=\frac45(X+\operatorname{tr}(X)I).
$$

The second identity follows by testing the basis. See [the angle lemma](../lean/Sic4/Equiangular.lean) and [the frame identities](../lean/Sic4/Basic.lean).

A unitary $U$ preserving the set acts by conjugation on this basis. The trace of that action counts fixed lines. In matrix units it is $|\operatorname{tr} U|^2$. The kernel consists of scalars, as an operator commuting with the whole basis commutes with every matrix. We may therefore work in a finite permutation group.

By the [prime-order reduction](../lean/Sic4/OrderBound.lean), a nontrivial group contains a permutation of order two or three. The exceptional order-five case in that reduction uses the [spectral multiplicities](../lean/Sic4/FifthRanks.lean) and the [incompatible moment equations](../lean/Sic4/FifthObstruction.lean).

## Finding four lines with positive overlaps

Put $s=1/\sqrt5$. We seek a quartet with all six inner products equal to $s$ after rephasing.

**Order two.** Multiply the lift by a phase to obtain a Hermitian involution $W$. It [fixes no label](../lean/Sic4/Involution.lean), hence has trace zero and two eigenspaces of dimension two. The eight pairs split according to $\langle v_i,Wv_i\rangle=\pm s$. There are four pairs of each sign since the sum of these expectations is $4\operatorname{tr}W=0$. On a positive pair the two squared component norms are $p=(1+s)/2$ and $1-p$.

Choose one representative from each positive pair. Let $A,B$ be the Gram matrices of their positive and negative components. Both $|A_{ij}+B_{ij}|$ and $|A_{ij}-B_{ij}|$ equal $s$ for $i\ne j$. Each component frame is tight in its plane by the [half-frame identities](../lean/Sic4/InvolutionQuartet.lean). Thus $A^2=2pA$ and $B^2=2(1-p)B$. The [component comparison](../lean/Sic4/InvolutionCross.lean) and [four-pair lemma](../lean/Sic4/InvolutionRatio.lean) imply $B_{ij}=0$ for some pair of representatives. Then all four cross overlaps between their two orbits agree. Rephase one orbit to make them positive. Each internal overlap is already $s$, as required. See [the quartet construction](../lean/Sic4/InvolutionPositive.lean).

**Order three.** The [order-three reduction](../lean/Sic4/ThirdLift.lean) and [orbit partition](../lean/Sic4/ThirdPartition.lean) give one fixed line and five moving triples. Choose a lift $W$ fixing a unit vector on that line with $W^3=I$. The five phases $z_i=\sqrt5\langle v_i,Wv_i\rangle$, one per moving triple, have modulus one. Their first two power sums are $\sqrt5$ and $1$. Thus the first two elementary symmetric functions are $\sqrt5$ and $2$. Conjugation on the unit circle determines the remaining coefficients in terms of $p=\prod_i z_i$:

$$
\prod_i (X-z_i)=X^5-\sqrt5 X^4+2X^3-2pX^2+\sqrt5 pX-p.
$$

The extra step is to determine $p$. The [distance identities](../lean/Sic4/ThirdDistance.lean) and [mixed moment](../lean/Sic4/ThirdMixed.lean) supply the constraint used in the [Laurent sum](../lean/Sic4/ThirdProduct.lean). The [moment evaluation](../lean/Sic4/ThirdMoment.lean) gives $40(p^2-1)/3=0$, and the [sign argument](../lean/Sic4/ThirdSign.lean) excludes $p=-1$. The [resulting polynomial](../lean/Sic4/ThirdRoots.lean) vanishes at $1$. Choose the triple with this phase and represent it by $v,Wv,W^2v$. Its internal overlaps are $s$. Its overlaps with the fixed vector are equal and can be made positive by a common phase.

## Completing the quartet

A positive quartet has Gram matrix $(1-s)I+s\mathbf 1\mathbf 1^T$, so it is a basis. For every other line the four overlaps with this basis determine its representative. Their moduli are $s$. After removing this common factor the [quartet frame equations](../lean/Sic4/QuartetFrame.lean) and [saturation lemma](../lean/Sic4/QuartetSaturation.lean) constrain the four phases. The [quartic identity](../lean/Sic4/QuartetPolynomial.lean) identifies their possible permutations up to phase. The [matching argument](../lean/Sic4/QuartetMatch.lean) gives one completion up to equivalence. The [classification lemma](../lean/Sic4/ThirdClassification.lean) identifies it with the reference configuration, whose [unitary permutation group](../lean/Sic4/ExampleOrbit.lean) has order 48 and whose [Weyl orbit](../lean/Sic4/ExampleWeyl.lean) contains all sixteen lines.

For an antiunitary symmetry, its square is unitary. If the square moves a line, the preceding argument applies. Otherwise the [antiunitary fixed-point argument](../lean/Sic4/AntiClassification.lean) gives at least four fixed lines. All their triple traces are real because the symmetry conjugates the traces. Rephasing against one line makes the quartet real. The [real-sign reduction](../lean/Sic4/RealSign.lean) and [mixed-sign obstruction](../lean/Sic4/MixedObstruction.lean) then give a positive quartet.

This proves the recognition theorem. The [classification](unrestricted.md) gives a nonidentity unitary permutation for every configuration, as predicted by the [equivalence](../lean/Sic4/Main.lean).
