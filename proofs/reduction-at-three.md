# Reduction at three

Let $V$ be a valuation ring of a field $K$ with residue field $k$ of characteristic three. Fix one of sixteen labels $a$. Consider the chart

$$
X_a(K)=\{G\mid \operatorname{rank}G\le4,\ G_{ii}=1,\ G_{ij}G_{ji}=1/5\ (i\ne j),\ G_{ai}=1\}.
$$

**Theorem.** All entries of $G\in X_a(K)$ are units in $V$. Reduction gives an element of $X_a(k)$ of rank four. There is a positive integer $n$ such that over **every** field $F$ of characteristic three, every entry $x$ of every matrix in $X_a(F)$ satisfies $x^{3^n}=x$. The same $n$ works for all anchors.

The [integrality proof](../lean/Sic4/TernaryIntegral.lean) works in mixed and equal characteristic. The [period argument](../lean/Sic4/TernaryUniversal.lean) gives existence without a numerical value. In particular it leaves open whether the entries all lie in the field of 81 elements.

## The pole argument

The [extension lemma](../lean/Sic4/TernaryExtension.lean) lets us work over an algebraically closed valued field. The extended valuation reflects membership in the original valuation ring and induces an embedding of residue fields. The [strict scaling argument](finiteness-status.md#from-a-pole-to-a-strict-leading-witness) applies since $5$ is a unit. A nonintegral entry gives a leading matrix $N$. After removal of inactive labels, its rank is at most four, its support is oriented, each row and column has a nonzero entry, and its two moments vanish.

The proof of [global finiteness](finiteness-status.md) uses characteristic zero at two points. The local argument for three-label blocks uses distinct cube roots, and one dimension estimate divides by the size of a component. We give the replacements here.

### Local tests

The compatibility test for a class is a vanishing bordered minor. After the internal scale is removed, it gives a block of rank at most two. The [dyad bound](../lean/Sic4/PoleTwoDyads.lean) for a block of rank at most $d$ gives at most $d^2$ labels. Equality requires $d(d-1)(d-4)=0$ **in the field**. For $d=2$ this still excludes four labels. A compatible class with at least three labels is therefore a triple.

In characteristic three both border profiles give the same mode. The [ternary triple argument](ternary-triples.md) shows that each compatible triple has at most seven endpoints and two adjacent compatible triples are impossible. The five-row cuts apply without changing the rank bound.

* For [three full rectangles](../lean/Sic4/PoleRankFour.lean), every consecutive pair contains a compatible class. Two compatible classes would have to be adjacent. This excludes rank three even on a principal subsystem carrying both moments and having no inactive label.
* For [four full rectangles](../lean/Sic4/PoleSquareObstruction.lean), the two scale choices force at least one compatible class in each opposite pair. Again two compatible classes would be adjacent. The [cycle argument](../lean/Sic4/PoleTriangle.lean) now gives a triangle.
* Without a quadrangle, [triangle elimination](critical-quadrangle.md) leaves a cyclic tripartition with one nonzero two-row minor opposite a compatible triple. Each side of the minor needs at least five labels. Indeed the localized evaluations span at least a two-space and are totally isotropic. Four sites would force equality in the dimension bound below, although $4\ne0$ in $k$. The [two borders](../lean/Sic4/PoleBothModes.lean) give at least ten endpoints on the opposite triple. This proves that a quadrangle is present as well.

### The two exceptional sizes

Write $s$ for the dimension of a direct summand of the two-step matrices, and $h$ for its label count. The first and polarized second moments restrict to each summand. In $k^h$ the evaluation space of dimension $s$ lies in its own orthogonal complement. Thus $2s\le h$. At equality the all-ones vector belongs to the evaluation space by the first moment, so its squared length $h$ vanishes in $k$. See [the dimension estimate](../lean/Sic4/PoleMoments.lean).

A nonempty summand therefore has at least three labels. In a proper split each summand has at most thirteen. Equality $2s=h$ can occur only for $h=6$ or $12$. The [triangle argument](triangle-dyads.md) still gives a split because its seven-column bilinear form is nondegenerate whenever $2\ne0$. Refine the split until each part satisfies $r+c\le s+1$ for its two factor ranks $r,c$. The [deletion argument](row-deletion.md) still gives full rank after deleting any proportional row family, and likewise for columns.

Here is the [count](../lean/Sic4/DyadOddBudget.lean) with both exceptional sizes retained. At least one part has $r,c\ge2$ by the [shared-factor exclusion](../lean/Sic4/DyadShared.lean). Suppose no such part has $(r,c,s)=(2,2,3)$. Then every part with both ranks at least two has $s\ge4$, so it needs at least nine labels. Two parts cannot suffice. In a two-part split, a part with one factor of rank one leaves its complement of rank four on that side, hence on both sides by the [rank transfer](../lean/Sic4/PoleStability.lean). This would require $s\ge7$ on at most thirteen labels. Thus both parts would need nine labels each.

There must now be exactly three parts. The two smaller ones have at most seven labels between them, hence at most four each and $r=c=s=1$. The sum of the row ranks is at least five by deletion, as is the sum of the column ranks. The large part must have $r+c\ge6$ and $s\ge5$, requiring at least eleven labels since ten is not exceptional. This exceeds the budget of sixteen.

It follows that there is a [mixed plane](../lean/Sic4/DyadOddPlane.lean). The [mixed-plane proof](mixed-plane.md) excludes it using only moment identities, ranks and the local tests. The resulting [contradiction](../lean/Sic4/DyadOddExclusion.lean) rules out every pole. Reciprocity makes each entry a unit. The rank cannot increase under reduction, and the sixteen reciprocal dyads force rank at least four.

## Uniform descent

For a fixed field $F$ of characteristic three, an infinite chart would have some entry taking infinitely many values. Choose a sequence with distinct values there. In a nonprincipal ultrapower its inverse is transcendental over the constants, since every nonzero polynomial has finitely many roots. A valuation at that inverse yields a pole, contradicting integrality. This proves [finiteness over each field](../lean/Sic4/TernaryFiber.lean), including the algebraic closure of the prime field.

Entrywise Frobenius acts injectively on the finite chart. Some [positive iterate](../lean/Sic4/TernaryPeriod.lean) fixes the whole chart, so every coordinate is algebraic over the prime field. Embed the field generated by the entries of any one array into $\overline{\mathbb F}_3$. Minors show that its rank is unchanged under this passage. The period chosen for $X_0(\overline{\mathbb F}_3)$ therefore works over every field, and swapping the anchor with label zero proves the theorem.

## Physical inputs and the two normalizations

If $Q$ has diagonal $q$, $q^2=5$, opposite products one and $Q_{ai}=1$ for $i\ne a$, then $q$ is a unit. Set $d_i=Q_{ai}$. The matrix $G_{ij}=d_i Q_{ij}/(q d_j)$ lies in $X_a(K)$ whenever $\operatorname{rank}Q\le4$. Hence all entries of $Q$ are units. This [scaled version](../lean/Sic4/TernaryRaw.lean) requires only the anchor row.

On $\mathbb C$ a [place above three](../lean/Sic4/TernaryPlace.lean) exists by domination of the localization of $\mathbb Z$ at $(3)$. Fix any such place and write $j$ for the residue of the positive real $\sqrt5$. For a SIC use the chart obtained by diagonal similarity from its Gram. Let $G$ now denote the reduced chart and $T=jG$. The opposite off-diagonal entries of $T$ multiply to one. With $d_a=1$ and $d_i=j$ elsewhere, the further gauge $U_{ik}=d_iT_{ik}/d_k$ has all off-diagonal anchor entries equal to one. The reduction of $5\sqrt5\,\mathrm{tr}(P_xP_yP_z)$ equals $T_{xy}T_{yz}T_{zx}$. For a triple $(a,i,k)$ with $i,k\ne a$ it equals $U_{ik}$. All three matrices have rank four. These are the [physical identities](../lean/Sic4/TernaryPhysical.lean).

A Frobenius iterate sends $j$ to $j$ or $-j$. Doubling the common period fixes $j$ as well. The roots of $X^{3^{2n}}-X$ in $k$ form a [finite subfield](../lean/Sic4/TernaryDescent.lean) containing all three arrays for every physical input and every choice of anchor. For the [reference subset](reference-lifts.md) we know the exact period and the unique complex lift of each labelled point. By [classification](unrestricted.md), every physical input reduces to the reference branch. The classification of arbitrary solutions of the characteristic-three equations remains open.
