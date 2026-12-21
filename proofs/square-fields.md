# The field of squares and the labelled fibre

[Reconstruction from marked squares](square-rigidity.md) gives $F=K$ by ruling out the second realization constructed below. Here we derive the bound and the consequences of a hypothetical proper extension independently of that exclusion. This keeps the [field argument](../lean/Sic4/FlipMate.lean) separate from the [finite graph check](../checks/signed_five.py).

Write $u_{ijk}=G_{ij}G_{jk}G_{ki}$ for the raw triple traces. The fields

$$
K=\mathbb Q(u_{ijk}:i,j,k),\qquad F=\mathbb Q(u_{aij}^2:i,j)
$$

do not depend on the choice of mark $a$. Indeed, the product $u_{aij}u_{ajk}u_{aki}$ equals $u_{ijk}$ times three nonzero rational opposite products. [Squaring this identity](../lean/Sic4/FlipBase.lean) gives the assertion for $F$. For every four-dimensional complex SIC,

$$
[K:F]\le 2.
$$

On any prescribed edge, one can choose a triple that generates $K$ over $F$. If $F\ne K$, exactly two labelled unitary classes realize the given marked square table, and every edge contains five to nine triples on which they differ. Their difference positions are exactly the triples outside $F$.

These statements use two notions of equivalence. Throughout the fibre calculation labels are fixed, and each individual vector may be multiplied by a unit scalar. In the global uniqueness question one also permits a permutation of the lines.

## The reference class

For the [reference array](../lean/Sic4/Example.lean) set $x=\sqrt{2+\sqrt5}$, $A=u_{049}^2$ and $B=u_{094}^2$. The [reference calculation](../lean/Sic4/FlipStandard.lean) gives

$$
AB=125^{-2},\qquad
125(A+B)=x(5-x^2),\qquad
125(A-B)=\mathrm i(x^2-3).
$$

Thus $A$ determines $B$ and $125^2(A-B)^2=2x^2-10$ determines $x^2$. The last two displayed identities recover $x$ and $\mathrm i$. Every Gram entry is in $\mathbb Q(x,\mathrm i)$, since the square of the coordinate normalizer is $(7-x^2)/20$. Hence the single value $A$ generates $K$ in this labelling. It follows that $F=K$ for every standard input.

## Comparing changes under field maps

Consider an embedding $\sigma:\mathbb C\to\mathbb C$ fixing $F$. Each raw triple changes by at most a sign. After dephasing at $a$, set $d_i=\sigma(G_{ai})/G_{ai}$. The [matrix](../lean/Sic4/RawPhaseGauge.lean)

$$
M=\operatorname{diag}(d)\,\sigma(G)\,\operatorname{diag}(d)^{-1}
$$

has the same marked row and column as $G$. Its entry ratio $M_{ij}/G_{ij}$ is $\sigma(u_{aij})/u_{aij}$. Rational opposite products force equal signs on opposite entries, so $M$ is Hermitian. This argument works even if $\sigma$ moves $\sqrt5$.

For a prescribed edge $ab$, let $A_\sigma$ be the set of third labels $j$ where $\sigma$ moves $u_{ajb}$. By [polarization](one-edge.md#polarizing-a-change), its indicator times $f_j=5G_{ja}G_{jb}$ is in the eigenspace

$$
5G^{\circ 2}v=8v
$$

where $G^{\circ2}$ denotes the entrywise square. The same holds for any other embedding $\tau$ and for the [symmetric difference](../lean/Sic4/FlipAction.lean) $A_{\sigma\circ\tau}=A_\sigma\mathbin{\triangle}A_\tau$. Each of these three sets has at most nine elements.

Suppose $F\ne K$. The input is nonstandard by the reference calculation. A nonzero restriction in this eigenspace has at least five elements, since equality at four would give a real quartet. The indicators of the intersection and the two differences are linear combinations of the three indicators above. For example,

$$
2\,1_{A\cap B}=1_A+1_B-1_{A\mathbin{\triangle} B}.
$$

Consequently any two nonempty change sets [must coincide](../lean/Sic4/FlipPieces.lean). If disjoint, their symmetric difference would have at least ten elements. If intersecting but distinct, one of the original sets would contain two disjoint nonempty pieces of at least five elements each.

## The degree bound

By [field descent](../lean/Sic4/PhaseDescent.lean), an algebraic element outside $F$ is moved by some embedding fixing $F$. Thus any nonempty change set on an edge consists of precisely the triples there outside $F$. A map fixing the whole list fixes every marked triple by [one-edge recovery](one-edge.md), applied to the comparison matrix $M$. Hence each edge has a nonempty change set whenever $F\ne K$.

Choose any marked triple $u\notin F$. Every embedding fixing $F(u)$ has to fix its whole edge list, hence every marked triple. Descent gives $K=F(u)$, so [the degree is at most two](../lean/Sic4/FlipQuadratic.lean). For a good edge the entire list is fixed by the first moment, and $K=F$.

## The two labelled classes

If $F\ne K$, choose $\sigma$ fixing $F$ and moving a marked triple. The matrix $M$ above satisfies $M^2=4M$, has diagonal one, and has rank four. Its columns divided by two have Gram matrix $M$. Orthonormal coordinates on their span give a [physical SIC](../lean/Sic4/FlipRealize.lean) whose marked raw table is $\sigma(u_{aij})$. It has the same squares and is inequivalent with labels fixed. The same embedding takes the new table back to the original.

Let $T$ be any other realization of the square table outside the original labelled class. At each edge let $A$ record its differences from the original, and let $B$ record the changes under $\sigma$ on the original. Applying $\sigma$ to the table of $T$ gives a comparison with change set $A\mathbin{\triangle}B$, since the entrywise ratios are signs. All three restrictions obey the same polarized equation based on the original matrix. This is the [simultaneous comparison](../lean/Sic4/FlipFiber.lean) needed for an independently chosen $T$. The preceding intersection argument gives $A=B$ on every edge. The marked triple tables of $T$ and the physical image agree, giving labelled equivalence. This proves [exactly two classes under the proper-extension hypothesis](../lean/Sic4/FlipMate.lean). The argument supplies no bound of two for the case $F=K$.

## From directed edge products

Let $E$ be a subfield of $\mathbb C$ containing all sixteenth roots of unity and all [directed edge products](edge-products.md). Its definition need not include $\sqrt5$. For all triples $u_{ijk}^{16}\in E$ because the phase scaling factors have rational sixteenth powers. Choose the generator $u$ over $F$ from a prescribed edge as above.

Every embedding fixing $E(u)$ acts on the raw triples by sixteenth roots of unity. Squaring the embedding squares the ratios because it fixes those roots. Once an iterate acts by signs it fixes $F$, and it fixes $u$, hence it fixes all of $K$. Descending from the sixteenth iterate by successive halvings and applying field descent gives [the single radical description](../lean/Sic4/FlipPower.lean)

$$
EK=E(u),\qquad u^{16}\in E.
$$

If $K=F$ the same argument gives $K\subseteq E$ directly. In general $E(u)$ is the splitting field of $X^{16}-u^{16}$ over $E$. The map $\sigma\mapsto\sigma(u)/u$ embeds its Galois group into the sixteenth roots of unity. Thus [the extension is cyclic of degree dividing sixteen](../lean/Sic4/FlipCyclic.lean).
