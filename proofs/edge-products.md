# Edge products and triangle phases

Fix an ordering of the sixteen lines and unit representatives. Write $u_{ii}=1$ and $u_{ij}=\sqrt5\,\langle v_i,v_j\rangle$ for $i\ne j$. Thus $u_{ij}u_{ji}=1$. Put

$$
t_{ijk}=u_{ij}u_{jk}u_{ki},\qquad
E_{ij}=\prod_{k\ne i,j}t_{ijk},\qquad
r_i=\prod_k u_{ik}.
$$

Repeated indices give $t_{ijk}=1$. Multiplication over all sixteen labels therefore gives the [power identities](../lean/Sic4/EdgePhaseProducts.lean)

$$
E_{ij}=u_{ij}^{16}r_j/r_i,\qquad
E_{ij}E_{jk}E_{ki}=t_{ijk}^{16}.
$$

Two labelled SICs with the same directed edge products have discrepancies $d_{ijk}=t'_{ijk}/t_{ijk}$ in the sixteenth roots of unity. Cancelling opposite edges gives

$$
d_{ijk}d_{ik\ell}=d_{ij\ell}d_{jk\ell}.
$$

The same identity holds for $t$ itself. After both systems have been dephased at $a$, the ratio of their Gram entries at $i,j$ is $d_{aij}$. If every discrepancy is a sign, every four-set has an even number of negative faces. The [sign proof](../lean/Sic4/TriangleSign.lean) assumes signs only on distinct triples. Equality of edge products alone leaves the larger group of possible discrepancies.

## Good edges

Call an edge good if no nonempty selection of its fourteen indexed terms sums to zero. Reversing an edge conjugates all terms, so this condition is independent of orientation. The [first moment](../lean/Sic4/Marked.lean) at a distinct pair is

$$
\sum_{k\ne i,j} t_{ijk}=2\sqrt5.
$$

Suppose a second array differs by signs and has the same first moments. The changed terms of the first array must sum to zero. If any change occurs, at least two terms change, and at least five remain unchanged since $2\sqrt5>4$. Thus at most nine can change.

On a good edge the two arrays agree on all incident triangles. If this holds on $ij$ and $jk$, then for each $\ell$ the face identity determines $t_{ik\ell}$ from $t_{ij\ell},t_{jk\ell},t_{ijk}$. Hence agreement propagates along paths. If the good edges connect the labels, all triangles agree. For two SICs with sign discrepancies this gives [unitary equivalence with the labels fixed](../lean/Sic4/GoodEdges.lean) by the [triple criterion](../lean/Sic4/Triple.lean).

## A field consequence

Let $F$ be any complex subfield containing the positive square root of five, all sixteenth roots of unity and the directed edge products. If the good edges connect the labels, [every triangle phase belongs to $F$](../lean/Sic4/EdgePhaseField.lean).

Indeed, let $\sigma$ be a field embedding of $\mathbb C$ into itself fixing $F$. Each ratio $\sigma(t)/t$ is a sixteenth root of unity by the power identities, so $\sigma$ fixes every ratio. Under composition of the embedding with itself the ratios square. The sixteenth iterate fixes all phases. If the square of an iterate fixes all phases, the iterate acts by signs. It preserves the first moments and face identities, so the path argument forces it to fix every phase. [Descending by squaring](../lean/Sic4/PhasePower.lean) proves that $\sigma$ fixes the phases.

Each phase is algebraic over $F$ since its sixteenth power lies there. [Field descent](../lean/Sic4/PhaseDescent.lean) now applies. To see why all conjugates are tested, extend each automorphism of the relative algebraic closure of $F$ to $\mathbb C$ using a transcendence basis. The fixed field inside the algebraic closure is $F$ in characteristic zero.

A [rank argument](sign-recovery.md) reduces the connectivity condition to two incident good edges. [Polarization](one-edge.md) reduces it to one good edge. Without any good-edge hypothesis, the [extension by the raw triples](square-fields.md#from-directed-edge-products) is cyclic of degree dividing sixteen over a field containing the directed edge products and the sixteenth roots of unity. The [marked-square reconstruction](square-rigidity.md) gives an independent proof of recovery without using good edges.
