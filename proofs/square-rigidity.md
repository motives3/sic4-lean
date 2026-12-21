# Reconstruction from marked squares

Let $v_1,\ldots,v_{16}$ be unit vectors in $\mathbb C^4$ with $|v_i^*v_j|=1/\sqrt5$ for $i\ne j$. Write $G_{ij}=v_i^*v_j$ and $u_{ijk}=G_{ij}G_{jk}G_{ki}$. Fix any label $a$.

**Theorem.** The array $(u_{aij}^2)_{ij}$ determines all sixteen labelled lines up to one unitary transformation. In particular, a permutation $\pi$ is induced by a unitary if and only if $u_{\pi(a)\pi(i)\pi(j)}^2=u_{aij}^2$ for all $i,j$.

The assertion compares realizations of one array. Classifying the possible arrays is a separate problem.

## From squares to signs

Let $H$ be the Gram matrix of a second realization. Rephase each family to make the entries in row $a$ positive. These rows then coincide, so equality of the marked squares gives

$$
H_{ij}=\sigma_{ij}G_{ij},\qquad \sigma_{ij}=\sigma_{ji}\in\{1,-1\},\qquad \sigma_{ii}=1.
$$

Thus every triple product changes by the sign $\epsilon_{ijk}=\sigma_{ij}\sigma_{jk}\sigma_{ki}$. The four triangle signs on a quartet multiply to one. Switching at a vertex, by negating one representative of the second family, reverses its incident edge signs and preserves all triangle signs. Call a set positive or negative if all its triangles have the corresponding sign. By switching the edges at a fixed vertex to that sign, we make every internal edge have that sign.

### The reference class

If the first family is equivalent to the [reference array](recognition.md), the second one is as well. Indeed the four-label test using real triple products is unchanged by signs. It remains to check the relative permutation of the two labellings of the reference array.

Use the reference indexing $0,\ldots,15$ for this check. Compose with a unitary symmetry to fix $0$, using transitivity. The permutation preserves the [squared chart entries reduced at three](../lean/Sic4/SquareModel.lean), since it preserves every squared triple and the normalizing factors depend only on coincidences of indices. For the resulting finite table $M$ the [entry comparisons](../lean/Sic4/SquareCode.lean) are as follows.

* $M_{ij}=M_{12}$ forces $i\in\{1,2,3\}$. A cyclic symmetry fixing $0$ therefore lets us fix $1$.
* $M_{1i}=M_{14}$, $M_{1j}=M_{18}$ and $M_{ij}=M_{48}$ force $i=4$. Apply this to the images of $4,8$.
* The pairs $(M_{1i},M_{4i})$ distinguish all labels other than $4$.

The normalized permutation is the identity. Undoing the compositions proves [labelled equivalence in the reference case](../lean/Sic4/SquareReference.lean).

### The remaining case

Suppose now that the first family is nonstandard and that no unitary takes each line to the corresponding line of the second family. Write $d_{ij}$ for the number of negative triangles on the pair $ij$. [One-edge recovery and its separation bound](one-edge.md#comparing-two-inputs) give

$$
5\le d_{ij}\le 9\qquad(i\ne j).
$$

There is a [homogeneous five-set](homogeneous-five.md). The [two local sign lemmas](signed-anchors.md) exclude a negative five-set and show that every positive quartet is a basis in each family, since all $d_{ij}$ are positive. Thus we must have a positive five-set.

Let $T$ be a negative triple and $U$ its set of extensions to negative quartets. The sum of the three degrees on $T$ is $16+2|U|$. The triple itself contributes three, and each of the thirteen exterior vertices contributes either one or three by four-set parity. Precisely the vertices of $U$ contribute three.

Switch the edges inside $T$ to negative. Each member of $U$ now sees a constant sign on $T$, so we may switch all edges between $T$ and $U$ to positive. Every edge inside $U$ is positive, since a negative one would yield a negative five-set with $T$. If $|U|\ge4$, four members of $U$ give bases with identical Grams. Aligning the bases by a unitary then identifies the two vectors at each label of $T$, as their overlaps with the basis agree. This contradicts the negative internal signs on $T$. Hence $|U|\le3$ and

$$
\sum_{ij\subset T}d_{ij}\le22\qquad(T\text{ negative}). \tag{1}
$$

## Six positive labels

Let $Y$ be six positive labels. Switch all its edges to positive and align the common vectors, using any four of them as a basis. For every exterior vertex, either its signs on $Y$ are constant or they split three against three. Indeed four equal signs identify that vertex up to sign, forcing all signs equal.

Fix $i\in Y$. The five vectors on $Y\setminus\{i\}$ admit a unique dependence up to scale, with no coefficient zero. Connect $j,k$ on these five labels when $i,j,k$ are one side of some three-three split. Applying the dependence to the exterior vector in both systems and adding or subtracting isolates the contributions of $j,k$. Their overlaps have the same modulus, so the two coefficient moduli agree.

This graph is connected. A component of size two would make its two vertices inseparable by every split, violating $d_{jk}\ge5$. If $j$ is isolated, it is always opposite $i$ on every nonconstant split, and for any other $k\in Y$ we get $d_{ij}=d_{ik}+d_{jk}\ge10$. This violates the upper bound nine. Any disconnected graph on five vertices has a component of size one or two.

For every deletion all five dependence moduli are therefore equal. By the cofactor formula all four-column minors of the $4\times6$ matrix have the same nonzero modulus, since any two four-subsets differing by one replacement lie in a common five-set. Make the first four columns the identity by an invertible linear map. The two remaining columns have entries of modulus one and all two-row minors of modulus one. Their four entrywise ratios are four points on the unit circle with every mutual distance one. Even three such points are impossible (at distance one from 1 the two choices are at distance $\sqrt3$). This excludes six positive labels and in particular rules out an unsplit exterior vertex at a positive five-set.

## Five positive labels

Let $Y$ now be a positive five-set. On every positive five-set with edges switched to positive, every exterior vertex sees two signs of one kind and three of the other. Four agreeing signs would force all five equal by the same basis argument, already excluded by the six-label case. Switch each of the eleven exterior vertices so its negative signs on $Y$ form a pair $E_x$. Write $m_{ij}$ for the multiplicities of the ten pairs. Let $b_i=\sum_{j\ne i}m_{ij}$, using $m_{ij}=m_{ji}$. On the anchor pairs we have

$$
\sum m_{ij}=11,\qquad 5\le d_{ij}=b_i+b_j-2m_{ij}\le9.
$$

In particular each multiplicity is at most six, since its copies never separate $i$ and $j$. `profiles` enumerates the nonnegative vectors with these bounds, sorted first by nondecreasing degrees and then by lexicographic minimality under permutations of tied degrees. There are 98 profiles, of which 48 have largest multiplicity two, and 50 have largest multiplicity three. The eleven exterior labels may be ordered by split pair in each case.

For any two vertices with negative-neighbor sets $N_i,N_j$, including no self-loops, put $h=|N_i\triangle N_j|$. The degree $d_{ij}$ is $h$ on a positive edge and $16-h$ on a negative edge. Indeed the endpoints contribute two to $h$ in the negative case. They are thereby excluded on complementation.

For anchor $i$, the neighbor set is $A_i=\{x:i\in E_x\}$. An exterior vertex $x$ has neighbor set $E_x\cup u_x$ for an unknown subset $u_x$ of the ten other exterior vertices. Enumerate each of the $2^{10}$ possible rows $u_x$. The following tests progressively restrict the row choices.

1. For the pair $ix$, the Hamming distance is $2+|A_i\triangle u_x|$.
   Enforce $5\le d_{ix}\le9$ on every such pair and (1) on every
   negative triangle with two anchors.
2. For $x,y$, require symmetric membership and use the Hamming distance
   $|E_x\triangle E_y|+|u_x\triangle u_y|$. Enforce the degree range
   and (1) for every negative triangle with one anchor. If $E_x=E_y$
   and $xy$ is positive then $x,y$ and their three common positive
   anchors are another positive five-set with positive edges. For each
   other exterior $z$, require
   $|E_z\setminus E_x|+1_{x\in u_z}+1_{y\in u_z}\in\{2,3\}$.
   This test uses just the two rows by symmetry.
3. Choose the vertex with the fewest remaining rows and branch over all
   those rows, intersecting every remaining domain with its compatible
   rows. At a leaf check (1) for every exterior negative triangle. Test
   every five-set for positivity by fixing one of its labels, switching
   its incident edges to positive, and checking the six triangle
   signs through that label. These suffice by four-set parity. For each
   positive five-set, switch each exterior vertex to see a positive
   edge to the fixed label and check that two or three of its other
   four edges to the set are negative.

The row search has 70,479 nodes over the 98 profiles. All 4,208 leaves are excluded, 3,848 by (1) and 360 by the last split test. Thus no positive five-set is possible. This contradicts the existence of a homogeneous five-set and proves the theorem.

## The finite check

Run the [integer verifier](../checks/signed_five.py) from the repository root with Python 3.10 or later.

```sh
python -B checks/signed_five.py
```

It needs only the standard library. Each output row gives the ten multiplicities in lexicographic pair order, the node count and the two leaf rejection counts. A surviving graph raises an exception. The final checks compare the profile distribution and all three totals against the values above.

The [Lean proof of the five-set theorem](../lean/Sic4/FaceFive.lean) supplies a homogeneous five-set for any signed comparison. The local sign lemmas, the degree-sum bound (1) and the splitting arguments are proved here and in [the anchor proof](signed-anchors.md). Only the final positive five-set enumeration uses Python. These steps lie outside the Lean proof.

## Consequences

Applying the theorem after relabelling proves the permutation criterion. Thus a nonidentity permutation preserving the marked squares, with the mark allowed to move, [characterizes the reference class](recognition.md).

Write $K$ for the field generated over $\mathbb Q$ by the raw triple products, $F$ for the field generated by the marked squares and $D$ for the field generated by the [directed edge products](edge-products.md). A proper inclusion $F\subsetneq K$ would give [a second labelled realization](../lean/Sic4/FlipMate.lean) of the same squares. Consequently $F=K$.

For $i\ne j$, the directed product $E_{ij}=125^7\prod_{k\ne i,j}u_{ijk}$ belongs to $K$. Conversely $u_{ijk}^{16}\in D$ by multiplying the three directed products on the triangle and dividing out the rational normalization. For any field embedding $\sigma$ of $\mathbb C$ into itself fixing $D(\mathrm i)$, the ratios of the images of the triples to the triples are sixteenth roots of unity. Successive self-compositions $\sigma^2,\sigma^4,\sigma^8$ bound their orders by eight, four and two, respectively. Indeed if a ratio $z$ has order dividing $2^m$ for $m\ge2$, then $z^{2^{m-2}}$ is fixed, so the new ratio $\sigma(z)z$ has order dividing $2^{m-1}$. Thus $\sigma^8$ acts by signs and fixes $F=K$.

For the [reverse argument](../lean/Sic4/IotaDescent.lean), suppose $\tau^2$ fixes $K$, where $\tau$ is a power of the embedding. Then $\tau(z)z=1$ for each ratio of $\tau$. If $z$ had order $2^m\ge4$, raising this equality to $2^{m-2}$ would give $-1=1$. Hence $\tau$ acts by signs and fixes $K$. We conclude that every such $\sigma$ fixes $K$. [Field descent](../lean/Sic4/PhaseDescent.lean) gives $D\subseteq K\subseteq D(\mathrm i)$. Thus [either $K=D$ or $K=D(\mathrm i)$ with degree two](../lean/Sic4/IotaDichotomy.lean).
