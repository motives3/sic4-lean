# Uniqueness of the complex SIC in dimension four

**Theorem.** Let $v_0,\ldots,v_{15}$ be unit representatives of sixteen distinct equiangular complex lines in dimension four. There are a permutation $\sigma$, phases $\lambda_i$ and a single unitary matrix $U$ such that
$$
 Uv_i=\lambda_i v^*_{\sigma(i)}
$$
for the reference vectors below. In particular every such set is Weyl–Heisenberg covariant.

This is a computer-assisted proof. The [full matrix certificate](anchor-certificate.md) and the [diagonal certificate](diagonal-certificate.md) give two ways to establish the separation estimate. Both use a common reduction of graph sums. The [Lean theorem](../lean/FullClassification.lean) proves the classification by the diagonal route, including the [graph calculations](graph-replay.md).

## 1. The setting

Use the inner product conjugate linear in the first variable. Write $G_{ij}=\langle v_i,v_j\rangle$, $q=\sqrt5$ and $Z=qG$. The reference vectors $v_i^*$ are obtained by acting on each of
$$
 (t,1,1,1),\quad (\mathrm i,t,1,-\mathrm i),\quad
 (\mathrm i,\mathrm i,t,-1),\quad (\mathrm i,1,-\mathrm i,t),
 \qquad t=\sqrt{2+q},
$$
by the four diagonal sign matrices with diagonal $(1,a,b,ab)$, $a,b\in\{1,-1\}$, and dividing by $\sqrt{5+q}$. These coordinates follow [Bengtsson, equations (32)–(33)](https://arxiv.org/abs/1103.2030), up to ordering and phases. See also [Appleby et al., §6, equations (55)–(56)](https://www.rintonpress.com/xxqic12/qic-12-56/0404-0431.pdf#page=13) for the Weyl–Heisenberg covariant case. The [reference array](../lean/Sic4/Example.lean) has squared overlaps $1/5$.

For clarity, the common squared overlap $c$ of the input is forced. The sixteen rank-one projectors $P_i=v_iv_i^\dagger$ have trace Gram $(1-c)I+cJ$, where $J$ is the all-ones matrix. Since $0\le c<1$, they form a real basis of the Hermitian matrices. Their sum has constant pairing with every $P_i$, so it is a scalar matrix. Taking the trace gives $\sum P_i=4I$ and $1+15c=4$. Thus $c=1/5$ and $G^2=4G$. The sixteen tensor squares have frame operator on the ten-dimensional symmetric square with trace 16 and squared Hilbert–Schmidt norm $16+240/25=128/5$. Equality in the trace inequality makes that operator $(8/5)I$. In particular
$$
 \sum_l G_{il}G_{lj}G_{kl}G_{lm}
  =\frac45(G_{ij}G_{km}+G_{im}G_{kj}).
 \tag{1}
$$
This holds with repeated endpoints as well. See [the angle proof](../lean/Sic4/Equiangular.lean) and [the local identities](../lean/Sic4/FlowLocal.lean).

## 2. What to compare

For three distinct labels put $p=(a,b,c)$, $\tau(p)=Z_{ab}Z_{bc}Z_{ca}$ and $x(p)=\Re\tau(p)$. Let $\Omega$ be the set of all $16\cdot15\cdot14$ such ordered triples. The central idea is to sum over $\Omega$ first and recover constraints on **each** triple afterwards.

A diagram has three distinguished vertices in order, and up to two auxiliary vertices. A directed arc contributes $Z_{ij}$ for the labels of its endpoints, with multiplicity. Fix the distinguished labels to be $p$, multiply the factors, and sum over all label assignments to the auxiliary vertices. The assignments are independent and may coincide with one another or the distinguished labels. The charge at a vertex is its outdegree minus its indegree. We use diagrams balanced at the auxiliary vertices. Write $h$ for the triple of remaining charges.

Use the finite lists in [triangle_flags.py](../checks/anchors/triangle_flags.py), specified in the [certificate](anchor-certificate.md#1-diagrams-and-gram-entries). For a charge $h$, let $F_h$ have these diagrams as rows and the elements of $\Omega$ as columns. Write $f_h(p)$ for a column, and add a star superscript for the reference configuration. Define the real symmetric matrix
$$
 C_h=\Re(F_h F_h^\dagger).
$$
It is positive semidefinite, since for real $u$ its quadratic form is $\sum_p |u^T f_h(p)|^2$.

**Gram lemma.** For the twelve charges in the [certificate table](anchor-certificate.md#1-diagrams-and-gram-entries), every input has $C_h=C_h^*$.

Here is the structure of the proof. Subtract the reference values. Vanishing of the five-by-five minors, (1) and the overlap conditions place the tuple of differences in a real linear space of dimension at most 539. In directions killing the reference columns the differences are positive semidefinite. The [Lean proof](../lean/FullClassification.lean) uses [one parameter vector for all twelve blocks](graph-replay.md). A bound on an approximate left inverse of the [637 diagonal measurements](diagonal-certificate.md) forces that vector to vanish. An alternative [full-matrix certificate](anchor-certificate.md) shows that the Frobenius norm of the compressed matrices exceeds the absolute trace for every nonzero combination of the 539 directions. Either argument uses positivity of the Hermitian realization.

## 3. From Gram matrices to a column expansion

Use the successive charges
$$
 h_0=(0,0,0),\quad h_1=(1,-1,0),\quad h_2=(1,0,-1),\quad h_3=h_0.
$$
For $h_1$ take the list at $h_2$ with the last two distinguished roles interchanged. The Gram lemma still applies, since the columns are simply reindexed. For $h_3$ reuse exactly the list for $h_0$.

On the reference configuration a group of 48 permutations partitions $\Omega$ into 70 orbits, each of size 48. Fix one representative $p_r$ in each orbit, in the same order for all four lists. Let $V_j$ be the 70 columns of $F_{h_j}^*$ at the representatives. Every reference column and its complex conjugate belong to the complex column span of $V_j$. Indeed the [reference check](../checks/anchors/reference.py) verifies the triangle actions of two generators and a permutation taking all triangle products to their conjugates. Equal triangle products give equal Gram matrices up to phases. To see this, the entrywise ratios $r_{ij}$ have modulus one and satisfy $r_{ij}=r_{0j}/r_{0i}$. Under a change of phases the auxiliary factors cancel and the entire column scales by one scalar determined by the three charges. These symmetry statements concern only the specified reference vectors.

It follows that for each $p$ there exist $c_j(p)\in\mathbb C^{70}$ such that
$$
 f_{h_j}(p)=V_jc_j(p),\qquad c_3(p)=c_0(p).
 \tag{2}
$$
To justify the use of **real** Gram matrices here, take any complex row $d^T$ killing $V_j$. For $F=F_{h_j}$, the sum
$$
 \sum_p\left(|d^T f(p)|^2+|d^T\overline{f(p)}|^2\right)
 = 2\sum_{u,v}\Re(d_u\overline{d_v})\,\Re(FF^\dagger)_{uv}
$$
vanishes on the reference. By the Gram lemma it vanishes on the input. All summands are nonnegative, so $d^T$ kills each input column. This proves (2) by linear duality. See [AnchorGram](../lean/Sic4/AnchorGram.lean).

## 4. Going once around a triangle

Fix $p=(a,b,c)$ and set $s_0=Z_{ab}$, $s_1=Z_{bc}$, $s_2=Z_{ca}$. For $j=0,1,2$ compare a row at $h_j$ with the row obtained by multiplying by the arc for $s_j$. Cancel a reverse arc when present, using $Z_{il}Z_{li}=1$ for distinct distinguished labels. Keep the pair if the resulting row is present at $h_{j+1}$. Denote the two row selections by $L_j$ and $R_j$. Then identically
$$
 R_j f_{h_{j+1}}(p)=s_j L_j f_{h_j}(p),\qquad
 R_j V_{j+1}=L_j V_j D_j,\quad
 D_j=\operatorname{diag}(s_j^*(p_r)).
$$
The three target matrices have respectively 145, 128 and 145 rows and all have column rank 70. The [rank check](../checks/anchors/reference.py) exhibits nonzero minors by reduction modulo 181. The diagonal matrices $D_j$ are invertible, so $L_jV_j$ is injective. In particular each $V_j$ has a complex left inverse. Applying it to the corresponding input column supplies the coefficients in (2), with the same inverse at the start and end. Inserting (2) gives $D_jc_{j+1}=s_j c_j$. Multiplying the three relations yields
$$
 (\tau^*(p_r)-\tau(p))\,c_0(p)_r=0\qquad\text{for each }r.
 \tag{3}
$$
Thus the expansion at charge zero uses only reference triples with the same phase. No common reference labelling across different input triples is needed. The [formal transfer](../lean/Sic4/AnchorBridge.lean) assumes the three tables with precisely these row relations, injectivity, the weight rows and their total. The three different row selections implement multiplication without requiring one diagram and all its successive products to lie in the same list.

## 5. Identification

Set $g=(q-1)/2$, $P(X)=X(X-g)(X^2-g)$ and
$$
 w_{ab}=7q-12-\sum_{k\ne a,b}x(a,b,k)^3.
$$
At charge zero the empty diagram and the two orientations of the cubed triangle with one free label give the row combination
$$
 w_{ab}=8q-12-\frac18\left(\Phi_{ab}+\Phi_{ba}\right),
 \qquad \Phi_{ab}=\sum_k (Z_{ab}Z_{bk}Z_{ka})^3 .
$$
These rows occur in the specified list. For $\Phi_{ab}$ take three copies of each arc $a\to b$, $b\to k$, $k\to a$, where $k$ denotes the sole auxiliary vertex and $c$ is isolated. The auxiliary indegree and outdegree are three and the total degree is nine. Reversing the diagram gives $\Phi_{ba}$. Cycling the distinguished vertices gives the two rows for $w_{bc}$. The empty diagram is the constant row one.

The sum includes both endpoints. Each contributes $q^3$. For the other labels use $4x^3=3x+\Re(\tau^3)$ and $\sum x=2q$ from $G^2=4G$. The formula applies also to $w_{bc}$. The [weight identity](../lean/Sic4/AnchorWeights.lean) fixes the normalization.

The reference satisfies
$$
 P(x(a,b,c))\big(w_{ab}-x(a,b,c)w_{bc}\big)=0. \tag{4}
$$
Indeed reference weights are $3(q-2)$ within a Walsh block and zero across blocks. Inside a block $x=1$ and on a triple meeting a block in exactly two labels $P(x)=0$. These facts are proved in [LinkWalsh](../lean/Sic4/LinkWalsh.lean) and [LinkBlock](../lean/Sic4/LinkBlock.lean). By (3), all nonzero terms of (2) at charge zero have the same $x$ as the input. Apply the two weight row combinations to (2) and take their linear combination as in (4). This proves (4) on every input triple. See [AnchorChain](../lean/Sic4/AnchorChain.lean).

Moreover, the inner product of the weight row with the empty row gives
$$
 14\sum_a\sum_{b\ne a}w_{ab}
   =14\cdot16\cdot9(q-2)>0
$$
by the Gram lemma and the reference weights. Thus some edge weight is nonzero. The [edge recognition theorem](edge-energy.md#propagation-of-a-nonzero-coefficient) now proves the claim. In brief, cyclic applications of (4) force $x=1$ whenever $w_{ab}\ne0$ and $P(x)\ne0$. All fourteen entries along that edge therefore lie in $\{1,0,g,\sqrt g,-\sqrt g\}$. Exactly two equal one. On such a triangle all three weights coincide and are nonzero. The [triangle lemma](edge-energy.md#real-parts-along-three-edges) then gives a positive quartet. By [positive quartet classification](../lean/Sic4/ThirdClassification.lean) the input is unitarily equivalent to the reference, allowing individual phases and relabelling. The same source gives Weyl–Heisenberg covariance and projective unitary group order 48 as consequences.
