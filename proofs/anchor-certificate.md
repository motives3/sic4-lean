# An integer certificate for the Gram lemma

This proves the finite step of [the uniqueness theorem](unrestricted.md). All vector norms are Euclidean. For a matrix or a higher-order array we use the Frobenius norm unless we write the operator norm explicitly. In particular an array of matrices is measured by summing the squares of **all** entries, including both halves of a symmetric matrix.

From the repository root run

```sh
python -B checks/anchors/separation.py --integer
```

The [verifier](../checks/anchors/separation.py) uses [two data files](../checks/README.md#three-anchor-certificate). Neither is assumed to contain a valid solution. The Gram lemma uses the identities and bounds checked below. The subsequent transfer argument also uses the specific common rows and weight diagrams in Sections 4 and 5 of the main proof.

## 1. Diagrams and Gram entries

Write $G$ for a unit Gram, $q=\sqrt5$ and $Z=qG$. As in the [main proof](unrestricted.md#2-what-to-compare), $F_h$ is the evaluation matrix on ordered triples of distinct labels and $C_h=\Re(F_hF_h^\dagger)$. Let $\Delta_h=C_h-C_h^*$, subtracting the value for the reference. The following table specifies the blocks used in the separation. The last two columns give the dimension of the real reference column space and the size of the compression.

| Charge | Diagrams $n$ | Rank $r$ | $n-r$ |
|---|---:|---:|---:|
| $(0,0,0)$ | 242 | 70 | 172 |
| $(1,0,-1)$ | 222 | 70 | 152 |
| $(1,1,-2)$ | 176 | 70 | 106 |
| $(2,0,-2)$ | 156 | 70 | 86 |
| $(2,1,-3)$ | 121 | 70 | 51 |
| $(2,2,-4)$ | 84 | 70 | 14 |
| $(3,0,-3)$ | 99 | 70 | 29 |
| $(3,1,-4)$ | 79 | 70 | 9 |
| $(3,2,-5)$ | 58 | 57 | 1 |
| $(4,0,-4)$ | 68 | 58 | 10 |
| $(4,1,-5)$ | 51 | 48 | 3 |
| $(5,0,-5)$ | 44 | 40 | 4 |

The routine [diagrams](../checks/anchors/triangle_flags.py) constructs a specific family of at most eleven directed edges, allowing parallel edges. Each auxiliary vertex has equal indegree and outdegree. With one such vertex the common degree ranges from three to five. With two such vertices the degrees range from three to four, and one to three parallel arcs go from the first to the second. The remaining auxiliary incidences go to or from the three distinguished vertices. For each unordered pair of vertices at most one direction is present. The arcs between distinguished vertices use the remaining budget or less. The code builds sixteen lists for indexing convenience and selects the twelve above. Completeness among diagrams of a given degree is immaterial.

For a Gram entry, glue the two diagrams at the three distinguished vertices with the second diagram reversed, keeping their auxiliary vertices separate. The result is balanced everywhere. First cancel opposite arcs **between distinguished vertices**, where $Z_{ij}Z_{ji}=1$ is guaranteed. Then impose distinctness by inclusion-exclusion. The unrestricted sum has coefficient one, each of three pairwise identifications has coefficient $-1$, and the identification of all three has coefficient two. These steps allow coincidences involving any auxiliary labels. Simultaneous permutations preserving the set of distinguished vertices and reversal of all arcs preserve the real part. This gives 11,792 distinct queries for the sixteen lists.

## 2. Linear space of possible differences

For a balanced adjacency matrix $A$ of total degree $d$ define
$$
 D_A=5^{\lfloor d/2\rfloor}\Re\big(H_A(G)-H_A(G^*)\big),\qquad
 H_A(G)=\sum_\ell\prod_{i,j}G_{\ell(i),\ell(j)}^{A_{ij}},
$$
where $\ell$ ranges over **all** assignments of the vertices and $G^*$ denotes the reference Gram. Suppose a query has degree $d$ after the initial cancellation. A term with a given identification has degree $c$ after deleting the resulting loops. Its contribution to the Gram difference is the inclusion-exclusion coefficient times
$$
 q^{d\bmod 2}5^{\lfloor d/2\rfloor-\lfloor c/2\rfloor}D_A.
$$
Indeed converting from $Z$ to $G$ costs $q^d$ even for edges that have become loops.

The [integer graph reducer](../checks/anchors/reduce_graphs.cpp) uses these rules on the unscaled sums and then applies the indicated degree scaling.

* A loop contributes one. An isolated vertex contributes 16.
* Remove $m$ pairs of opposite arcs between two vertices, multiplying by $5^{-m}$. Add a second term identifying the two vertices after the removal and multiplying by $1-5^{-m}$. This accounts for coincident labels.
* A vertex with indegree and outdegree one contracts by $G^2=4G$. With two of each, use the two matchings with coefficient $4/5$ each, by (1) of the main proof. The two contributions are both included even when they agree.
* Vertex permutations and transposition preserve the real part. A balanced graph with fewer than nine edges or fewer than three vertices gives zero difference. In fact the reductions decrease the degree or delete an isolated vertex. Every nonempty irreducible graph has at least three vertices, each of outdegree at least three. Constants cancel between the two inputs.

For each determinant record in [rank_rows.bin](../checks/anchors/rank_rows.bin) multiply a five-row, five-column minor by the recorded monomial and sum over all label maps. The determinant vanishes pointwise by rank at most four, even with repeated labels. All 120 terms have the same initial degree. The reducer checks balance and reconstructs their signed coefficients. The integer scaling makes a one-path contraction cost 4 or 20 and a two-path contraction cost 4 per matching. At degree at most 24, all integer sums fit in signed 64 bits. Before scaling, opposite-edge splitting has absolute coefficient sum one and eliminating a vertex costs at most 16. A nonconstant leaf retains at least three vertices out of at most seven. A bound for the full expansion is $120\cdot16^4\cdot5^{12}<2^{63}$. Intermediate edge multiplicities never exceed 24.

The [rational elimination](../checks/anchors/reduce_graphs.py) checks 11,158 independent rows in the dictionary of 12,395 graphs. Substituting these identities gives the entries of all selected $\Delta_h$ as linear combinations of just 541 variables. Two pairs of coefficient columns agree exactly, those numbered $(2076,2077)$ and $(2102,2103)$. Combining their variables by addition yields
$$
 (\Delta_h)_h\in\operatorname{im} M,\qquad
 M:\mathbb R^{539}\longrightarrow\bigoplus_h\operatorname{Sym}_{n_h}(\mathbb R).
 \tag{5}
$$
This only bounds the dimension from above. No independence of graph moments or completeness of the rank relations is used.

## 3. Reference columns and exact nullspaces

[reference.py](../checks/anchors/reference.py) works in the basis $1,q,t,qt$ and its multiples by $\mathrm i$, with $t^2=2+q$. It computes $4Z$ on the four sign orbits directly and checks the diagonal and off-diagonal moduli. It verifies the 70 orbits and conjugation action used in the main proof by exact triangle products. Evaluation sums use the common denominator $4^{11}$. For an overflow bound give $q,t,\mathrm i$ weights $5/2,5/2,1$ in the coefficient one-norm. The product rules are submultiplicative even with intermediate signs discarded. A numerator edge has norm at most 25, there are at most $16^2$ assignments and an extra basis vector costs at most $25/4$. Thus $16^2\cdot25^{11}\cdot25/4<2^{63}$. The final transfer check adds an edge only to the shorter diagram of a matched pair, of degree at most ten, with an extra padding factor four at most.

The three complex minor tests use $q,t,\mathrm i\mapsto27,36,19$ modulo 181. These images satisfy the defining relations. The basis is independent because $2+q$ has norm $-1$ over the rationals, and adjoining $\mathrm i$ doubles the degree of the real field. A nonzero reduced determinant certifies a nonzero complex determinant.

For each block let $A$ be the $n\times140$ real matrix of real and imaginary parts of the 70 representative columns. Its columns span the real and imaginary parts of all reference columns by the orbit argument. The [rank verifier](../checks/anchors/reference_rank.py) proves $\operatorname{rank} A\le r$ as follows. First use exact elimination on groups of at most four columns paired by conjugation. Where necessary check every minor of size $r+1$ vanishes modulo a sequence of splitting primes by checking the ranks at the four embeddings. A minor of the numerator matrix has all four coefficients divisible by each prime, since the four evaluations separate the coefficients. If the minor were nonzero, its absolute field norm would be at least the fourth power of the product of those primes. The verifier takes this product past a Hadamard bound valid for each embedding, using weights $1,3,3,9$ for the four real generators.

Write $D$ for the positive diagonal scaling from the witness, with entries powers of two at most $2^{16}$. Select $r$ columns of $DA$ and transpose to obtain $N$ of size $r\times n$. Let $B$ be the indicated square submatrix of $N$. The integer witness gives $X$ and $Y$ with denominators $2^{42}$ and $2^{40}$, of sizes $r\times r$ and $n\times(n-r)$ respectively. The verifier checks $\|X\|_F\le 2^{20}$, $\|Y\|_F\le 40$ and $|Y_{ij}|\le1$.

It evaluates $N_0$ by truncating the four field generators at 160 fractional bits using integer square roots. The coefficients before division by $4^{11}$ fit in signed 64 bits, so $\|N-N_0\|_F<2^{-80}$ even after the diagonal scaling. With $B_0$ the corresponding pivot matrix, the exact tests are
$$
 \|XB_0-I\|_F<1/4,\qquad \|XN_0Y\|_F<2^{-27}.
$$
Hence $\|XB-I\|_F<1/2$ and $\|XNY\|_F<2^{-26}$. In particular $B$ is invertible, so the selected rows of $N$ span all constraints. Correct only the pivot rows of $Y$ by adding $-(XB)^{-1}XNY$. This gives a real matrix $K$ with
$$
 A^TDK=0,\qquad \|K-Y\|_F<2^{-25}.                         \tag{6}
$$
Consequently $K^T D C_h^* D K=0$. On a physical input $K^TD\Delta_h DK$ is positive semidefinite.

## 4. A separating linear map

The witness supplies a $539\times539$ dyadic matrix $T$ of denominator $2^{96}$. For a real vector $v$ define
$$
 \Psi(v)=\operatorname{diag}_h\big(K_h^T D_h M_h(Tv) D_h K_h\big).
$$
Here the notation means a block diagonal matrix of total size 637. Write $\Psi$ also for the matrix of the linear map obtained by flattening the output, including both triangular halves. For any such map $L$ let $\ell(L)$ be its trace vector, with $j$-th coordinate $\operatorname{tr}L(e_j)$.

Section 5 constructs an integer approximation $R$ with denominator $2^{24}$ and verifies
$$
 \|R-\Psi\|_F<1/100,\quad \|R^TR-I\|_F<1/4,\quad
 \|\ell(R)\|_2<1/4.                                          \tag{7}
$$
It follows for every $v$ that
$$
 \|\Psi(v)\|_F\ge(\sqrt{3/4}-1/100)\|v\|_2,\qquad
 |\operatorname{tr}\Psi(v)|\le(1/4+26/100)\|v\|_2.
$$
For the second inequality use $\sqrt{637}<26$. A positive semidefinite matrix has trace at least its Frobenius norm. Therefore $\Psi(v)$ can be positive semidefinite only if $v=0$. [AnchorSeparation](../lean/Sic4/AnchorSeparation.lean) proves this implication with the squared bounds and two-by-two principal inequalities.

In particular $\Psi$ is injective, so $MT$ has rank 539. By (5), $\operatorname{im}(MT)=\operatorname{im}M$. The [parameter lemma](../lean/Sic4/AnchorRange.lean) formalizes this step. This justifies using the proposed change of parameters without assuming it is invertible. Every physical difference tuple equals $M(Tv)$ for some $v$, and its compression is positive semidefinite by (6). Hence $v=0$, proving the Gram lemma subject to (7).

## 5. Rounding and the final two integer comparisons

Here are details for checking (7) with [separation.py](../checks/anchors/separation.py). The integer run uses no floating-point matrix multiplications. The verifier forms its matrices in batches of at most twelve parameter columns.

* The high and low parts of $T$ encode numerators with a shift of 48 bits. For each query, clear its rational denominators. Multiply the resulting integer row by the integer numerators of $T$, packing the 539 output coordinates at spacing 160 bits. The sum of the absolute integer coefficients times $2^{100}$ is checked to be below $2^{159}$, and the numerators have magnitude below $2^{100}$. A bias of $2^{159}$ in each output digit therefore prevents carry or borrow across the coordinates. The input bias is subtracted before multiplication.
* For each parameter column $e_j$, put $B_j=D M_h(Te_j)D$. Truncate the entries to multiples of $\epsilon=2^{-40}$ toward zero, obtaining $\widehat B_j$. The factor $\sqrt5$ where needed is handled by $\lfloor\sqrt{5m^2}\rfloor$ for an integer numerator $m$. Dividing its result by an integer denominator and taking the floor is exact for this truncation. For a shared entry compute first at the largest power-of-two scale needed, then shift the absolute value down and restore its sign. The joint norm of the $\widehat B_j$ is checked to be at most 512, by rounding absolute values up at denominator $2^{12}$. Per batch the sum of those integer squares is at most $12\cdot242^2\cdot2^{42}<2^{62}$.
* Form $Y^T\widehat B_j$ and multiply its transpose on the left by $Y^T$. This order works because each $\widehat B_j$ is symmetric. Each fixed-point product uses three signed or unsigned limbs at exponents $0,20,40$ of the integer numerators. After division by $2^{40}$ exactly three of the nine limb products may need truncation, so the error in one output entry is at most $3\epsilon$. The magnitude of an input is bounded by 1 for $Y$ and by 4096 for the other factor, including the intermediate matrix. Each limb dot product is bounded by $242\cdot2^{40}$. For the shifted recombination an absolute bound is $242\cdot 3\cdot4098\cdot2^{40}+9<2^{62}$, allowing the two low limbs of a negative number. Finally round to denominator $2^{24}$ to obtain the columns of $R$.
* For each block the square root of the number of array entries at any step is at most $s=6000$, since $242\sqrt{539}<6000$. Replacing $K$ by $Y$ with $\widehat B$ held fixed costs at most $512\cdot81\cdot2^{-25}$ by (6). Replacing $B$ by $\widehat B$ with $K$ held fixed costs at most $41^2s\epsilon$. The two products and the final rounding cost at most $3\cdot41s\epsilon+s2^{-25}$. These bounds follow by submultiplicativity, using $\|K\|_F<41$ and $\|Y\|_F\le40$. In quadrature over the twelve blocks the total is at most
$$
 \sqrt{12}\left(512\cdot81\cdot2^{-25}
      +41^2s\epsilon+3\cdot41s\epsilon+s2^{-25}\right)<1/100.
$$

Write $R_0=2^{24}R$ and $g_0=\ell(R_0)$. Every entry is bounded by $2^{25}$. For each block the sum of squares in any one column is checked to be below $2^{51}$ in slices of at most 512 entries. Thus all partial dot products within that block are bounded by $2^{51}$ by Cauchy–Schwarz. The twelve integer Gram contributions can be added in signed 64 bits. The final squared norms use arbitrary-precision integers. The verifier obtains
$$
 \|R_0^TR_0-2^{48}I\|_F^2=28432635974516965757,\qquad
 \|g_0\|_2^2=279085851 .
$$
Dividing respectively by $2^{96}$ and $2^{48}$ gives values below $1/16$, proving (7). Together with Section 4 this completes the Gram lemma.
