# Eight labels suffice for a field test

Let $G$ have rank four and size sixteen over $\overline{\mathbb F}_3$, with diagonal one and $G_{ij}G_{ji}=-1$ for $i\ne j$. Fix $j_0^2=-1$ and put $T=j_0G$. Its opposite off-diagonal entries are reciprocal. Write $\mu_m$ for the group of $m$th roots of unity.

**Theorem.** Suppose some principal block on eight labels can be put by diagonal similarity into either of these forms:

1. All off-diagonal entries of $T$ belong to $\mu_{80}=\mathbb F_{81}^*$.
2. All off-diagonal entries of $T$ belong to $\mu_{82}$.

In case 1 the **whole array** is a [reference array](rational-quartet.md) up to diagonal similarity and relabelling. Case 2 is impossible. The other eight labels are allowed to have coordinates in any extension field.

Equivalently it suffices to test the oriented triangle products of $T$ within the eight labels against the same group. Dephasing $T$ at a chosen label makes its incident entries one and replaces each other off-diagonal entry by the corresponding oriented triangle product.

## 1. Choosing a principal pivot

On the eight selected labels both sets of factors span by [incidence](incidence.md). Some principal four-by-four block is nonsingular. Here is a direct proof. Choose any three labels. In a rank factorization let $A,B$ be the sets of labels among the eight lying in the span of those three row factors and of those three column factors respectively. Both sets have size at most six. If no common basis exists, then $A\cup B$ is the whole eight. Replace the third label by one in $B\setminus A$. Column independence on triples leaves $B$ unchanged. The new row span must still contain every label outside $B$. In particular it contains the first two labels and a label of $A\setminus B$. They are independent, so this is the original row span, contradicting the choice of replacement.

If any four of the selected labels are already defined up to gauge over $\mathbb F_9$, the [quartet theorem](rational-quartet.md) gives the reference conclusion. We may therefore omit such partial arrays. We explain at the end why the reference conclusion is impossible in case 2.

## 2. A necessary quadratic test for completion

Fix the eight-by-eight block. Write it as $T_{ij}=v_i u_j$ with four-entry rows $v_i$ and columns $u_i$. Its normalized dyads are $D_i=j_0^{-1}u_i v_i$. The form
$$
 g(X,Y)=\operatorname{tr}(XY)+\operatorname{tr}(X)\operatorname{tr}(Y)
$$
pairs the sixteen dyads by $-I_{16}$, since $2=-1$ in characteristic three. Every completion must place its eight further dyads in the eight-space
$$
 W=\{X:v_i X u_i+j_0\operatorname{tr}X=0\text{ for the eight selected }i\}.
$$
They would be a basis of $W$. Every rank factorization of the fixed block differs by one change of basis, since the rank is four. Thus we can always use these coordinates for a completion.

On $W$ express all 36 two-by-two minors as quadratic forms in eight variables. Their coefficient matrix has 36 columns for the square and mixed monomials. Its rank is basis-independent and cannot exceed 28 for a completable block. Indeed in a basis of the eight further dyads the eight square columns vanish. This remains necessary over every extension, since matrix rank is unchanged by field extension.

Conversely, if a reference embedding has been found and the rank is 28, the only rank-one lines in $W$ are the eight lines in that reference completion. In the basis just used the 28 mixed columns are independent, so simultaneous vanishing of the minors forces all products of two distinct coefficients to vanish. Trace one then singles out the dyads themselves. Their order and the individual factor scales are the only choices. This proves uniqueness of the completion up to the stated equivalences **at rank 28**.

## 3. Covering the finite cases

Here are the details of the [enumeration](../checks/eight.cpp). In either alphabet take a generator and write its elements by exponents modulo $m$, with $m=80$ or $82$. Normalize the first row and column of a pivot to one off the diagonal. Three exponents specify it. The pivot representatives are taken under the following operations:

* Relabel the four positions, then dephase again. The new exponents are sums on the oriented triangles through the new first position.
* Transpose, which negates all three exponents.
* Cube the entries, negating the whole matrix to restore the diagonal $j_0$, then dephase. The induced operation on each triangle exponent is $c\mapsto 3c+m/2$.

These operations preserve the full problem and the alphabet. In particular a Frobenius image of a reference array is again a reference array by its nine-field quartet. The fourth power of the cubing operation on exponents is the identity or inversion according to the alphabet. Thus relabellings followed by multipliers $\pm1,\pm3,\pm9,\pm27$ and the half-period shift for odd cubing powers exhaust these operations. The program partitions all $m^3$ codes, giving each nonsingular orbit an increasing index by its first code. Singular pivots receive a larger sentinel index.

Choose the least indexed nonsingular pivot of the selected eight labels and put it into representative form $A$. Each further column on its four rows is $u=(1,\xi,\eta,\zeta)^{\mathsf T}$ with all three parameters in the alphabet. The corresponding row $u^*$ on the pivot consists of entrywise reciprocals, with no field conjugation assumed. Rank four gives the tests
$$
 u^*A^{-1}u=j_0,\qquad
 (u^*A^{-1}v)(v^*A^{-1}u)=1
$$
for each column and each pair of distinct columns. Two labels cannot use equal columns since $j_0^2=-1$. In case 2 the reverse value is the 81st power of the forward value, since $A^{[81]}=A^{\mathsf T}$ and each parameter is sent to its reciprocal. Thus testing the forward value for membership in $\mu_{82}$ suffices.

Keep only vertices and edges for which all four-label tests involving three or two old pivot labels respectively have no smaller nonsingular index and no nine-field quartet. For the latter test the three normalized exponents must not all be multiples of $m/\gcd(m,8)$. Both deletions are necessary by the choice of pivot and Section 1. The program need not check every other four-label subset, since these omissions only enlarge the search. A candidate eight-label block now gives a four-clique. Increasing vertex order and common-neighbor intersection visit every clique once. Each clique is tested by Section 2.

### Field arithmetic and counts

The base-three digits encode the tower
$$
 j_0^2=-1,\qquad \theta^2=2+j_0,\qquad \xi_0^2=\theta .
$$
The norm of $2+j_0$ to $\mathbb F_3$ is $2$, and the norm of $\theta$ to $\mathbb F_9$ is $-(2+j_0)$. These are nonsquares, justifying the successive quadratic extensions. The integer codes for $j_0,\theta,\xi_0$ are $3,9,81$. The inner-product loop packs eight ternary coefficients as base-nine digits, either for a pair of elements of $\mathbb F_{81}$ or for one element of $\mathbb F_{6561}$. Four summands give digits at most eight, so there is no carry and the total is at most $9^8-1$.

| Alphabet | Singular codes | Nonsingular orbits | Four-cliques | Rank at most 28 |
| --- | ---: | ---: | ---: | ---: |
| $\mu_{80}$ | 6,578 | 3,017 | 16,228 | 112 |
| $\mu_{82}$ | 7,206 | 3,163 | 22,716 | 0 |

All 112 remaining blocks have rank 28 in the minor test. The [embedding check](../checks/check_eight.py) verifies their pivot codes and remaining columns directly in the reference arrays, then checks the 28 mixed columns independently. In a rank-one basis $y_i x_i$, each such column is the vector of entries of $(y_i\wedge y_j)\otimes(x_i\wedge x_j)$. Invertible changes on either factor space, including the inverse pivot in Schur reconstruction, do not affect their independence. The [verification guide](../checks/README.md#eight-label-field-test) gives the commands. The C++ coverage and the Python check are both needed.

## 4. Why the second alphabet cannot occur

The theorem so far implies that in either case the whole array is a reference array. If case 2 held, dephasing the eight labels of $T$ would put the off-diagonal entries in both groups, hence in $\{1,-1\}$. By the [quartet list](rational-quartet.md) every triple of the seven other labels must have its three internal entries equal. These entries must then have one common value $s$. But the seven-by-seven matrix $(j_0-s)I+s\mathbf1\mathbf1^{\mathsf T}$ has rank at least six. This contradiction proves the assertion.

## 5. Descent at a two-dimensional intersection

Use the [two-anchor notation](two-anchor-recovery.md). Let $\sigma$ be the 81st power, $\lambda_i=G_{ik}$ outside the two anchors after dephasing $G$ at $h$, $D=\operatorname{diag}(1+1/\lambda)$, and $Q=\langle 1,\lambda,1/\lambda,R,DR\rangle^\perp$. Then
$$
 \boxed{G^\sigma=G\quad\Longleftrightarrow\quad
 \lambda^\sigma=\lambda\ \text{and}\ \dim(Q\cap Q^\sigma)\ge2 .}
$$

The forward implication follows by construction of $Q$. For the reverse implication the [transposition theorem](level-swaps.md) gives just two possibilities if $G^\sigma\ne G$.

* For two swaps on the original array, the twelve unchanged labels have their entire principal block in $\mathbb F_{81}$. Case 1 gives a reference array. In the prescribed dephasing at $h$ such an array is defined over $\mathbb F_{81}$, a contradiction.
* For a swap on the companion there are twelve unchanged exterior labels. For distinct $i,l$ among them we have $\lambda_l T_{il}^\sigma=\lambda_i T_{li}$. Thus $T_{il}^{82}=\lambda_i/\lambda_l$. Every triangular product on these labels has 82nd power one by cancellation. This is impossible by case 2.

Consequently any array satisfying the condition on the right is a reference array, by case 1. In particular the intersection cannot have dimension exactly two when the edge data are rational. This leaves open the existence of an edge with the required data in an arbitrary array.

The [Lean module](../lean/Sic4/PrincipalDescent.lean) checks scalar normalization, norm cancellation, minor expansion and the diagonal-square argument. The finite coverage and geometry above are separate from that formalization.

## 6. Rectangles without an entrywise rank assumption

For $m=80$ or $82$ let $H_{ii}=1$ and $H_{il}=T_{il}^m$ for $i\ne l$. For $m=80$ this is the entrywise power $T^{[80]}=G^{[80]}$. For $m=82$ we set the diagonal explicitly, since $j_0^{82}=-1$. Let $C\subseteq J$ with $|C|\ge5$ and $|J|\ge8$. If $H_{C,J}$ has rank one, the full array is a reference array for $m=80$, and the hypothesis is impossible for $m=82$.

Indeed dephase $T$ at a member of $C$. Both rectangles of $H$ now consist of ones by rank one and reciprocity. Write $T_{il}=v_i u_l$. By [incidence](incidence.md), one of the factor lists on $C$ spans, and both have rank at least three. Transpose if necessary so the columns on $C$ span. In the split case compare $T$ to $T^{[81]}$ and in the other case to $(T^{[81]})^{\mathsf T}$. These arrays agree on the two rectangles, including the diagonals. With the same four columns from $C$ used as basis in both factorizations, all rows on $J$ therefore agree. Since these span, the columns on $C$ agree too.

At each remaining label in $J$ whose row is outside the row span on $C$, the diagonal and the rows on $C$ determine its column identically. For any label with row in that span, its entire row on $J$ agrees between the arrays, hence so does its column by reciprocity. Thus $H_{J,J}$ consists of ones and the eight-label theorem applies. This also works for $|C|=4$ whenever one factor list there spans.

In particular, for a nonreference array and either $m$, each rank-one rectangle of this form with at least five rows has at most seven columns. This strengthens the [large-rectangle bound](large-rectangle.md) in the entrywise rank-five case.
