# Recognition from seven labels over the two alphabets

Let $G$ have size sixteen, rank at most four, diagonal one and off-diagonal opposite products $-1$ over $\overline{\mathbb F}_3$. Put $T=jG$ for $j^2=-1$. Thus $T$ has diagonal $j$ and opposite entries off the diagonal are reciprocal.

**Theorem.** Suppose some principal block of $T$ on seven labels can be put by diagonal similarity into one of the following forms.

* **Split.** Its off-diagonal entries lie in $\mathbb F_{81}^*$.
* **Inert.** Its off-diagonal entries lie in $\mu_{82}\subset\mathbb F_{81^2}^*$.

Then $G$ belongs to one of the two classes in [recognition from a quartet](rational-quartet.md). The inert case is impossible. No field condition is imposed on the remaining nine labels.

## 1. Choosing a pivot

Factor $T_{ih}=v_i u_h$ with four-entry rows $v_i$ and columns $u_h$. The dyads $P_h=u_hv_h$ are orthonormal for
$$
 b(P,Q)=\operatorname{tr}(PQ)+\operatorname{tr}(P)\operatorname{tr}(Q).
$$
They form a basis, since $b(P_h,P_h)=2j^2=1$ and $b(P_i,P_h)=1+j^2=0$ for $i\ne h$. Both factors therefore have rank four.

By [incidence](incidence.md), any seven labels span both factors and any three are independent on each side. In particular there is a nonsingular principal block on four of the seven labels. Indeed, for any partition of the seven labels the row rank on the first part plus the column rank on the other is at least four, including empty parts. Linear matroid intersection gives a common basis.

We may set aside any configuration with a quartet over $\mathbb F_9$ up to diagonal similarity, since the quartet theorem already gives the conclusion about the two reference classes. The search below uses only a subset of these exclusions. We address the inert case for the reference classes at the end.

Let $A=(0,1,2,3)$ be an ordered common basis. Normalize $T_{0i}=T_{i0}=1$ for $i\ne0$ among the seven labels. The pivot $C=T[A,A]$ is determined by the exponents of $T_{12},T_{13},T_{23}$ in the given alphabet. Choose coordinates with $v_a$ the standard rows for $a\in A$. For a further label $x$, let
$$
 u_x=(1,g^i,g^h,g^k)^{\mathsf T},\qquad
 w_x=(1,g^{-i},g^{-h},g^{-k}),\qquad v_x=w_x C^{-1},
$$
where $g$ generates the alphabet. Then $T_{xy}=v_x u_y$. Distinct labels outside $A$ have distinct triples, since equal triples would give $T_{xy}T_{yx}=j^2=-1$.

## 2. Enumeration of the seven-label blocks

The field implementation in `seven.cpp` uses the tower
$$
 j^2=-1,\qquad \theta^2=2+j,\qquad \eta^2=\theta .
$$
The codes of $j,\theta,\eta$ are $3,9,81$ in the basis encoded by successive base-three digits. The norm of $2+j$ to $\mathbb F_3$ is $-1$, and the norm of $\theta$ to $\mathbb F_9$ is $-(2+j)$. Thus both quadratic steps after $\mathbb F_9$ are irreducible. The program verifies all nonzero inverses and finds a generator $g$ of order $m=80$ or $82$, respectively.

A pivot permutation followed by normalization at the new first label gives the exponents of the corresponding directed triangle products. Transposition negates the exponents. Cubing $G$ entrywise takes $T$ to $-T^{[3]}$, hence acts on normalized triangle exponents by $e\mapsto 3e+m/2$. Its fourth iterate acts by $+1$ in the split case and $-1$ in the inert case. The function `orbits` partitions all $m^3$ triples under these operations. There are 3,017 split and 3,163 inert nonsingular orbits. These operations preserve the existence of completions and the property of having a quartet over $\mathbb F_9$.

Among the nonsingular quartets of the seven labels choose one of minimum orbit index and transform it to the recorded representative. Singular quartets are assigned a sentinel above all nonsingular indices. In any quartet tested during the search we reject a smaller index, and reject a normalized triple over $\mathbb F_9$. The latter test amounts to divisibility of all three exponents by 10 or 41 in the split or inert case, respectively.

For each pivot, `vertices` checks all exponent triples against $v_xu_x=j$ and the four three-pivot quartet tests. Two vertices are adjacent when $v_xu_y,v_yu_x$ are reciprocal members of the alphabet and the six two-pivot quartet tests pass. In the inert case $C$ is Hermitian for the $81$-power involution, since $j^{81}=j$. Thus $v_yu_x=(v_xu_y)^{81}$, so it suffices to check membership of $v_xu_y$ in $\mu_{82}$. In the split case both products are evaluated. The packed sums add four digits at most two at each position. Base nine avoids carries until reduction modulo three.

The remaining three labels form a triangle. Intersections of increasing neighbor lists visit every such triangle for a fixed pivot. Quartets containing only one pivot label need no test for coverage. Omitting that test can retain extra candidates.

## 3. A small linear test on each triangle

Let $D$ be the seven known labels and $h$ range over the nine missing labels. Put
$$
 B_h=T[A,h]T[h,A]=P_h C,\qquad \tau=1.
$$
Every diagonal entry of $B_h$ is $\tau$. Write its other entries as
$$
 s=(\tau,B_{10},B_{12},B_{13},B_{20},B_{30})^{\mathsf T},
 \qquad
 p=(B_{01},B_{02},B_{03},B_{21},B_{23},B_{31},B_{32})^{\mathsf T},
$$
suppressing $h$. In these coordinates the four equations
$$
 \operatorname{tr}(C^{-1}B_h)=j\tau,\qquad
 v_x B_h C^{-1}u_x=\tau\quad (x\in D\setminus A)
$$
take the form $Lp+Rs=0$. If $\operatorname{rank}L<4$ the program retains the triangle without further filtering. Otherwise elimination gives $p=Yq+Xs$ with $q$ the three free slots of $p$.

For $f=B_{01}$, reciprocity gives
$$
 f s=(B_{01},\tau,B_{02},B_{03},B_{21},B_{31})^{\mathsf T}.
$$
For any two lists of linear forms $a,b$ on these matrices write $Z_{ab}=\sum_{h\notin D}f_h a_h b_h^{\mathsf T}$. The six rows $Z_{s,(p,\tau)}$ are known from ordinary quadratic moments. For the latter extend the formula $B_h=T[A,h]T[h,A]$ to all sixteen labels. One has
$$
 \sum_{h=0}^{15} B_h(a,b) B_h(d,e)
 = C_{ab} C_{de}+C_{ae} C_{db}.
 \tag{1}
$$
Indeed orthonormality gives $\sum P_h=jI$ by pairing against each $P_i$. Expanding any $U$ in that basis yields $\sum_h\operatorname{tr}(UP_h)P_h=U+\operatorname{tr}(U)I$. Apply this to $U=u_e v_d$ and pair with $v_a,u_b$. Subtract the seven known contributions in (1). Here $\tau$ on the missing labels is represented by $B_{00}$, with the actual entry $B_h(0,0)$ used in each subtracted product.

Put $K=X Z_{sp}$ and let $K_q$ denote its three columns at the free slots. Substituting $p=Yq+Xs$ on one side and then in $Z_{qp}$ gives
$$
 Z_{pp}=K+Y K_q^{\mathsf T}+Y Z_{qq}Y^{\mathsf T}.
$$
Only the six entries of the symmetric matrix $Z_{qq}$ are unknown. Delete row 1 and column 0 of $B_h$ to get
$$
 \begin{pmatrix}
 p_0&p_1&p_2\\
 p_3&\tau&p_4\\
 p_5&p_6&\tau
 \end{pmatrix}.
$$
All nine two-by-two minors vanish. Multiply each by $f_h$ and sum over the missing labels to obtain nine linear equations on the six entries. The function `test_edge` discards only inconsistent systems. Linear inconsistency over the coefficient field persists over its algebraic closure.

| Alphabet | Triangles | Inconsistent | Consistent, rank 6 | $\operatorname{rank}L<4$ |
| --- | ---: | ---: | ---: | ---: |
| Split | 8,061,269 | 8,061,094 | 173 | 2 |
| Inert | 11,258,609 | 11,258,609 | 0 | 0 |

## 4. The remaining 175 blocks

The independent checker `check_seven.py` reconstructs the seven-label array and its factors. Let $W$ be the nine-dimensional $b$-orthogonal complement of the seven dyads, given by $v_i P u_i+j\operatorname{tr}P=0$ for $i\in D$. Choose a basis of $W$ and write $g_W$ for its metric matrix. For a coordinate column $c$ of $P\in W$ define the linear map $\Phi$ on symmetric nine-by-nine matrices by taking $cc^{\mathsf T}$ to the 36 two-by-two minors of $P$. The checker computes its $36\times45$ coefficient matrix by expanding the minors, and a basis of its kernel.

If the nine missing dyads have coordinate columns $c_h$, they are an orthonormal basis. Thus
$$
 H=g_W^{-1}=\sum_{h\notin D} c_h c_h^{\mathsf T},
 \qquad \Phi(c_h c_h^{\mathsf T})=0 .
$$
In particular, at rank 36 the kernel consists exactly of the span of these nine squares. For all kernel elements $Z$ the operators $Zg_W$ must then be diagonal in the same basis. Thirty blocks of rank 36 have a pair of noncommuting operators. These include both triangles skipped by the linear filter.

Eight more blocks have rank 35 and fail the following test. For $f(P)=v_0 P u_1$ put
$$
 Z=\sum_{h\notin D} f(P_h)c_h c_h^{\mathsf T}.
$$
Let $E(P)=(v_1P,Pu_0)$ and $E'(P)=(v_0P,Pu_1)$ denote lists of eight linear forms in the chosen coordinates. For missing dyads one has $f(P_h)E(P_h)=E'(P_h)$ by reciprocity. Therefore
$$
 \Phi(Z)=0,\qquad E Z=E' H,\qquad \Phi(Zg_W Z)=0.
$$
The last condition follows by expanding $Zg_W Z$ in the same squares with weights $f(P_h)^2$. For all eight blocks the first two equations determine $Z$ uniquely and the last fails.

The remaining 137 blocks embed in the two [reference arrays](rational-quartet.md), with the following zero-based labels in `field81.model`.

| Pivot index | Exponents | Parameter | Ordered pivot | Rank 36 | Rank 35 | Rank 33 |
| ---: | --- | --- | --- | ---: | ---: | ---: |
| 140 | $(0,4,24)$ | $\theta$ | $(0,1,2,8)$ | 74 | 6 | 0 |
| 1348 | $(2,6,32)$ | $j/\theta$ | $(0,4,8,9)$ | 55 | 0 | 1 |
| 1841 | $(2,48,20)$ | $j/\theta$ | $(0,7,14,1)$ | 1 | 0 | 0 |

The checker locates the three remaining labels by their pivot columns and compares the entire ordered seven-label block. The same isomorphism class can occur in several search records.

## 5. Why each reference block determines the full array

In each case $\dim\ker\Phi\le12$. Suppose the seven fixed labels admit two completions. Their factors can be aligned on $D$ by using the nonsingular pivot in both. The two orthonormal bases of missing dyads are related by an orthogonal matrix $O$. In the first basis the two spaces of dyad squares are the diagonal space $\mathcal D$ and $O\mathcal D O^{\mathsf T}$. Their intersection has dimension at least $9+9-12=6$, since both spaces lie in $\ker\Phi$.

The intersection dimension is exactly the number of connected components in the bipartite graph of nonzero entries of $O$. Indeed $\operatorname{diag}(a)O=O\operatorname{diag}(b)$ says $a_i=b_j$ on every edge, with one parameter per component and no isolated vertices. Each component therefore contains at most four vertices on either side. Each new dyad is a linear combination of at most four old dyads.

A combination with exactly $r$ nonzero coefficients, $2\le r\le4$, has rank at least $2\min(r,3)-r\ge2$ by triple independence on each side and Sylvester's rank inequality. Thus every new rank-one dyad lies on an old dyad line, and trace $j$ fixes its scale. This proves uniqueness up to relabelling and diagonal similarity. Both reference classes contain a quartet over $\mathbb F_9$, as seen on their first four labels. This property persists on undoing the pivot transformations, so the quartet theorem applies in the original coordinates.

Finally suppose a reference array admits an inert block on seven labels. Normalization at its first label makes all off-diagonal entries belong to $\mathbb F_{81}^*\cap\mu_{82}=\{1,-1\}$. By the four allowed normalized triples in the quartet theorem, each triangle among the other six labels has all signs equal. Hence every edge among those labels has the same sign $s$. The six-label block $(j-s)I+sJ$ has rank at least five, a contradiction.

## 6. Tests using symmetric triangle data

For distinct labels write $t_{abc}=T_{ab}T_{bc}T_{ca}$ and $s(t)=t+t^{-1}$. These products are invariant under diagonal similarity. Dephasing at $a$ makes the entry at $(x,y)$ equal to $t_{axy}$.

**One mark.** On any seven labels choose $a$ and suppose $s(t_{axy})^2$ belongs to $\mathbb F_9$ on the fifteen unordered pairs of the other six labels. The ninth power sends $s(t)$ to $\pm s(t)$, hence sends $t$ to one of $t,t^{-1},-t,-t^{-1}$. Applying it twice fixes $t$. Thus the entire block is split, and the theorem applies.

**Two marks.** Fix $a,b$ and five other labels. Suppose the five values $\lambda_x=t_{abx}$ are pairwise distinct modulo sign and lie in the same one of the two alphabets. Suppose also that $s(t_{axy})$ and $s(t_{bxy})$ lie in $\mathbb F_{81}$ for each pair of the five labels. Then all seven labels belong to a common alphabet in the gauge at $a$.

Indeed set $z=t_{axy}$ and $r=\lambda_x/\lambda_y$. Reciprocity gives $t_{bxy}=rz$. The equations for $z,z^{-1}$ have coefficient rows $(1,1)$ and $(r,r^{-1})$. Their determinant is nonzero. The 81st power fixes the right sides. It fixes both coefficients in the split case and interchanges them in the inert case. Uniqueness of the solution forces $z^{81}=z$ or $z^{81}=z^{-1}$, respectively. The inert case is therefore impossible by the theorem.

The [Lean lemmas](../lean/Sic4/SevenMark.lean) check the field implications. The seven-label coverage argument uses the enumeration and verification below.

## Reproduction

Use C++17 with assertions enabled and Python with NumPy and `field81.py`. From the repository root run

~~~sh
c++ -O3 -std=c++17 -fopenmp checks/seven.cpp -o /tmp/seven
python -B checks/check_seven.py /tmp/seven
~~~

OpenMP is optional. The Python entry point runs the two alphabets separately, checks all pivot intervals and counts, and verifies the retained blocks. The C++ record tag $-1$ means inconsistency, $0$ through $6$ denote consistent ranks, and $7$ denotes a skipped chart. The three point codes per solution are $(80i+h)80+k$ for the split generator of code 10. The output cap of 65,536 per pivot is checked to have omitted no records.

For a split run over several disjoint intervals, `seven split first stop` covers $[\text{first},\text{stop})$. The checker also accepts `--logs` followed by the saved standard outputs in increasing interval order for each alphabet. This rechecks the counters and the 175 retained blocks. Reproducing the initial exclusions requires the C++ enumeration.
