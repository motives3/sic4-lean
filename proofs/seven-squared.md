# Seven labels suffice for squared and mixed triangle alphabets

Let $G$ have size sixteen, rank at most four, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Fix $j^2=-1$, let $T=jG$ and write $t_{abc}=T_{ab}T_{bc}T_{ca}$ for distinct labels. Opposite off-diagonal entries of $T$ are reciprocal. Reversing the orientation replaces $t$ by its reciprocal. Set $s(t)=t+t^{-1}$.

**Theorem.** On any seven labels the following implications hold.

1. If the fifteen values $t_{aij}^2$ through one of the seven labels $a$ belong to $\mathbb F_{81}$, then the whole array is one of the two [reference arrays](rational-quartet.md) up to relabelling and diagonal similarity. The corresponding fifteen values cannot all belong to $\mu_{82}$.
2. If each of the 35 values $s(t_{ijk})^2$ belongs to $\mathbb F_{81}$, the whole array is a reference array. Here products may individually belong to either of the two larger alphabets $\mu_{160},\mu_{164}$.

No field condition is imposed outside the chosen seven labels. The proof combines the [seven-label theorem](seven-label-test.md) for the alphabets of orders 80 and 82 with an exact calculation in characteristic three. Each enlarged alphabet is the full inverse image of the earlier group under squaring. The [reconstruction theorem over the complex numbers](square-rigidity.md) does not apply directly in the residue field.

For the characteristic-zero problem put $u_{ijk}=\operatorname{tr}(P_iP_jP_k)$. In the reduction above three, $t$ is the residue of $(\sqrt5)^3u_{ijk}$, where $j$ is the residue of $\sqrt5$. Then $t^2$ is the residue of $125u_{ijk}^2$ and $s(t)^2$ is the residue of $500(\Re u_{ijk})^2$. Both rational multipliers are nonzero modulo three. By [integrality](reduction-at-three.md) and [reference lifting](reference-lifts.md), either sufficient condition at a single place forces a physical configuration to be standard.

In particular, at every place above three, each seven-label set in a nonstandard physical configuration would have to contain a squared real trace reducing outside $\mathbb F_{81}$. At any of its seven marks, some marked oriented square would have to reduce outside the same field.

## 1. Pure and non-base pivot blocks

Dephasing at $a$ sets the incident off-diagonal entries of $T$ equal to one. The other entries on the block are then $t_{aij}$. Thus the first two alphabet tests in part 1 amount to a block defined in $A=\mu_m$ for $m=160,164$, respectively. Its index-two subgroup $B$ has order $80,82$. If all triangles are in $B$, the earlier seven-label theorem applies directly, giving the reference conclusion in the split case and impossibility in the inert case. We only search pivots where at least one triangle lies outside $B$.

Write $T_{ih}=v_i u_h$ with four-coordinate rows $v_i$ and columns $u_i$. By [incidence](incidence.md), any three of each are independent and the chosen seven labels span both spaces. They contain a common basis by linear matroid intersection. For each cut the row rank on one side and column rank on the complement sum to at least four, since the nonempty sides give at least the smaller of three and their respective sizes.

**Pivot lemma.** If the triangle alphabet is not contained in $B$, then some nonsingular principal quartet in the seven labels has a triangle outside $B$.

Suppose that every common basis has all its triangle products in $B$. Fix one such basis and another label $x$. In the row basis and in the column basis the coordinates of $x$ each have support at least three, by independence of triples. The two supports intersect in at least two positions. Replacing either position by $x$ gives another common basis. For any one of these replacements, all triangle products containing $x$ and two of the three retained labels lie in $B$. With two replacements, at most one pair of old labels is missed. For that pair take a third retained label. The product identity

$$
t_{axy}t_{ayz}t_{azx}=t_{xyz}
$$

on four labels follows by reciprocity and forces the missing value into $B$. Hence every common basis together with one extra label has all its triangular products in $B$. Any two labels occur in some common basis, by up to two replacements, choosing the second one to retain the first specified label. Adding any third proves that every triangle is in $B$, a contradiction.

## 2. Mixing the split and inert cases

If $s(t)^2\in\mathbb F_{81}$, then $s(t)^{81}=\pm s(t)$. The roots of $X^2-s(t)X+1$ show that $t^{81}$ is one of $t,t^{-1},-t,-t^{-1}$. Thus $t\in\mu_{160}\cup\mu_{164}$. The converse follows by reversing the argument. Write $R=\mu_{160}$ and $U=\mu_{164}$, so $R\cap U=\mu_4$. Call the products in $R\setminus U$ red and those in $U\setminus R$ blue. The products in $\mu_4$ have neither color. If there is no red or no blue we have a case already addressed in part 1.

Suppose both colors occur. Some quartet must contain triangles of both colors. Indeed suppose that no such quartet exists. By the four-label product identity modulo $U$, any quartet containing a red triangle has at least two red triangles, and similarly for blue modulo $R$. If two triangles of different colors are disjoint, append a vertex from the blue one to the red one and replace the red triangle by another red triangle in this quartet. It now meets the blue triangle. Two common labels immediately give a mixed quartet. With one common label, write the triangles as red $abc$ and blue $ade$. The triangles $abd,abe$ lie in quartets with $abc$, so neither is blue. Thus $bde$ must be blue in $abde$. In $abcd$ none of $abd,acd,bcd$ can be red, since they share two labels with $ade,ade,bde$, respectively. This leaves exactly one red face, a contradiction.

In any mixed quartet, at least two faces are red, since a single red face violates the identity modulo $U$. Similarly at least two are blue. Hence there are two of each. Number the labels so that $012,123$ are red and $013,023$ are blue. In the gauge with first row one off the diagonal, the three upper entries on $12,13,23$ are $a,b,c$, with $a$ red and $b,c$ blue. The condition $ac/b\in R$ is exactly $c/b\in\mu_4$. There are $156\cdot160\cdot4=99840$ such ordered triples. The mixed calculation checks that the associated four-by-four matrices are all invertible.

## 3. Covering the pivots and exterior columns

Both enumerators use $\mathbb F_9=\mathbb F_3[j]$, $\mathbb F_{81}=\mathbb F_9[\theta]$, $\mathbb F_{6561}=\mathbb F_{81}[\eta]$, with $j^2=-1$, $\theta^2=2+j$ and $\eta^2=\theta$. In base-three digits $j,\theta,\eta$ have codes $3,9,81$. The field routine checks the period $6560$ of a generator and all nonzero inverses. The subgroups of orders $160,164$ have generators with codes $1782,3386$.

For a uniform alphabet the [enumerator](../checks/seven-squared/uniform.cpp) partitions all triples of exponents with at least one odd component. It uses permutations of the quartet followed by dephasing at its new first label, transposition and the eight Frobenius powers. The $h$th power acts on each exponent by multiplication by $3^h$, adding $m/2$ when $h$ is odd, since $T$ must be negated after an odd Frobenius to restore the diagonal. Every one of these operations preserves extendibility. Among the nonsingular quartets with a non-base face choose one of minimum orbit index. Pure and singular quartets receive a sentinel index larger than any eligible index. During extension, reject a smaller index, first on the four quartets using one exterior vertex and finally on all 35 quartets on seven labels.

The [mixed enumerator](../checks/seven-squared/mixed.cpp) uses exponents modulo $6560$. It visits all $99840$ pivots above and retains canonical representatives under the permutations of $\{0,3\}$ and $\{1,2\}$ separately, transposition and Frobenius. The test only removes a tuple if a permitted image is lexicographically smaller. This leaves 2345 pivots.

Let $C=T[D,D]$ be the pivot on the ordered set $D$ and $L=C^{-1}$. Index the pivot by $0,1,2,3$. For an exterior label $x$, write $d_x=(1,p,q,z)^{\mathsf T}$ and $e_x=(1,p^{-1},q^{-1},z^{-1})$. The row factor on $D$ can be taken to be the identity, so the exterior factors are $u_x=d_x$ and $v_x=e_x L$. Thus the diagonal condition is $e_x Ld_x=j$. Enumerate $p,q$ and solve for $z$ by multiplying through by $z$ to obtain

$$
A z^2+C_0 z+B=0,\qquad
A=\sum_{i<3}L_{i3}/d_x(i),\quad B=\sum_{i<3}L_{3i}d_x(i),
$$
$$
C_0=L_{33}-j+\sum_{i,h<3}L_{ih}d_x(h)/d_x(i).
$$

For $A\ne0$ the two candidate roots are $(C_0\pm\sqrt{C_0^2-AB})/A$ in characteristic three. A zero discriminant gives one root. When $A=0$, solve the linear equation or keep the entire alphabet if $B=C_0=0$. Keep only roots in the chosen alphabet and test the quartet restrictions in the uniform case, or the remaining triangle products in the mixed case.

Exterior labels have distinct columns, since equal columns would give opposite product $j^2=-1$ instead of one. Join two candidates when $v_xu_y,v_yu_x$ are reciprocal and belong to the alphabet. The mixed program also requires each triangle with two exterior vertices and one pivot vertex to meet the union test. The three exterior labels form a triangle in this graph. In the mixed case test the last face as well. The next step rules out completion over the algebraic closure for every retained candidate.

| Alphabet | Base triples skipped | Singular non-base | Pivot orbits | Vertices | Pairs tested | Edges | Triangles | Retained |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $\mu_{160}$ | 512000 | 1536 | 9937 | 1432478 | 213405030 | 21316 | 3488 | 2357 |
| $\mu_{164}$ | 551368 | 1368 | 10701 | 1652071 | 264532903 | 22663 | 2359 | 1418 |
| mixed | — | 0 | 2345 | 281415 | 36820479 | 211265 | 2096 | 2096 |

## 4. The complement test

For the seven selected labels use dyads $P_i=u_i v_i$ and the pairing $b(X,Y)=\operatorname{tr}(XY)+\operatorname{tr}(X)\operatorname{tr}(Y)$. Sixteen dyads would be orthonormal, since $b(P_i,P_i)=2j^2=1$ and $b(P_i,P_h)=1+j^2=0$ when $i\ne h$. Let $W$ be the orthogonal complement of the seven, with metric matrix $g$ in any basis. Its dimension is nine. Let $\Phi$ be the linear map from symmetric nine-by-nine matrices to 36 coordinates which takes $cc^{\mathsf T}$ to the two-by-two minors of the matrix with coordinates $c$ in $W$. In the sum of mixed coefficients both off-diagonal terms are used.

Suppose the remaining dyads have coordinates $c_h$. They are an orthonormal basis, and their nine independent squares $c_hc_h^{\mathsf T}$ lie in $\ker\Phi$. When $\Phi$ has rank 36 the kernel has dimension nine. Then all $Zg$ for $Z\in\ker\Phi$ are diagonal in the same basis. It suffices to find two that do not commute.

For any ordered pair $i,k$ of fixed labels let $f(P)=v_i P u_k$, $E(P)=(v_k P, P u_i)$ and $E'(P)=(v_i P,P u_k)$. For every missing dyad $P_h$ one has $f(P_h)E(P_h)=E'(P_h)$ by reciprocity. Therefore

$$
 Z=\sum_h f(P_h)c_h c_h^{\mathsf T}\in\ker\Phi,\qquad E Z g = E'.
$$

Inconsistency for even one pair rules out the completion. All operations use the pivot field. Linear inconsistency or a nonvanishing commutator persists over the algebraic closure. The checker verifies the seven-by-seven factorization before forming $W$. The two tests suffice in every case.

| Alphabet | Rank 36, noncommuting | Rank 35, inconsistent | Remaining |
| --- | ---: | ---: | ---: |
| $\mu_{160}$ | 2334 | 23 | 0 |
| $\mu_{164}$ | 1417 | 1 | 0 |
| mixed | 2066 | 30 | 0 |

## 5. A counting consequence

For a nonstandard array and either fixed subgroup $A=\mu_{160}$ or $A=\mu_{164}$, at least **160 of the 560 triangles** have $t\notin A$. Each label belongs to at least 15 such triangles. The exceptional sets for the two choices of $A$ need not coincide.

Call a triangle good if $t\in A$ and bad otherwise. At each mark $a$ join $i,j$ precisely when $aij$ is good. This graph on fifteen vertices contains no $K_6$ by the new seven-label test. By Turán's theorem it has at most 90 edges. This proves the assertion at a single label.

Let $m$ count bad triangles, $d_e$ count bad triangles on a pair $e$ and $Q_i$ count quartets containing exactly $i$ bad triangles. The product identity gives $Q_1=0$. Counting triangle incidences and pairs of bad triangles sharing an edge gives

$$
\sum_e d_e=3m,\qquad
13m=2Q_2+3Q_3+4Q_4,\qquad
\sum_e d_e^2=16m+3Q_3+8Q_4.
$$

Put $C(n,k)=\sum_{j=0}^{n-1}\lfloor j/k\rfloor$, the number of missing edges in the balanced complete $k$-partite graph. Write $f(d)=C(14-d,4)$ and $g(d)=C(d,5)$. For an ordered pair $(a,x)$, the neighbors of $x$ in the good graph at $a$ induce a $K_5$-free graph. There are at least $f(d_{ax})$ missing edges among them. The nonneighbors other than $x$ induce a $K_6$-free graph, giving at least $g(d_{ax})$ missing edges. Thus

$$
2\sum_e f(d_e)\le2Q_2,\qquad 2\sum_e g(d_e)\le3Q_3+12Q_4.
$$

Indeed the first count selects a mark incident to exactly one bad face of the quartet and the opposite neighbor center. There are two choices for a quartet with two bad faces. The second selects a mark incident to three bad faces and one of three centers.

For $d=0,\ldots,14$ the differences
$276d-15d^2+84f(d)+48g(d)-1500$
are respectively

$$
12,\ 21,\ 0,\ 33,\ 36,\ 9,\ 0,\ 45,\ 60,\ 45,\ 0,\ 57,\ 84,\ 81,\ 48.
$$

Summing the inequality over all 120 edges yields
$180000\le1134m-99Q_3$.
Indeed the upper bound after substitution is
$$
828m-15(16m+3Q_3+8Q_4)+42(13m-3Q_3-4Q_4)+24(3Q_3+12Q_4).
$$
Hence $m\ge159$. If $m=159$, then $Q_3$ is odd and at most three. In any five-set the sum of the numbers of bad triangles in its five quartets is even, since every triangle is counted twice. Fix a quartet with three bad faces. Each of the twelve remaining vertices extends it to a five-set that must contain a second quartet with three bad faces, since $Q_1=0$. These twelve additional quartets are distinct, contradicting $Q_3\le3$. Thus $m\ge160$.

For $A=\mu_{160}$ each such bad triangle has oriented squared product outside $\mathbb F_{81}$. The mixed criterion for $s(t)^2$ is distinct. Its bad triples meet every seven-set, which implies at least $28$ bad triples. Indeed every $n$-subset contains at least $b_n$ such triples, starting with $b_7=1$ and using $b_n=\lceil n b_{n-1}/(n-3)\rceil$ by summing over deletions of one label. This gives $1,2,3,5,7,10,13,17,22,28$ for sizes seven through sixteen. The stronger bound 160 above concerns the uniform alphabets.

## 6. Verification

The [field code](../checks/seven-squared/field.hpp) is shared by the two enumerators and the [complement checker](../checks/seven-squared/complement.cpp). The checker reconstructs each seven-by-seven matrix from the fifteen upper exponents on the six unmarked labels, factors it using the first four labels and tests the complement without using the search graph.

Build with C++17 and assertions enabled. OpenMP is optional. From the repository root, using Python 3.9 or later and its standard library, run

~~~sh
cd checks/seven-squared
c++ -O2 -std=c++17 uniform.cpp -o /tmp/uniform
c++ -O2 -std=c++17 mixed.cpp -o /tmp/mixed
c++ -O2 -std=c++17 complement.cpp -o /tmp/complement
python -B verify.py /tmp/uniform /tmp/mixed /tmp/complement
~~~

The [verification script](../checks/seven-squared/verify.py) checks consecutive pivot intervals, the table counts and exact agreement with the 5,871 [stored records](../checks/seven-squared/blocks.zlib). After zlib decompression each ASCII line consists of a mode, an orbit index and fifteen exponents in lexicographic order of the pairs. The mode is 160 or 164 for powers of the respective subgroup generator, or zero for powers of the full generator in the mixed test. The full generator has the smallest code of multiplicative order 6,560. Multiple records may represent isomorphic blocks.

For the complement argument alone, compile only the last executable and run

~~~sh
python -B verify.py --certificate-only /tmp/complement
~~~

This command checks the exclusions on the stored blocks. Coverage requires the two enumerators. The separate command `python -B verify.py --self-test` tests the record format and rejects five examples of corrupted or incomplete data. The earlier uniform alphabets of size 80 and 82 use the [original calculation](seven-label-test.md#reproduction).
