# Recognition from a quartet over the nine-element field

Let $G$ have size sixteen and rank at most four over $\overline{\mathbb F}_3$, with diagonal one and $G_{ij}G_{ji}=-1$ off the diagonal. Fix $j^2=-1$ in $\mathbb F_9$ and write $T=jG$. The opposite off-diagonal entries of $T$ are reciprocal.

**Theorem.** Suppose some principal block on four labels can be put over $\mathbb F_9$ by diagonal similarity. Then the entire array is equivalent, by diagonal similarity and relabelling, to one of the two reference arrays below. The other twelve labels may initially have coordinates in any extension field.

Order the quartet as $0,1,2,3$ and put $t_{abc}=T_{ab}T_{bc}T_{ca}$. By diagonal similarity make $T_{0i}=T_{i0}=1$ for the other three anchors. The block is now specified by
$$
 t=(t_{012},t_{013},t_{023})=(T_{12},T_{13},T_{23}).
$$
Thus the hypothesis is equivalent to $t\in(\mathbb F_9^*)^3$. The only triples admitting completions are
$$
 (1,1,1),\quad(-1,-1,-1),\quad(j,-j,j),\quad(-j,j,-j).
$$

For the reference arrays use the four-by-sixteen matrix $X(i,x)$ in [the field implementation](../checks/field81.py), with rows
$$
\begin{pmatrix}
x&x&x&x&i&i&-i&-i&i&i&-i&-i&i&i&-i&-i\\
1&1&-1&-1&x&x&x&x&i&-i&i&-i&1&-1&1&-1\\
1&-1&1&-1&1&-1&1&-1&x&x&x&x&-i&i&i&-i\\
1&-1&-1&1&-i&i&i&-i&-1&1&1&-1&x&x&x&x
\end{pmatrix}.
$$
Take $\theta^2=2+j$ in $\mathbb F_{81}$ and use
$$
 G(x)=x^{-2}X(-j,x)^{\mathsf T}X(j,x),\qquad x=\theta,\ j/\theta .
$$
Here $(j/\theta)^2=2-j$. Each diagonal entry of the unscaled product is $x^2+3=x^2$. The routine `model` returns $jG(x)$ after diagonal similarity. Both arrays have the required opposite products. Transposition preserves each class since replacing $i$ by $-i$ in $X(i,x)$ simultaneously permutes columns in the last three groups of four. Numbering the columns from one, the permutation is $(5\,7)(6\,8)(9\,12)(10\,11)(13\,15)(14\,16)$.

## The edge operator

Factor $G_{ab}=v_a u_b$ with rows $v_a$ and columns $u_b$ of length four. The dyads $P_a=u_a v_a$ are orthonormal for the symmetric form
$$
 g(P,Q)=\frac{5\operatorname{tr}(PQ)-\operatorname{tr}(P)\operatorname{tr}(Q)}4 .
$$
They form a basis, so both factors have rank four. The exterior dyads form an orthonormal basis of the twelve-dimensional orthogonal complement $W$ of the four anchor dyads. Write $c(P)$ for coordinates in $W$, use $g$ also for the metric matrix and put $H=g^{-1}$. The columns $c_h=c(P_h)$ at the twelve exterior labels satisfy $\sum_h c_h c_h^{\mathsf T}=H$.

Choose distinct anchor indices $i,k$ and set
$$
 f(P)=5v_iPu_k,\quad Z=\sum_h f(P_h)c_hc_h^{\mathsf T},\quad M=Zg .
$$
Then $Mc_h=f(P_h)c_h$. Let $\Phi$ denote the linear map on symmetric matrices taking $c(P)c(P)^{\mathsf T}$ to the thirty-six two-by-two minors of $P$, or of its invertible left and right transform in the regular chart below. Each exterior dyad has rank one, so
$$
 \Phi(M^dH)=0,\qquad M^dH=\sum_h f(P_h)^d c_h c_h^{\mathsf T}\quad(d\ge0).
 \tag{1}
$$
In addition, $5v_a P_h u_a=1$ for all anchors $a$. Rank one implies that for every column $b$ and row $a$,
$$
 f(P_h)v_kP_h b=v_iP_h b,\qquad
 f(P_h)aP_h u_i=aP_h u_k .
 \tag{2}
$$
Each identity $f\ell=\ell'$ of this kind gives $\ell Z=\ell' H$ in coordinates. Together with symmetry and $\Phi(Z)=0$, these are linear restrictions on $Z$.

## Coordinates and dimensions

Write $G_A=VU$ for the quartet block with anchor rows $V$ and columns $U$. If $G_A$ is nonsingular, both factors are invertible. Set $A=G_A^{-1}$ and $B=5VPU$. On $W$ all diagonal entries of $B$ equal $\tau=\operatorname{tr}P$, and $\operatorname{tr}(AB)=5\tau$. The metric becomes
$$
 g(P,P')=\frac{\operatorname{tr}(B A B' A)-5\tau\tau'}{20}.
$$
Use edge $(0,1)$, so $f=B_{01}$. The first six coordinates are $\tau,B_{10},B_{12},B_{13},B_{20},B_{30}$. On an exterior dyad, multiplication by $f$ takes them to $B_{01},\tau,B_{02},B_{03},B_{21},B_{31}$ by (2). Eliminate the first remaining off-diagonal entry in row order with nonzero coefficient in $\operatorname{tr}(AB)$, and use the other six as coordinates. The first six rows of $Z$ are determined. The checker verifies that the minors give nine independent linear equations on the remaining twenty-one symmetric entries, leaving twelve parameters.

Each singular block in the list has rank three. Up to change of basis there are three factorizations to consider. If $V$ is invertible use $(V,U)=(I,G_A)$, and if $U$ is invertible use $(G_A,I)$. Otherwise both have rank three and $\operatorname{im}U$ is complementary to $\ker V$. Use the three pivot columns of $G_A$ and a zero column for $V$, and its reduced row echelon form for $U$. These choices follow by using preimages of the pivot columns in $\operatorname{im}U$ and a last basis vector in $\ker V$.

In the singular chart work with $P$ directly. Solve the four independent linear equations $5v_a P u_a=\operatorname{tr}P$ and take the twelve free entries as coordinates. Impose (2) for the four standard rows and columns, and $\Phi(Z)=0$. On all fifteen singular cases the system in seventy-eight symmetric entries is either inconsistent or has rank sixty-six. The edge used in each case is specified in `tasks` and `more_tasks`.

## A finite certificate over the algebraic closure

For each consistent chart substitute the affine twelve-parameter family into (1) at $d=2,3,4$. The checker computes the coefficient matrices recursively from $H$ and $M$, retaining a row basis at each degree. A geometric completion gives a common zero of these equations.

Monomials through degree four are indexed by nondecreasing four-tuples from $0,\ldots,12$, padded on the left with zeros, in increasing lexicographic order. Index zero is the constant monomial. This is the restriction of a graded monomial order: at equal degree the first difference between the sorted lists is preserved by inserting the same variable in each. There are 1,820 monomials. Each certificate step starts from an input equation or multiplies a previously normalized row of degree at most three by one variable. It eliminates earlier pivots in decreasing monomial order and checks the new leading index before normalization. Every resulting row belongs to the ideal of necessary equations.

A constant pivot excludes all geometric solutions. In a positive case the replay checks that all degree-three and degree-four monomials are pivots and that exactly $n$ monomials through degree four are left. Every monomial of higher degree has a degree-four factor, so repeated leading reduction shows that the quotient algebra has dimension at most $n$, also after extending scalars.

For each positive representative, order the anchors in both reference arrays in every possible way and normalize the first row and column of $T$ off the diagonal. For each matching quartet the exterior columns give
$$
 B_{ab}(P_h)=T_{ah}T_{hb}.
$$
The checker reconstructs $Z$ and counts exactly $n$ distinct points. This count uses the actual matrices $Z$. The target obtained by dividing the number of ordered matches by 48 is independently checked by this count. Distinct geometric points give independent evaluations by the Chinese remainder theorem, so these points exhaust the solutions of the necessary equations.

Finally, on each reference array no value of $T_{ih}T_{hk}$ occurs more than twice for a fixed edge. The eigenspaces of $M$ therefore have dimension at most two. If two exterior dyads belong to the same eigenspace, both pairs of factors are independent by the nonzero two-label determinant $1-1/5$. A combination with two nonzero coefficients has rank two. Hence the only rank-one points in each eigenspace are the given dyad lines, and trace one fixes their scales. The common quartet block fixes the anchor factorization up to basis change in this nonsingular chart. This recovers the full array up to scaling the individual factors reciprocally and permuting the exterior labels.

## Coverage and verification

Relabelling the anchors and simultaneous reciprocation of the three entries of $t$ (transposition) partition the 512 triples into 29 orbits. The checker verifies disjointness and coverage using only those operations. Componentwise cubing is used only to order one group of certificate records. The coverage check omits cubing because it sends $j$ to $-j$.

| Quartet case | Representatives | Outcome |
| --- | ---: | --- |
| Constant signs | 2 | $n=2$ for each sign |
| $(j,-j,j)$ and its reciprocal | 1 | $n=12$ |
| Other nonsingular blocks | 21 | Constant pivot |
| Singular blocks | 5 | Five linear contradictions and ten constant pivots across fifteen factorizations |

The [Python checker](../checks/check_quartet_3.py) reconstructs the systems, checks archive hashes and invokes the [C++17 verifier](../checks/quartet_quadratic.cpp) on temporary files. The [first archive](../checks/quartet_3_paths.zlib) contains 27 systems and the [second](../checks/quartet_3_extra.zlib) contains seven. The two archives specify 54,530 pivot steps. Coefficients in the reconstructed systems use the encoding $a+3b$ for $a+bj\in\mathbb F_9$. Each witness step is a triple of little-endian 16-bit integers indexing the source, variable and pivot. The verifier reduces its coefficient buffers after at most 300 additions. Components before reduction are at most $2+300\cdot8<2^{16}$.

Use a little-endian machine with Python, NumPy and a C++17 compiler. From the repository root, with assertions enabled, run

```sh
c++ -O3 -std=c++17 checks/quartet_quadratic.cpp -o /tmp/qverify
python -B checks/check_quartet_3.py /tmp/qverify
```

In a Visual Studio Developer PowerShell use

```powershell
cl /nologo /O2 /EHsc /std:c++17 checks\quartet_quadratic.cpp /Fo"$env:TEMP\qverify.obj" /Fe"$env:TEMP\qverify.exe"
python -B checks/check_quartet_3.py "$env:TEMP\qverify.exe"
```

The checker requires all 34 systems to pass. Its summary counts orbits of quartet data, and the theorem concerns reduction in characteristic three. For a physical input whose reduction matches a reference chart, the [lifting theorem](reference-lifts.md) gives the complex conclusion.
