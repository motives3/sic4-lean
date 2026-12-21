# An odd moment obstruction over the three-element field

Let $X_a$ be the [complex chart](finiteness-status.md) with one marked row fixed to ones. The full chart includes non-Hermitian solutions. Write $Y_a$ for its quotient by simultaneous permutations of rows and columns fixing $a$.

**Counting gap.** If a physical SIC inequivalent to the standard one exists, then

$$
|X_a|\ \ge\ 2(16!/48)+2\cdot16!=42\,717\,362\,688\,000,
\qquad |Y_a|\ge34.
$$

The [reference fibre theorem](reference-lifts.md) gives $2(16!/48)$ distinct labelled points, with one physical and one nonphysical branch. They contribute at least two pointed classes. A nonstandard configuration would have trivial projective unitary group and no antiunitary symmetry. Its complex conjugate therefore lies in a different unitary orbit. Each contributes $16!$ labelled points and sixteen choices of the marked line after all other labels are forgotten. None can be a reference lift. Lean checks the [disjoint orbits](../lean/Sic4/TernaryAsymmetric.lean), the [labelled count](../lean/Sic4/TernaryGap.lean) and the [pointed count](../lean/Sic4/TernaryPointed.lean). The second count gives a target for an upper bound. We have no proof that $|Y_a|\le33$.

## Why take sums before reducing?

Two different points of a complex variety can have the same reduction. Even the sum over a single relabelling orbit can reduce to zero in characteristic three. To retain information, we use all monomials at once and normalize the resulting functional before reducing. This requires neither smoothness of the special fibre nor division by a group order in the residue field.

A letter is an ordered pair of labels. A word $w$ stands for the product $m_w(G)$ of the indicated matrix entries, with $m_\varnothing=1$. Suppose $P_i$ are $r>0$ points whose letters have integral values at a valuation $V$. Put

$$
L(w)=\sum_i c_i m_w(P_i).
$$

The coefficients $c_i$ may have poles. A nonzero $L$ reaches its largest valuation norm at a word of length at most $r-1$. Indeed, if the words of length at most $r-1$ have norm bounded by $B$, fix an index $i$ and a letter $e$. The expression $L(ew)-P_i(e)L(w)$ is a sum on the other $r-1$ points. It is bounded by $B$ for $|w|\le r-2$. Induction on the number of points bounds this difference for every $w$, with the one-point case immediate. Induction on word length now bounds $L$. There are finitely many short words. See the [maximum lemma](../lean/Sic4/TernaryMoments.lean).

Choose a maximizing word $w_0$. The functional $L(w)/L(w_0)$ is integral on every word and reduces to a functional $g$ with $g(w_0)=1$. Every integral polynomial relation valid on the original points, multiplied by any monomial, gives a linear equation for $g$. Apply the relation to the entire normalized sum before reducing. This is the [relation transfer](../lean/Sic4/TernaryEquations.lean). In particular $g$ need not be evaluation at a residue point.

## A test with one marked line

For each class in $Y_a$, sum the evaluations over all permutations fixing $a$, with repetitions. These sums are independent in characteristic zero. Given any one matrix in the list, a product of affine linear polynomials can isolate it from the other distinct matrices. For each different matrix choose an entry on which it differs and a linear factor vanishing there. The resulting product is nonzero at the selected matrix. All its copies therefore have total coefficient zero in any dependence. They come from only one pointed class, with positive multiplicity. See [interpolation](../lean/Sic4/TernaryWord.lean) and [independence](../lean/Sic4/TernaryOrbitWords.lean).

The [integrality theorem](reduction-at-three.md) applies to these entire orbits. If a list of $n$ words detects every nonzero residue functional satisfying the relations below and invariant under the permutations fixing $a$, then $|Y_a|\le n$. Otherwise a nonzero complex linear combination would vanish at the listed words. Normalization preserves their zero values and gives a nonzero residue functional. This proves the [pointed criterion](../lean/Sic4/TernaryWordBound.lean). A separating list of 33 words would suffice.

## A test using both orientations

For a putative nonstandard SIC $S$, write $G_p(S)$ for the marked chart of the copy whose label $i$ is $p(i)$ in $S$. Use

$$
L(w)=\sum_{p\in S_{16}} \big(m_w(G_p(S))-m_w(G_p(\bar S))\big).
$$

All $2\cdot16!$ matrices are distinct, so [interpolation](../lean/Sic4/TernaryWord.lean) gives $L\ne0$. At an interior pair $i,j\ne a$, reversing the edge gives the conjugated entry. Leave the anchor contacts unchanged. Let $\rho$ act on words by this rule. For a permutation $\sigma$, let $R_\sigma w$ replace each letter $(i,j)$ by the three edges of the triangle

$$
\sigma a\longrightarrow\sigma i\longrightarrow\sigma j\longrightarrow\sigma a .
$$

Write $b(w)$ for the number of letters whose head differs from $a$. The marked entry is the corresponding triangle product times five when the head differs from the mark. Thus [changing the marking](../lean/Sic4/TernaryMove.lean) and reversing orientation give

$$
L(\rho w)=-L(w),\qquad 5^{b(w)}L(R_\sigma w)=L(w).
$$

The [normalized functional](../lean/Sic4/TernaryOdd.lean) satisfies the same identities. These are homogeneous linear equations with prime-field coefficients. A linear retraction from the residue field onto $\mathbb F_3$ fixing $1$ preserves them and the witness $g(w_0)=1$. This [prime-field step](../lean/Sic4/TernaryPrimeTest.lean) places no degree restriction on the entries of the matrices.

### A bound for the witness

Choose a shortest maximizing word. The diagonal and the anchor contacts are constant units and can be removed. Opposite letters multiply to $1/5$, so at most one direction occurs on each of the 105 remaining unordered pairs.

An interior letter takes at most $16\cdot15\cdot14/3=1120$ values across both orbits. Indeed it is five times an oriented triple product, invariant under cyclic rotations. Reversal already includes conjugation. Fix one letter with values $p_i$ and reverse values $q_i$, where $p_i q_i=d$ is a common unit. Absorb the other letters into the coefficients $c_i$. Weight by $q_i^{560}$ and apply the one-letter maximum lemma to exponent $n+560$, grouping equal $p_i$. Some exponent $m\le1119$ has at least as large a norm. Cancelling common units gives an exponent $m-560$ on the forward letter if $m\ge560$ and $560-m$ on the reverse letter otherwise. Minimal length forces $n\le560$. The [general interval argument](../lean/Sic4/TernaryWordBox.lean) also works with 1121 values.

### Counting divisors

The preceding [bound on each exponent](../lean/Sic4/TernaryLetters.lean) gives $105\cdot560=58\,800$ by addition. A single dimension bound gives a smaller target set. Among all maximizing words choose the first exponent vector $m$ in graded lexicographic order, with an arbitrary fixed order of the letters. For $0\le d\le m$ let $v_d$ be the vector of monomial evaluations on the $2\cdot16!$ labelled points.

The vectors $v_d$ are [linearly independent](../lean/Sic4/TernaryDivisors.lean) in characteristic zero. Given a nontrivial dependence, choose $k$ with coefficient of largest valuation norm, breaking ties by taking the last exponent in the same order. Multiply by $v_{m-k}$ entrywise and apply the signed sum defining $L$. This gives

$$
0=\sum_{d\le m} b_d L(d+m-k).
$$

The term $b_k L(m)$ is nonzero. A coefficient of smaller norm gives a strictly smaller term by maximality of $L(m)$. For any other coefficient of the same norm, $d$ precedes $k$, so $d+m-k$ precedes $m$. That term is also strictly smaller. This contradicts the ultrametric inequality.

It follows that

$$
\prod_e (m_e+1)\le 2\cdot16!,\qquad
|\{e:m_e>0\}|\le45,\qquad
\sum_e m_e\le2661.
$$

Indeed $2^{46}>2\cdot16!$. For the degree bound, fix the sum and move units from the smaller of two positive exponents to the larger until one is zero or the other is 560. Each move decreases the product. At degree 2662 the smallest possible product is $561^4\cdot423>2\cdot16!$. The [integer argument](../lean/Sic4/TernaryConcentration.lean) also covers all higher degrees. The [same witness](../lean/Sic4/TernaryOdd.lean) obeys all three bounds and the earlier orientation restrictions.

## Finite linear system

Fix $D\ge2661$. Use one unknown $g(w)\in\mathbb F_3$ per word of length at most $D$. Identify words up to permutation of their factors. Impose reversal, reanchoring and the following matrix relations after multiplication by each monomial for which all terms fit. Translate every monomial to its unknown, without imposing multiplicativity on $g$.

* $G_{ii}=G_{ai}=1$ and $5G_{ij}G_{ji}=1$ for distinct labels.
* $G^2=4G$ and all minors of order five vanish.
* For every $i,j,k,l$ the polarized relation is

$$
5\sum_u G_{iu}G_{uj}G_{ku}G_{ul}
=4(G_{il}G_{kj}+G_{ij}G_{kl}).
$$

The [finite criterion](../lean/Sic4/TernaryWindow.lean) is sufficient for uniqueness if every solution vanishes on all the target words described above. Equivalently, for each target, its coordinate functional must lie in the row span. Each relation used must fit the chosen window. A larger window may supply more relations. At degree 2,661 a [directed star](window-gap.md) gives a nonzero target coordinate outside the row span. Its functional cannot extend to the full equations. Removing constant factors before checking the degree strengthens the criterion.

One can choose a [minimal marked support](minimal-support.md) of size four to fourteen and set every coordinate on a proper marked subset to zero. This argument uses contraction of paths through a single label with an arbitrary suffix.
