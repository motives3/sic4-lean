# Oriented moments and the degree-sixteen identity

Let $S$ be sixteen lines in $\mathbb C^4$ with squared overlap $1/5$. Let $G$ be a unit Gram matrix and put $T(i,j,k)=G_{ij}G_{jk}G_{ki}$. Fix six distinct abstract labels $B$ and a mark $a\in B$. A word $w$ lists directed edges between the other five labels. For each letter $e$ let $m_e$ be its multiplicity. Write

$$
 M_w(S)=\sum_{\sigma:B\hookrightarrow\{0,\ldots,15\}}
  \ \prod_{(i,j)\in w} T(\sigma a,\sigma i,\sigma j).
$$

Ordering of the factors is immaterial. We use words with no loops, at most one direction on each unordered pair and

$$
 m_e\le560,\qquad \prod_e(1+m_e)\le11\,531\,520.
$$

**Theorem.** Assume every four representatives of $S$ are independent. If $S$ is nonstandard, some such word of length $7$ through $1155$ has $M_w(S)\notin\mathbb R$. Conversely, the standard SIC has real moments in every length. The lower bound on the length uses the graph identity below and needs no independence hypothesis.

The six labels specify roles in the sum. Relabelling them identifies the tests for any two marked six-sets. The [Lean reduction](../lean/Sic4/FlowMoment.lean) works in characteristic zero and proves the finite test including all shorter words. In the [split test](../lean/Sic4/FlowRange.lean) the short identities appear explicitly as a hypothesis. Their proof here uses an integer certificate outside Lean. The [classification](unrestricted.md) gives an antiunitary symmetry for every SIC. Its permutation acts bijectively on the injections and conjugates each summand, so all moments are real. For balanced graphs the same argument applies to all labellings, since the phases cancel at every vertex. The degree bounds below describe what the graph argument proves on its own.

## Why a nonreal moment would exist

Assume $S$ nonstandard. Choose a [determining six-set](six-recognition.md) of $S$ and mark one of its members. Consider the ordered tables of the ten marked triples on all injections of that set. Also take the complex conjugates of all the tables. Give the first list weight $+1$ and the second weight $-1$.

The original table of the chosen set occurs with positive multiplicity on the first list and never on the second. Otherwise the matching gives an antiunitary symmetry by determination. Interpolating on the finite set of tables now gives a monomial whose signed sum is nonzero. Indeed for each distinct table other than the original, choose a coordinate on which it differs and subtract its value at that table. The product of these linear factors isolates the original. See [missing_nonzero](../lean/Sic4/FlowWitness.lean). A standard input has an antiunitary permutation, which [pairs the two lists](../lean/Sic4/FlowSymmetry.lean).

Both directions of a letter are available. The [Lean table](../lean/Sic4/FlowTable.lean) uses $5T$ on allowed letters, with the others fixed to one. This scaling multiplies a raw signed moment of length $m$ by $5^m$. Take a shortest nonzero word, breaking ties by lexicographic order on multiplicities. An opposite pair has constant product and can be removed. One letter takes at most $16\cdot15\cdot14/3=1120$ values by cyclic invariance, since reversal already includes conjugation. On this set of nonzero values the powers from $-560$ through $559$ span all powers by Vandermonde interpolation. A negative power is a constant multiple of the corresponding power on the reversed letter. This gives the cap of $560$.

The monomial divisors of the chosen word are linearly independent on the list of tables. In a dependence take the last divisor in degree-lexicographic order, multiply by its complementary factor and apply the signed sum. All earlier terms vanish and the last survives. There are at most $2\cdot16!/10!=11\,531\,520$ indices, giving the product bound. At fixed sum one minimizes the product by filling entries to $560$ successively. At length $1156$ the minimum would be $561^2\cdot37$, already too large. [Flow.short](../lean/Sic4/FlowWidth.lean) implements the divisor argument using the trivial valuation. No reduction modulo a prime occurs.

## Balanced graphs

For a nonnegative integer matrix $D$ with equal row and column sums at each vertex put

$$
 F_D=\sum_{h:V\to\{0,\ldots,15\}}\prod_{i,j}G_{h(i),h(j)}^{D_{ij}},
 \qquad A_D=F_D-F_{D^t}.
$$

Here the maps are unrestricted. Write $d_i$ for the common indegree and outdegree of vertex $i$. We prove

$$
 A_D=0\qquad\text{if}\qquad
 \sum_i d_i\le16\quad\text{or}\quad
 \sum_i\max(d_i-2,0)\le6.
$$

In particular every complete contraction by index pairings of at most six copies of $\sum_i P_i^{\otimes3}$ is real. Each tensor copy supplies one freely summed label with three incoming and three outgoing factors. This second bound concerns unrestricted maps. Identifying arbitrary vertices can increase the sum of the excess degrees.

Use the following [local identities](../lean/Sic4/FlowLocal.lean).

* A loop contributes one. An isolated vertex contributes sixteen.
* Remove $t$ pairs of opposite arcs between two vertices. The contribution equals $5^{-t}$ times the graph with these arcs deleted plus $1-5^{-t}$ times the deleted graph with those vertices identified. The two coefficients account for unequal and equal assigned labels.
* At semidegree one sum the intermediate label by $\sum_x G_{ix}G_{xj}=4G_{ij}$. At semidegree two use
  $\sum_x G_{ix}G_{xj}G_{kx}G_{xl}=\frac45(G_{ij}G_{kl}+G_{il}G_{kj})$.
  Both products count even if they agree.

These operations commute with conjugating the sum and preserve balance. Neither degree bound increases. In the identification step the merged semidegree is $d_i+d_j-2t$, so its excess is at most the sum of the original two excesses. Each reduction lowers the number of edges or removes an isolated vertex.

A remaining graph has no loops or opposite arcs and all $d_i\ge3$. At most six vertices remain. With at most three vertices the only nonempty possibility is an equally weighted directed triangle, isomorphic to its reversal. For $n=4,5,6$ enumerate nondecreasing degrees with sum at most $\max(16,2n+6)$. Fill one row at a time with the prescribed sum, remaining column capacities, zero diagonal and no opposite arcs. Up to renaming and reversal there are exactly six pairs of graphs distinct from their reversals. Five are cubic on six vertices. The other is

$$
 D_*=\begin{pmatrix}
 0&0&0&0&3\\
 0&0&0&3&0\\
 1&2&0&0&0\\
 2&0&2&0&0\\
 0&1&1&1&0
 \end{pmatrix}.
$$

## The integer certificate

A row of the [certificate](../checks/flow16.txt) after its header gives an integer $c$ and a digit string. Take the first five digits as a row list $R$, the next five as a column list $C$, and the remaining square array in row-major order as a multiplier $H$. Indices begin at zero. Put

$$
 E(R,C,H)=\sum_{\pi\in S_5}\operatorname{sgn}(\pi)
 A_{H+\sum_{j=1}^5 e_{R_j,C_{\pi(j)}}},
$$

where $e_{ij}$ is a matrix unit. The multiplier makes every displayed graph balanced. For each assignment $h$ the positive-orientation part is the multiplier monomial times the determinant of the corresponding five-by-five Gram block. It vanishes by rank four. So does its conjugate. Repeated assigned labels are allowed.

Applying the preceding reductions to the $931$ rows gives the coefficient identity

$$
 \sum_{(c,R,C,H)} c\, E(R,C,H)=576\,A_{D_*}.
$$

This proves $A_{D_*}=0$. The coefficient $576$ is the stored header $72000$ divided by $125$. The five further determinants listed in the [checker](../checks/check_flow16.py) successively have exactly one new reversal pair with a nonzero coefficient. They prove vanishing for the other five pairs.

Run `python -I -B checks/check_flow16.py` from the repository root. The program expands each determinant independently, tracks all coefficients after scaling by $5^{11}$ and verifies every division has zero remainder. The largest graph in these expansions has 22 edges. Every factor of five in a denominator costs at least two edges. The program independently enumerates the reduced graphs in the two claimed ranges and checks equality with the set eliminated by the certificate. No choice of numerical SIC is involved.

## From unrestricted maps to six-letter moments

A product of $m$ marked triples gives a balanced graph of $3m$ edges by adding a cycle $a\to i\to j\to a$ for each letter. The injection sum is obtained by inclusion-exclusion over equalities of assigned labels. Each term is an unrestricted sum for a graph with vertices identified. The bound by total degree therefore proves reality for $m\le5$.

For $m=6$, first suppose some label occurs as both a tail and a head of letters. It has opposite arcs to and from the mark. On injections these cancel to $1/5$, leaving at most 16 edges. The preceding argument applies.

Otherwise the nonisolated labels other than $a$ fall into sources and sinks for the letters. In the inclusion-exclusion expansion, merging the mark with any of these labels turns a triangle into a loop and two opposite arcs, or into three loops. Merging a source and a sink produces opposite arcs at the mark. Either reduction leaves at most 16 edges. Isolated labels affect only counting factors.

The remaining partitions merge only sources with sources and sinks with sinks. If a nonisolated source or sink has semidegree two, its contraction leaves 16 edges. At semidegree one the contraction leaves 17, including a new arc incident to the mark opposite an existing one from the same triangle. Removing this pair suffices. Thus we need consider only semidegrees at least three. Each side has total six, hence at most two vertices. With a single source, swapping it with the mark reverses all triangles. The same holds for a single sink. With two on each side, the two-by-two matrix of letter multiplicities has all row and column sums three and is symmetric. Interchanging the two sides reverses the graph. Every contribution is real.

This proves the short identities used in the theorem. The remaining test requires simultaneous cancellation over all injections, so separate moment constraints on one edge do not suffice.

## The first remaining length

Here are the six matrices needed at length seven, with rows separated by spaces. The test uses the equations $A_D=0$.

```
0300 0050 1004 2200
0300 0006 1300 2040
00003 00003 02010 31000 00330
00003 00003 03000 30100 00240
00003 10020 10020 10003 03300
00004 10020 20010 10002 03300
```

In fact, reality of all moments through length seven is equivalent to these six equalities. Begin with the forward reduction from words to graphs. An initial graph has at most six vertices, at most 21 edges and at most seven edges avoiding the mark. Passing to any partition of its vertices retains these upper bounds when the part containing the mark is marked. During contraction an unmarked vertex can create an edge avoiding the mark only by replacing two such edges. Identification cannot increase the number either. If the mark is to be contracted at semidegree at most two, at most $7+4$ edges remain, so the low-degree theorem applies.

Thus among graphs still requiring a check, we can assume

$$
 17\le d=\sum_i d_i\le21,\qquad d-2\max_i d_i\le7,\qquad d_i\ge3.
$$

There are no loops or opposite arcs. The [row enumeration](../checks/seven_flows.py) gives precisely the displayed six reversal pairs. Run `python -I -B checks/seven_flows.py`. It classifies the pairs without deciding their vanishings.

Conversely, mark a vertex of highest semidegree in a displayed graph. Partition its assignments by the exact equality pattern of the labels. In each resulting injective sum, discard loops. Complete every edge avoiding the mark into a triangle through the mark. Balance implies that the new multiplicities on edges incident to the mark differ from the old ones only by adding or subtracting opposite pairs. These cost nonzero real constants on distinct labels. This expresses the summand as a real multiple of a product of at most seven marked triples. Missing roles can be padded to six by dividing by the positive number of injective extensions. Thus all six sums must be real if the marked moments through length seven are real.

The same counting argument works at larger lengths with $d\le3m$ and $d-2\max_i d_i\le m$ for length $m$. The [degree-eighteen certificate](moment-width.md) settles the first matrix in the list. The five degree-nineteen pairs lie beyond that certificate. Their differences vanish by antiunitary symmetry. The same note gives a shorter upper bound of 653 by a separate interpolation argument.
