# Laurent interpolation and the degree-eighteen identity

Consider a SIC of sixteen lines in $\mathbb C^4$. Use the [six-label sums and balanced graphs](oriented-moments.md) with $A_D=F_D-F_{D^t}$, and write $d_i$ for the semidegree of vertex $i$.

**Two bounds.**

1. For every balanced graph, $A_D=0$ if $\sum_i d_i\le18$.
2. Suppose any four representatives are independent. If the SIC is nonstandard, there is a marked word with a nonreal injection sum, length between $7$ and $653$, no opposite letters, each multiplicity at most $560$, and product of successor multiplicities at most $11\,531\,520$.

The lower endpoint follows from the first bound by inclusion-exclusion. The upper endpoint uses interpolation on a smallest set of positions where the multiplicities of ordered configurations distinguish the SIC from its conjugate. A standard SIC has real sums in every length by its antiunitary symmetry. The [classification](unrestricted.md) establishes reality for every SIC. The two bounds here follow independently of that classification.

## Degree eighteen

Apply the loop, opposite-pair and degree-zero, one and two reductions from the [balanced graph proof](oriented-moments.md#balanced-graphs). We already have vanishing up to degree sixteen and also when $\sum_i\max(d_i-2,0)\le6$. After reduction all semidegrees are at least three. With six vertices and at most eighteen edges they must all be three, a case of the second bound. At most three vertices give a graph isomorphic to its reversal. This leaves four and five vertices.

Enumerate nondecreasing degree sequences at totals seventeen and eighteen and fill the rows subject to the given column sums, zero diagonal and absence of opposite arcs. Discard graphs isomorphic to their reversals and identify relabellings and reversal. The [checker](../checks/check_flow18.py) performs this enumeration and verifies the fourteen remaining pairs by integral identities.

Use the rank-four relation $E(R,C,H)=0$ defined in the [preceding certificate](oriented-moments.md#the-integer-certificate). In [flow18.txt](../checks/flow18.txt) the first line gives the number of determinants and the number of combinations. Each of the next 2,631 lines stores the two five-digit lists $R,C$ followed by $H$ in row order. Every determinant has at most seven vertices and every term at most 23 edges. Each of the final fourteen lines gives alternating zero-based determinant indices and integer coefficients. There are 9,508 terms across these combinations.

Expand each alternating sum and apply the graph reductions, replacing previously proved zero terms by zero. The checker scales by $5^3$ throughout. Each five in a denominator removes at least two edges and a surviving term has at least seventeen edges. All divisions are checked for zero remainder. After discarding terms settled on earlier lines, each combination has a single nonzero coefficient. Since this coefficient multiplies the difference of a graph and its reversal, that difference vanishes. The resulting set agrees exactly with the enumeration.

The [six pairs at word length seven](oriented-moments.md#the-first-remaining-length) now reduce to five. The matrix with rows `0300 0050 1004 2200` has degree seventeen. The other five have degree nineteen. The equivalence proved there shows that resolving these five sums would settle length seven. The degree-eighteen certificate alone does not address these five pairs. Antiunitary symmetry gives their vanishing.

## The first asymmetric configuration size

Put $t_{abc}=5\sqrt5\,G_{ab}G_{bc}G_{ca}$ on distinct labels. These numbers have modulus one. Cyclic permutations preserve them and reversing the orientation takes the inverse. The **color** of a triangle is its phase up to inversion. An ordered configuration is specified up to a unitary and independent rephasing by all triples through one mark. Indeed, after making the first row positive, these triples give the phases of all remaining entries.

On $s$ positions use all ordered injections into the sixteen labels. Give each resulting table weight $+1$ and its complex conjugate weight $-1$. Combine identical tables and remove zero weights. By [six-line recognition](six-recognition.md), some $s\le6$ gives a nonempty signed support for a nonstandard SIC. A transposition pairs the orientations on three positions, so the first such $s$ belongs to $\{4,5,6\}$. In particular every smaller ordered configuration has a copy with conjugate Gram matrix up to phases.

Fix a mark. Use a variable $z_e$ for one orientation of each pair of other positions, with value the normalized triangle phase through the mark. The full support has size at most $2(16)_s$, where $(16)_s=16!/(16-s)!$. Its projection to coordinates using just $v<s$ positions including the mark has size at most $(16)_v$. Indeed all the conjugate values on those positions already occur among the original injections.

A polynomial isolates any one point of the finite support by multiplying linear factors separating it from all the others. Hence some Laurent monomial has nonzero signed sum. Choose its exponent vector $\alpha$ with minimum norm $D=\sum_e|\alpha_e|$, breaking ties by the least signed lexicographic vector. Invert coordinates as needed to make $\alpha_e\ge0$, carrying along the original lexicographic order. The transported order is still translation invariant. Write $n\ge m\ge l\ge\cdots$ for the sorted exponents.

## Three interpolation inequalities

A list of characters on any subset of the coordinates is independent on the projected support if its exponent vectors can be ordered so that, for every earlier $v$ and later $u$, the translate $\alpha-u+v$ has smaller norm or has equal norm and comes before $\alpha$. Indeed, in a linear dependence choose the last nonzero term $u$, multiply by the character of exponent $\alpha-u$ and sum against the signed weights. Only the chosen term survives. This bounds the number of characters by the projected support size.

* For the box $0\le i_e\le\alpha_e$, order first by the sum of exponents and then by the transported order. Translated exponents stay nonnegative. Thus $\prod_e(1+\alpha_e)\le 2(16)_s$.
* For a single exponent $n>0$, take the powers $0,\ldots,2n-1$. Every earlier power translates to an exponent in $[1-n,n-1]$. Thus $2n$ is at most the number of oriented phases. In particular $n\le b\le560$ for $b$ triangle colors.
* Take two positive exponents $n\ge m$, which need not be the largest. On auxiliary coordinates choose $0\le l_k\le\alpha_k$ with $r=\sum l_k<m$. Test all characters with exponents $i,j\in\mathbb Z$ on the main coordinates and $0\le w_k\le l_k$ on the others satisfying

$$
 0\le p=i+j+\sum w_k<2(n+m-r),\qquad 0\le q=i-j<2(m-r).
$$

For fixed $w$, precisely half the pairs $(p,q)$ have the required parity. Order by $p$ and break ties by the transported order. Write $\Delta$ for the earlier vector minus the later one and put $d=\sum\Delta w_k$. The auxiliary change in norm is exactly $d$ and $|d|\le r$. The translated norm on the two main coordinates plus $d$ is

$$
 \max\bigl(|n+m+\Delta p-d|,\ |n-m+\Delta q|\bigr)+d.
$$

This is at most $n+m$, with equality only if $\Delta p=0$. The negative branch of the first absolute value contributes at most $n+m-1$ using $\Delta p\ge1-2(n+m-r)$. The second contributes at most $n-m+2(m-r)-1+r<n+m$. The tie rule therefore gives independence and the projected support has size at least

$$
 2(n+m-r)(m-r)\prod_k(l_k+1).
$$

For $r=0$ this gives $2(n+m)m$. Any auxiliary total $r$ up to the available tail sum can be obtained by filling the coordinates successively, and $\prod_k(l_k+1)\ge r+1$.

For the length estimates we use a simple product comparison. At fixed total the more concentrated sorted vector has the smaller product of successors whenever it dominates all prefix sums. This follows from concavity of $\log(1+x)$, or by moving units from a smaller positive entry $y$ to a larger entry $x$, since $(x+2)y<(x+1)(y+1)$. Reducing a total only decreases the product.

## Four positions

All three exponents must be positive. With only one or two letters, the triangles have a common edge. Interchanging its endpoints in every injection inverts all letters and gives a real sum.

Suppose $D=n+m+l\ge599$. The support budget is $2(16)_4=87\,360$. If $l\ge4$, reduce to total $599$ while keeping every entry at least four. The vector $(560,35,4)$ dominates this truncation, yet $561\cdot36\cdot5>87\,360$. If $l=1$, the auxiliary test with $r=1$ gives at least $4\cdot597\cdot37$ points. For $l=2,3$ use $r=2$, giving at least $6\cdot594\cdot34$. Both exceed the budget. Thus $D\le598$.

## Five positions

Every quartet now has a conjugate copy. Call a triangle a singleton if no other unordered triangle has its color. Fix an edge $ab$ and collect the third vertices $x$ of all singleton triangles on it. If $x,y$ are two such vertices, any conjugate matching of $abxy$ must preserve each of the singleton triangles setwise, so it fixes $x,y$ and preserves the pair $a,b$. Fixing $a,b$ individually would give a quartet with all triple products real, which [forces standardness](recognition.md). The matching therefore swaps $a,b$.

Take lifts of $a,b$ with positive mutual inner product. The matching is realized by an antiunitary which, after an overall phase change, interchanges the lifts exactly. Thus all these maps induce the same conjugation on their span. Each third vertex has nonzero projection to that span. If there are at least two third vertices, phase each lift to make its projection fixed by this conjugation, possible because a matching fixes its ray. Every such matching that fixes the ray then fixes the lift itself. Applying this to each pair $x,y$ makes their mutual inner product real. Four third vertices would give a real quartet. This proves that each edge belongs to at most three singletons.

At each vertex the number of incident singletons is at most $\lfloor45/2\rfloor=22$. Their total $S_1$ is therefore at most $\lfloor16\cdot22/3\rfloor=117$. Since $2b-S_1\le560$, we have $n\le b\le338$.

Suppose $D\ge654$. The support budget is $2(16)_5=1\,048\,320$. Even using the relaxed cap 340, a total of 689 would give at least $341^2\cdot10$ points by the box bound. Thus $D\le688$. Put $R=D-n-m$. If $R\ge12$, the vector $(340,D-352,12)$ dominates the exponents and the product is at least $341\cdot303\cdot13$, again too large. For $3\le R\le11$ we have $n+m\ge643$ and $m\ge305$. The auxiliary test with $r=3$ gives at least $2\cdot640\cdot302\cdot4$ points. Consequently $R\le2$, so $n+m\ge652$ and $m\ge314$.

Independence for the two largest letters now requires at least $2\cdot652\cdot314=409\,456$ ordered phase pairs. If these letters share an unmarked vertex, projection to four positions gives at most $43\,680$. Otherwise the triangles share only the mark. When the first triangle is a singleton, there are at most $3\binom{13}{2}=234$ choices of the second color, obtained by choosing the shared vertex and the other two labels. Each color pair supplies at most four oriented phase pairs, including conjugates. For $b\le280$ even $4b^2$ is too small. For $280<b\le338$ the count is bounded by

$$
 4[b^2-S_1(b-234)]\le4[b^2-(2b-560)(b-234)]\le408\,720,
$$

since the last quadratic is increasing on this interval. This contradiction proves $D\le653$.

## Six positions

Every five-set now admits an antiunitary taking it into the SIC. Each ordered quartet admits at least six such images. Indeed its twelve extensions by a fifth vertex must be covered, and an image of the quartet fixes the projective antiunitary uniquely. The four rays span and have pairwise nonzero inner products. If three additional rays matched under one map, [seven common lines](six-recognition.md) would force a global antiunitary symmetry.

Suppose a nonreal color occurs on only one triangle $A$. An antiunitary taking $A$ into the SIC must permute it by one of the three odd permutations. On the span $H$ of its three rays each of those permutations determines at most one projective antiunitary. Project the thirteen exterior rays to $H$. None of the projections is zero. At most two exterior rays project to the same direction, since three would lie in the two-dimensional span of that direction and $H^\perp$.

Fix an exterior ray $x$. For each of the three permutations its target must project to a prescribed direction, so the quartet $A,x$ has at most six images. The lower bound forces equality. In particular every permutation occurs, and for each permutation the image of the projected direction of $x$ has exactly two rays above it. This holds for every $x$. Fixing one of the permutations gives an injective self-map of the finite set of occupied directions, hence a permutation. Every occupied direction is therefore doubled, impossible for thirteen exterior rays.

Each nonreal color thus accounts for at least two triangles and contributes two oriented phases. A real color contributes just one phase. There are at most 560 oriented phases, so $n\le280$.

Among the three largest letters two share an unmarked vertex, since there are only five unmarked positions. Projecting to four positions gives $2(m+l)l\le43\,680$ by monotonicity of the two-letter bound. This is automatic for $l=0$. If $m\ge240$ this forces $l\le70$. Otherwise $4l^2\le43\,680$ gives $l\le104$. For $D\ge632$, truncate to total $632$. The vector $(280,280,70,2)$ dominates in the first case and $(280,239,104,9)$ in the second. Both products of successors exceed $2(16)_6=11\,531\,520$. Thus $D\le631$.

## Returning to the six-label test

Use reversed letters for negative powers in the original coordinates. The change from normalized phases to raw triple products is a nonzero real scale. Padding the domain from $s$ to six positions multiplies the injection sum by $(16-s)_{6-s}>0$. All multiplicity bounds are preserved. This gives the claimed word and completes the proof.

[FlowPairing](../lean/Sic4/FlowPairing.lean) proves the triangular independence argument. [FlowDiamond](../lean/Sic4/FlowDiamond.lean) checks the integer intervals, parity count and norm comparisons. [FlowCaps](../lean/Sic4/FlowCaps.lean) derives the three numerical bounds directly from the product inequalities. [FlowCut](../lean/Sic4/FlowCut.lean) takes the construction of a witness satisfying one of these profiles as an explicit premise. The geometric counts, their application to the first asymmetric configuration size, and the assembly of the interpolation bounds are written arguments. The determinant certificates and graph enumeration are checked separately in integer arithmetic.
