# A proper three-part core at height two

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$, residue field $k$, and $q^2=5$. Let $T$ have size 16 and rank at most four over the fraction field, diagonal $q$, and reciprocal off-diagonal entries. Weights are the negatives of valuations.

**Theorem.** A pole of maximum cycle mean $2/3$ cannot have leading rank three. This includes every number of exterior labels. The case with all labels critical was proved in [the full-core proof](dyadic-core.md). Here the critical core may be proper.

We use the exact frame identities of [the moment calculation](dyadic-slopes.md#exact-and-divided-moments) and the two- and three-profile results in [the edge argument](dyadic-edges.md). All sums of vectors of residues below count labels, including repetitions.

## 1. Uniformity of the weights at every exterior label

In a strict maximum-mean gauge a shortest critical cycle has length at most four by the monomial pivot. Every critical cycle has length divisible by three, so there is a critical triangle. Distinct cyclic components would require rank at least six. In the unique component the path lengths modulo three divide the labels into three classes $A,B,C$, with critical edges oriented cyclically. The leading rank of three means the three leading blocks have rank one each. Since every vertex is incident on both sides, the three forward rectangles are full. All internal weights are integers strictly between $-2/3$ and $2/3$ and therefore zero.

Let $x$ be an exterior label. For every $a,b,c$ in the three classes put
$$
u=w(xab),\qquad v=w(xbc),\qquad w=w(xca),
$$
where $w(ijk)$ is the weight of $T_{ij}T_{jk}T_{ki}$. None of these three weights can be two in either orientation, since this would give a critical triangle containing $x$. They are integers summing to two. Hence they form a permutation of $(0,1,1)$.

Use an integral gauge making the weights of $A\to B,B\to C,C\to A$ respectively $0,1,1$. This is possible by comparing potentials within each class and then moving them by class constants. Write $a_x,b_x,c_x$ for the individual weights from $x$ to $a,b,c$, respectively, provisionally allowing dependence on the chosen core labels. Then
$$
u=a_x-b_x,\quad v=b_x-c_x+1,\quad w=c_x-a_x+1.
$$
If the weights on $A$ vary, the two values of $u$ for fixed $b,c$ are zero and one. For every $b,c$ this forces $v=1$ and $b_x=c_x$. Normalize these common weights to zero. Then $a_x$ takes both values zero and one.

Multiply the columns in $A,C$ by two, leaving the other columns unchanged. On the core and $x$ the matrix is integral. Write $\alpha\beta^{\mathsf T},\gamma\delta^{\mathsf T},\epsilon\zeta^{\mathsf T}$ for the three forward leading blocks in cyclic order, all factors entrywise nonzero. In order $A,B,C$ the core reduction is
$$
M=\begin{pmatrix}
0 &\alpha\beta^{\mathsf T}&0\\
0 &G_B&\gamma\delta^{\mathsf T}\\
\epsilon\zeta^{\mathsf T}&0&0
\end{pmatrix}, \tag{1}
$$
where $G_B$ is the internal reduction. The rank is at least three. Every row on restriction to the $A$ columns is proportional to $\zeta^{\mathsf T}$, and every column on restriction to the $A$ rows is proportional to $\alpha$. But the appended row at $x$ is nonzero on precisely the $A$ labels with $a_x=1$, and the appended column on those with $a_x=0$. Both are nonempty proper subsets. Thus the appended row escapes the row space, and the appended column escapes the column space already on restriction to the old rows. The new rank is at least five, a contradiction.

Cycling the classes proves that each exterior label has constant contact valuation on each class. Normalize $b_x=0$ separately for each exterior label. Then the only possibilities are
$$
(a_x,c_x)=(0,0),\ (1,1),\ (1,0),
$$
corresponding respectively to the unique zero among $u,v,w$ being at $AB,BC,CA$. We call the corresponding side the missing side of $x$.

## 2. Regular classes and the budget of new profiles

For a fixed core class, scale each column to units on this class and consider its projective reduction there, called its profile. A class is regular if its internal reduction has rank one and, upon normalization of that internal block to $J$, at least one of its two neighboring profiles is constant. By (1), the rank of $M$ is three plus the rank of the restriction of $G_B$ to $\gamma^\perp\times\beta^\perp$ in the ordinary dot product. If $B$ is not regular, this last rank is one. Indeed vanishing would force $G_B=\gamma h^{\mathsf T}+\ell\beta^{\mathsf T}$ of rank at most two, hence one by the reciprocal triple determinant. Normalization to $J$ would then make one of $\gamma,\beta$ constant. Conversely for regular $B$ the restriction vanishes.

If $B$ is exceptional, the rank of $M$ is four and the one-power factorization argument of [the full-core proof](dyadic-core.md) applies on the core alone. It makes both $A$ and $C$ regular. Moreover each exterior point gives only old profiles on $A,C$. Indeed its row and column are integral on adjoining it to (1), and both lie in the respective spans on the core. On $A$ either its column or its row is fully nonzero, according as $a_x=0$ or $1$. Thus its projective column profile is either $\alpha$ or $\zeta^{-1}$ by reciprocity. The same applies to $C$.

If all three classes are regular, **each exterior label introduces a new profile on at most one class**. To see this suppose its missing side is $AB$. Use the gauge with forward weights $1,0,1$ respectively, and multiply columns on $A,B$ by two. The weights from $x$ to $A,B,C$ can be taken to be $0,1,0$. Indeed the triangle weights are then $(0,1,1)$. The [weight calculation](../lean/Sic4/DyadicGauge.lean) includes all sixteen entries of the four-by-four weight table, with a single representative per class. The core reduction and appended supports now have the form
$$
\begin{pmatrix}
0&\alpha\beta^{\mathsf T}&0&*\\
0&0&\gamma\delta^{\mathsf T}&0\\
\epsilon\zeta^{\mathsf T}&0&J&*\\
0&*&*&1
\end{pmatrix}. \tag{2}
$$
If $x$ introduces a new profile at $A$, its column escapes the column span on the core. If it introduces a new profile at $B$, its row escapes the row span. Both cannot happen as the core has rank three.

It cannot introduce a new profile at $C$. If $\epsilon$ is constant, a column in the core span restricts at $C$ to that constant profile. For a row in the span vanishing at $A$, the coefficients used on $C$ sum to zero. Thus its restriction at $C$ is proportional to $\delta^{\mathsf T}$. If instead $\delta$ is constant, the row always has the constant profile at $C$, and a column in the span vanishing at $B$ restricts at $C$ to a multiple of $\epsilon$. At least one of the two span conditions holds, establishing the claim.

The three weight lists $\chi_A=\alpha\zeta,\chi_B=\beta\gamma,\chi_C=\delta\epsilon$ have zero sum and zero second elementary sum on reduction. As in [the full-core proof](dyadic-core.md) this follows by taking the list of normalized triangle products through a forward pair in the other two classes and scaling it by four. Exactly the desired class contributes at weight two. Thus each class has at least three labels, a constant list has length divisible by four, and any list with precisely two values uses each at least four times.

## 3. No varying regular class

Suppose a regular class has a varying profile. In the present proper-core case the size of one class is at most nine. If the varying profile takes only two values, the weight-list test forces size eight. The other classes then have sizes three or four, one necessarily of size three. At most one exterior label is available. If a size-three class is regular it must vary in three values by the elementary sums, impossible by the next paragraph. If the only size-three class is exceptional, the other regular small class has size four, giving a total of fifteen core labels. At the size-eight regular class the two original profiles occur with at least eight and at least three copies respectively. There are no new exterior profiles there by the exceptional-class argument. Since the internal profile also occurs on the constant neighboring side, its multiplicity exceeds eight, contrary to the two-profile multiplicities.

For a regular class with a varying profile of at least three values, there must be at least five exterior labels having a profile different from both original profiles on that class. This is the final argument of [the edge argument](dyadic-edges.md). Its count uses only the number of labels outside the original two profiles, so labels added to either original profile are harmless. For clarity the moment argument is recalled here.

For any class $Y$ with uniform contact valuations, the restricted dyad of a column of profile $p$ reduces to $Z(p)=p(p^{-1})^{\mathsf T}$. On these sixteen dyads linear evaluations have zero first and second elementary sums, and the evaluation vectors are self-orthogonal, by the polarized frame moment and division by two before reduction. Any three different profiles give independent dyads. Indeed a dependence on at most three terms is impossible since the two factor ranks sum to at least four. Any four containing the constant profile and the varying profile $\chi$ are also independent. A dependence would force both factor ranks to be two, and then any other profile and its inverse would have forms $a+b\chi$ and $c+d/\chi$. Multiplying and equating to one on three distinct coordinates leaves only the original two profiles.

With at most four labels of new profiles the number of odd-multiplicity profiles is even and at most six. Their evaluations are self-orthogonal on just those odd positions. For two or four such positions this violates independence of every two or three dyads, respectively. For six positions the original profiles occur among them, contradicting four-dyad independence. Thus all multiplicities are even. There are now at most two further profiles and all the dyads are independent. Evaluating with the individual indicators forces each multiplicity divisible by four. At most one new profile remains. Both the two- and the three-profile obstructions of [the edge argument](dyadic-edges.md) exclude three distinct values of $\chi$.

If a class is exceptional, both regular classes have no new profiles, excluding a varying one by the foregoing arguments. Otherwise the profile budget permits just one varying class, since there are at most seven exterior labels. The other two classes have constant weight list and hence each has at least four labels. Thus the only possible sizes are $3,4,4$, with exactly five exterior labels, all of new profile at the size-three class. The original profiles there have multiplicities seven and four. The odd-multiplicity profile count is nonzero and even. Two or four positions are impossible as above. With six positions the five new profiles are distinct and the seventh-fold profile occurs as well. These six dyads have span of dimension at most three, so every four have both factor ranks two by the product rank inequality. Thus the six profiles and their inverses each span a two-space. The seventh-fold profile is the constant profile. Take another profile $p$ among the six. It must take exactly two values, since three values would imply the four-dyad independence just proved. Every one of these six profiles belongs to $\langle1,p\rangle$, hence is constant on a common pair of labels in the three-element class. The omitted fourfold varying profile takes different values at that pair. The resulting two residue values have multiplicities twelve and four, contradicting the two-value lemma. Thus no regular class varies.

## 4. If all classes are regular

Their sizes are multiples of four, so on a proper core they are $4,4,4$, with four exterior labels. For a forward pair $a,b$ use the reversed sixteen-term normalized list $qT_{ak}T_{kb}/T_{ab}$. Its reduced sum and second elementary sum vanish. The eight labels in $A,B$ give ones, the four in $C$ vanish and the only other nonzero entries come from exterior labels whose missing side is $AB$. Hence the number missing $AB$ is either zero or at least three. The same holds for the other sides, forcing all four exterior labels to miss the same side.

On a forward pair of that side the four weight-two terms have one common normalized residue, while the other ten terms have weight zero. This contradicts the constant-list divisibility by eight in [the full-core proof](dyadic-core.md), Section 3.

## 5. One exceptional class

Let $B$ be the exceptional class. The regular classes $A,C$ have constant profiles. Their union can be made all ones on reduction by changing the gauge to put the pole on a different side. The [ten-label bound](dyadic-pivots.md#an-all-ones-subarray) and divisibility by four give $|A|=|C|=4$. Thus $3\le |B|\le7$, and the set $Y$ consisting of $B$ and all exterior labels has size eight. Normalize $G_A=G_C=J$, $\alpha=\delta=\epsilon=\zeta=1$. The pole-test list on $B$ is $\beta\gamma$.

Return to (1). Its core rank is four. Each exterior row and column has integral contacts with the scaled core. Interpolation through any unit four-pivot of the core therefore makes all contacts among exterior labels integral and hence units, by reciprocity. In particular every contact from $B$ to $Y$ is a unit.

### Reducing the internal rank of $B$

For $x\in Y$ put $p_x=(\bar T_{bx})_{b\in B}$. The eight matrices $Z(p_x)$ have zero first and tensor second sums, and every linear evaluation has second elementary sum zero. Indeed use the moment argument on $B$ only. The removed columns in $A,C$ each contribute four identical terms, which may be deleted from each of these identities. This argument does not assert uniform contact valuations on $Y$.

The eight dyads span dimension at most four by self-orthogonality. We claim the $p_x$ and their inverses cannot both span dimension at least three. Otherwise choose three labels giving independent factors on both sides. To see existence, start with three independent columns. If their inverses span only a plane, choose a fourth whose inverse is outside it. One of the three original pairs spans a plane missing the fourth column. That pair and the fourth label work since distinct profiles have nonproportional inverses.

Change bases separately in the two factors, making these three dyads $E_{11},E_{22},E_{33}$. If there are no other profiles the independent dyads must have multiplicities divisible by four, impossible. Otherwise all other profiles have the same nonzero matrix up to scale after the three diagonal positions are deleted, since the total dimension is at most four.

To justify the consequence of this deletion, let $I,J$ be the supports of the two factors for another profile in the changed bases. Neither support can be a singleton among the first three indices, as that would make the original profile coincide with one of the first three. Thus the bipartite graph on $I,J$ with all pairs except the deleted positions has no isolated vertices. The visible nonzero entries therefore determine both supports. If the graph is connected, they determine the entire outer product up to scale by propagating factor ratios. Then there are just four independent profiles, again impossible. If disconnected, deleting at most one position from every row and column of a rectangle without leaving isolated vertices forces a two-by-two rectangle with two opposite positions deleted. Indeed any two rows share a neighbor if the column count is at least three, and likewise for columns. Thus every other profile is supported in the same pair of the first three indices on both sides. The unused third basis dyad is a direct summand, with multiplicity at least four by its indicator. The remaining at most four positions still have self-orthogonal evaluation space, since functionals on their span may be taken to vanish on the unused dyad. But the remaining two basis dyads and one further dyad are independent, impossible.

This proves the claim. As $G_B$ and its transpose occur among these columns and their inverses, $\operatorname{rank}G_B\le2$. Normalize this reciprocal block to $J$. Then $\beta,\gamma$ both vary.

### The two exterior equations

Use row coordinates $e_1^{\mathsf T}$ on $A$, $e_2^{\mathsf T}$ on $C$, and $e_3^{\mathsf T}+\gamma_b e_4^{\mathsf T}$ on $B$. The corresponding columns are $e_2$ on $A$, $e_4$ on $C$ and $\beta_b e_1+e_3$ on $B$. This gives exactly (1) with rank four. Write the exterior column and row at $x$ as
$$
(F_x,K_x,r_x,s_x)^{\mathsf T},\qquad (t_x,E_x,l_x,H_x).
$$
Hence
$$
p_x=r_x\mathbf1+s_x\gamma,\qquad
p_x^{-1}=l_x\mathbf1+t_x\beta.
$$
Here $E_x=\overline{2T_{xa}}$ and $K_x=\bar T_{cx}$ for any $a,c$. If $p_x$ is constant then $s_x=t_x=0$ and $l_xr_x=1$. The diagonal identity gives $E_xK_x=0$.

For a pair $a,b$ the scaled fourteen-term list $4T_{ab}T_{bk}T_{ka}$ has four leading terms at $k\in C$ with common residue $\beta_b\gamma_b$. Divide by a unit lift of this residue. The four leading terms are $1+2a_k$ and all others $2u_k$. Its sum is divisible by four and its square sum by eight. Therefore $\sum\bar a_k=\sum\bar u_k$ and $1+\sum\bar a_k+\sum\bar a_k^2+\sum\bar u_k^2=0$, so $\sum\bar u_k=1$. Only exterior labels can contribute to this last sum. Reinstating the common lift and cancelling $\beta_b$ gives the first identity below. The same calculation on $b,c$ gives the second:
$$
\gamma=\sum_{x\ \mathrm{exterior}} E_x p_x,\qquad
\beta=\sum_{x\ \mathrm{exterior}} K_x p_x^{-1}. \tag{3}
$$

### Eliminating the exterior profiles

There is a nonconstant $p_x$ by (3). For such a profile $s_x,t_x$ are nonzero, so $\gamma,\beta$ and $p_x$ distinguish exactly the same pairs of labels in $B$.

If $\gamma$ takes at least three distinct values, there is just one nonconstant projective profile $p$ among the $p_x$. Indeed any other such profile belongs to $\langle1,p\rangle$ and its inverse to $\langle1,p^{-1}\rangle$, so the quadratic argument of Section 3 applies. The two independent dyads on $Y$ must each occur four times. Since $|B|\ge3$ at most one exterior label has constant profile. This label cannot contribute to both equations (3) since $E_xK_x=0$. Hence $\gamma$ is proportional to $p$ or $\beta$ to $p^{-1}$. On $B$ the full sixteen columns now have at most three projective profiles, from $1,p,\beta^{-1},\gamma$. This contradicts the two- or three-profile obstruction, as $p$ has at least three distinct values.

If $\gamma$ takes just two values, the weight list $\beta\gamma$ takes at most two values. Its size being less than eight, it is constant and $|B|=4$. Pick two labels in $B$ where $\gamma$ differs. In the corresponding entry of the eight dyads on $Y$, four terms are one from $B$. Thus the remaining four ratios have zero sum, zero reciprocal sum and zero second elementary sum. Their monic polynomial is $X^4+c$, so they coincide. Every $p_x$ on the four exterior labels is constant on each of the same two parts of $B$, hence the equal ratios imply just one common projective profile there. By (3) this must be the profile of $\gamma$. As $\beta\gamma$ is constant, the full sixteen columns on $B$ now have two profiles with multiplicities four and twelve, again impossible.

This excludes the exceptional class and proves the theorem.
