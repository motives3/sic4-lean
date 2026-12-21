# At least two triangles at each edge lie outside the nine-element field

Let $G$ have rank four and sixteen labels over $\overline{\mathbb F}_3$, with diagonal one and off-diagonal opposite products $-1$. Write $G^{[s]}$ for an entrywise power and call elements of $\mathbb F_9$ rational in this note.

**Theorem.** For any two labels $h,k$ at least two of the fourteen entries
$$
 G_{hj}G_{jk}G_{kh}\qquad(j\notin\{h,k\})
$$
are nonrational. The count is over labels, allowing equal products. In particular $G^{[8]}$ has sixteen projectively distinct rows and sixteen projectively distinct columns, and its rank is at least five.

Dephase at $h$ so that its row is one. On the fourteen exterior labels the entries in the theorem are $-\lambda_j$ with $\lambda_j=G_{jk}$. Their sum is rational by the [edge moments](edge-levels.md), so a single nonrational entry is impossible. We will prove the following implication without using any classification of four-label blocks.

**Edge to quartet.** If all fourteen $\lambda_j$ are rational, there are distinct exterior labels $r,s$ with $G_{rs}$ rational. Equivalently a rational principal quartet contains $h,k$.

## 1. Possible counts on the eight levels

Assume all the $\lambda_j$ are rational and all exterior off-diagonal entries $G_{rs}$ are nonrational. Fix $i^2=-1$ and put $t=\sum_j\lambda_j^4\in\mathbb F_3$. The sums of powers of orders zero through seven are
$$
 (-1,-1,-1,-1,t,1,-1,1)
$$
by the two positive and two negative moments and their cubes. For each nonzero $l$ the multiplicity modulo three is $\frac18\sum_{m=0}^7 l^{-m}\sum_j\lambda_j^m$, by the geometric series. Thus the residues for each of the two values in each column are

| $l$ | $\pm1$ | $\pm i$ | $1\pm i$ | $-1\pm i$ |
| --- | --- | --- | --- | --- |
| multiplicity mod 3 | $-t$ | $-1-t$ | $t$ | $t-1$ |

By [incidence](incidence.md) every multiplicity is at most four. The following restrictions use complementary levels, meaning $A(a,b)=1+a+b-ab=0$. Use the [two-anchor formula](two-anchor-recovery.md)
$$
 \lambda_s G_{rs}=A(\lambda_r,\lambda_s)+u_r w_s^{\mathsf T},
 \qquad u_r w_r^{\mathsf T}=q_{\lambda_r},\qquad q_l=l^2-l-1 .
$$

* A level $l=1\pm i$ has $A(l,l)=0$. Its principal block is $(u_r w_s^{\mathsf T}/l)_{r,s}$ of rank at most two. This rules out four labels by the [four-dyad trace argument](incidence.md#five-labels-cannot-be-planar-on-both-sides). Indeed four dyads in dimension two would be a basis with sum $I_2$, but the trace of their sum is $4\ne2$.
* If both $i$ and $-i$ occur, each occurs at most twice. Within either level no two $u$ rows are proportional, and the same holds for $w$. Indeed proportionality with ratio $r$ forces
  $(A(a,a)+q_a r)(A(a,a)+q_a/r)=-a^2$.
  For $a^2=-1$ this gives $(r+1)^2=0$, so the cross entry is rational. Between the two levels the two-by-two principal determinant in $(u_r w_s^{\mathsf T})$ is zero, since $q_i q_{-i}=-1$ and the product of the cross entries is also $-1$. Each label on one level therefore shares a $u$ direction or a $w$ direction with each label on the other. It can do so with at most two labels.
* The levels $-1+i,-1-i$ cannot both have size at least three. They are complementary, with $q_l=0$. Within either level the $u$ directions are distinct: two proportional ones would make both cross terms zero and give opposite entries of $G$ equal to one. The $w$ directions are likewise distinct. On three labels of each level the matrix of pairings has rank at most two, and its entrywise reciprocal is the reversed pairing matrix transposed since the cross products equal one. This contradicts the [three-direction argument](residual-complement.md#3-supports-of-the-level-relations).

For $t=0$ the two pairs of levels $\pm i,-1\pm i$ all have multiplicity two, and exactly two of the other four levels have multiplicity three. The [two-triple argument](two-triples.md) gives a rational quartet, contrary to assumption.

For $t=1$ the minimum counts are $2,1,1,0$ per level in the four columns. We must add three at two levels. The first column is already at two, the second is bounded by two since both levels occur, and the third cannot reach four. This would require both levels of the last column to have size three, which was excluded.

For $t=-1$ the minimum counts are $1,0,2,1$. Again two additions of three are required. If neither is in the second column the profile is $442211$, [already excluded](six-levels.md). At most one addition occurs in the second column since the two opposite levels cannot both have size three. An addition in the last column would give a quartet opposite a singleton or two quartets in that column, ruled out by the [complementary singleton obstruction](five-doubles.md#a-quartet-cannot-have-a-complementary-singleton) or the last restriction. Thus we have

* a quadruple at $a=\pm1$ and a triple at $b=i$ (choose the sign of $i$),
* doubles at $1+i,1-i$,
* singletons at $-a,-1+i,-1-i$.

## 2. A rank bound on the singleton Gram matrix

This argument also gives a necessary condition for a general $4322111$ profile over the algebraic closure. Use the residual columns $r_j=(u_j,w_j)^{\mathsf T}$ with bilinear form $H$ given by the block matrix with identity off-diagonal blocks and zero diagonal blocks. Put $c=A(a,b)$ and $g(l)=(1-a/l)(1-b/l)$. Write $S$ for the matrix of three singleton columns in the indicated order, indexed by their levels $x$. At a double $l$ write the columns as $M_l\pm D_l$.

The sum of the columns on level $l$ is $-M_l$. For the other double $l'$ use the weight $(X-a)(X-b)(X-l')/X^2$ in the [one-factor identities](two-anchor-recovery.md). It kills those three levels, giving
$$
 M_l=S\alpha_l,\qquad
 (\alpha_l)_x=\frac{l^2}{x^2}\prod_{v\in\{a,b,l'\}}\frac{x-v}{l-v}.
$$
Set
$$
 F=\operatorname{diag}(g(x))-\sum_{l\ {\rm double}}g(l)\alpha_l\alpha_l^{\mathsf T}.
$$
The [two-factor moments](six-levels.md) with weight $g$ give
$$
 c I_4+SFS^{\mathsf T}H=\sum_{l\ {\rm double}}g(l)D_l D_l^{\mathsf T}H.
$$
This has rank at most two. If $c\ne0$ and $F$ is invertible, put $T=cF^{-1}$. Then
$$
 \operatorname{rank}(S^{\mathsf T}HS+T)\le1 . \tag{1}
$$
Indeed $v\mapsto FS^{\mathsf T}Hv$ injects the kernel on the left of the preceding four-dimensional identity into the kernel in (1). For a kernel vector the image determines $-cv$ after multiplication by $S$. No independence assumption on the singletons is needed.

## 3. A pair with rational cross entries

Take $x=-a$ and $y=-1-ai$. The entries of $T$ at these two positions and the two diagonal entries $d_l=T_{ll}-q_l$ of (1) are as follows. Here $H(r_l,r_l)=2q_l=-q_l$.

| $a$ | $c$ | $\det F$ | $T_{xx}$ | $T_{xy}$ | $T_{yy}$ | $d_x$ | $d_y$ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| $1$ | $-1$ | $-1+i$ | $0$ | $1$ | $-1$ | $-1$ | $-1$ |
| $-1$ | $-i$ | $-1-i$ | $0$ | $1-i$ | $i$ | $1$ | $i$ |

In both rows $d_xd_y=T_{xy}^2$. Writing $s=H(r_x,r_y)$ and using the minor in (1) gives $(s+T_{xy})^2=T_{xy}^2$. Thus $s=0$ or $s=T_{xy}$. The difference of $yG_{xy}$ and $xG_{yx}$ has square
$$
 (A(x,y)-s)^2+xy .
$$
Here a singleton level also denotes its label. In the first row the two possible squares are $1,i$, respectively. In the second they are $i,-1$. Each is a square in $\mathbb F_9$, so the difference belongs to that field. The sum $2A(x,y)+s$ is rational too. This proves the claimed edge-to-quartet implication.

## 4. From the quartet to the power rank

By [quartet recognition](rational-quartet.md), a rational quartet forces one of the two reference arrays. The [reference profiles](../checks/two_anchor.py) have nine or eleven distinct levels at each edge. They cannot all lie in the eight-element group $\mathbb F_9^*$. This excludes a rational edge and proves the first assertion.

In $B=G^{[8]}$ the diagonal and opposite products are one. Two proportional rows are also proportional columns by reciprocity. Dephasing $G$ at one of their labels then gives two columns of ones in $B$. The edge between those labels would have all its levels rational. Thus all sixteen projective points are distinct on both sides.

No principal block of $B$ of size five has rank one. Otherwise, dephasing at one member gives five labels with all entries of $G$ rational. In the normalization of [quartet recognition](rational-quartet.md), scale the first row and column of $iG$ off the diagonal to one. On any ordered three of the other four labels the upper triangular entries must be a constant sign or an alternating list $i,-i,i$ up to sign. The alternating possibility is impossible on four labels: if an entry is $\pm i$, all three outgoing entries from its first vertex must be pairwise opposite, by ordering triples with this vertex first. Hence the four-by-four block has a single common off-diagonal sign $\epsilon$. In $G$ the five-by-five block therefore has diagonal one, off-diagonal entries $1/i$ at the first vertex and $\epsilon/i$ elsewhere in that gauge. An additional sign change at the first vertex makes every off-diagonal entry $\epsilon/i$. The eigenvalues $1-\epsilon/i$ and $1+4\epsilon/i$ are both nonzero, contradicting rank four.

It follows that any six projective row points of $B$ span at least four dimensions. Otherwise their principal block has rank at most three. Rank one was just excluded and rank two is impossible by reciprocity. At rank three restriction is injective on the row span, so the six rows remain projectively distinct. The [rank-three reduction](eight-or-nine.md#3-plane-sections) leaves five labels with principal rank one. The column argument is identical. If $B$ had rank four, the [mixed plane cover](mixed-cover.md) would cover all sixteen labels by a row plane and a column plane. They cover at most ten. This proves the rank bound.

[Lean](../lean/Sic4/EdgeField.lean) checks the linear-map kernel argument and the two quadratic steps. [The finite table check](../checks/edge_field.py) verifies the two sign cases and the arithmetic for the two-triple argument. The quartet classification uses its own exact certificates.

## 5. Counting triangles over the nine-element field

Call an unordered triple rational if its triangle product is rational. Reversing the orientation replaces a product $x$ by $-1/x$, so the definition is independent of orientation. A quartet is rational up to diagonal gauge if and only if all three triangles through one of its labels are rational: dephase there. Thus if any three triangles on a quartet are rational, so is the fourth.

**Counting bound.** At most 211 of the 560 unordered triples are rational. Each label belongs to at most 56 rational triples.

If a rational quartet exists, [the quartet theorem](rational-quartet.md) reduces the count to the two reference arrays. The [direct count](../checks/triangle_counts.py) in each gives 112 rational triples and 21 at every label. Of the 120 unordered edges, 96 lie in two rational triples and 24 in six.

Otherwise any four labels contain at most two rational triangles. Let $m$ be the number of rational triples and $d_e$ the number containing edge $e$. For a rational triple $T$, each of the thirteen other labels can extend at most one edge in $T$ to a rational triple. Hence
$$
 \sum_{e\subset T} d_e\le 3+13=16 .
$$
Sum over rational triples. As $\sum_e d_e=3m$ and $(d_e-5)(d_e-6)\ge0$ for every integer $d_e$, we get
$$
 33m-3600\le \sum_e d_e^2\le16m.
$$
This gives $m\le211$. For the local bound, join two of the other fifteen labels if they form a rational triple with a specified label. This graph has no triangle. The sum of the endpoint degrees on each edge is at most fifteen, so if there are $r$ edges the degree squares sum to at most $15r$ and at least $4r^2/15$. Thus $r\le56$. The [formal counting argument](../lean/Sic4/TriangleCount.lean) checks both bounds from the local sums of incidence degrees.

## 6. Irrational squared real traces over the complex numbers

Let $P_j$ be the unit trace orthogonal projectors of a complex SIC in dimension four. Fix any place of the complex field above three. The [reduction theorem](reduction-at-three.md) supplies a normalized Gram of rank four over a finite subfield of the residue field. For a triple of distinct labels $h,j,k$ consider the condition
$$
 \bigl(\operatorname{Re}\operatorname{tr}(P_h P_j P_k)\bigr)^2\notin\mathbb Q.
$$

This condition holds on **at least 349 unordered triples**, on at least 49 triples through each label, and on at least two through each pair. The counts concern triples, so equal numerical values on different triples contribute separately.

Reduction preserves the diagonal and changes the opposite products from $1/5$ to $-1$. Put $B=\operatorname{tr}(P_h P_j P_k)$. Its conjugate is the reversed trace. These two gauge-invariant products are integral at the chosen place, with product $1/125$. Thus their residues are $x$ and $-1/x$. This uses the reversed product directly and needs no assumption that conjugation fixes the place.

If $(\operatorname{Re} B)^2$ is rational, then $(B+\overline B)^2$ is rational and integral at three, so its reduction lies in $\mathbb F_3$. Hence $s=x-1/x$ satisfies $(s^2)^3=s^2$. Multiplying the difference by $x^6$ gives $(x^8-1)(x^4-1)=0$, so $x\in\mathbb F_9$. Consequently every nonrational residue triple gives the claimed irrationality. Subtract the bounds in Section 5 from $560$ and $105$, respectively, and use the theorem at a fixed pair. The [formal transfer lemma](../lean/Sic4/EdgeField.lean) checks this polynomial implication. The [unit theorem](../lean/Sic4/TernaryIntegral.lean) applies to both orientations at the same place.
