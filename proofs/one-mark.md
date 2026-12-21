# Two local identities of degree six

Choose a label $a$ before seeing the configuration. Let $G$ be the Gram matrix of any sixteen unit representatives of distinct equiangular complex lines in dimension four. Their common squared overlap is $1/5$. For distinct labels define

$$
q=\sqrt5,\qquad g=\frac{q-1}{2},\qquad
x_{bk}=\Re(5qG_{ab}G_{bk}G_{ka}).
$$

All indices below are different from $a$. The real symmetric array $x$ has fifteen rows. Define

$$
w_b=7q-12-\sum_{k\ne b}x_{bk}^3,\qquad
c=3(q-2),\qquad f(t)=t^3-gt,\qquad h=f(g)=g^3-g^2.
$$

**Theorem.** The configuration is equivalent to the [standard one](../lean/Sic4/Example.lean) by a unitary, individual phases and a permutation if and only if both equations hold for every $b\ne a$:

$$
\begin{aligned}
 w_b(w_b-c)&=0, \tag{1}\\
 \sum_{k\ne b} f(x_{bk})w_k&=(2f(1)-h)w_b+hc. \tag{2}
\end{aligned}
$$

The [equivalence in Lean](../lean/Sic4/StarTest.lean) applies separately at each mark. The [classification](unrestricted.md) implies that all SICs obey (1) and (2). The universal assertion is equivalent to unrestricted uniqueness by [unrestricted_iff_one_mark](../lean/Targets.lean).

After substituting the weights, the top-degree products have the forms $x_{bk}^3x_{b\ell}^3$ and $x_{bk}^3x_{k\ell}^3$. Thus a monomial has degree at most six in real triangle values and uses at most four labels including $a$. The full sums use all sixteen labels.

## Why the equations suffice

Set $F_{bk}=f(x_{bk})$ off the diagonal and $F_{bb}=0$. The [first moment](../lean/Sic4/LinkSums.lean) gives

$$
 (F\mathbf1)_b=7q-12-w_b-2qg=8q-17-w_b.
$$

Write $s=\sum_b w_b$. Sum (2) and use symmetry of $F$. Since $8q-17=2f(1)-h+c+5h$, one obtains

$$
 \sum_b w_b^2=cs+5h(s-3c).
$$

By (1) the left side equals $cs$. As $h\ne0$, we have $s=3c$, so precisely three weights equal $c$. This [moment argument](../lean/Sic4/StarBalance.lean) needs no separate hypothesis about the sum of the weights.

Call the three labels $A$. At any $b\in A$ equation (2) reads

$$
 \sum_{k\in A\setminus\{b\}} f(x_{bk})=2f(1).
$$

For $t\le1$,

$$
 f(1)-f(t)=(1-t)\left((t+1/2)^2+3/4-g\right)\ge0
$$

with equality only at $t=1$. Both terms in the two-entry sum must attain this maximum. Hence all three values $x_{bk}$ within $A$ equal one. Dephasing at $a$ makes the six overlaps on $\{a\}\cup A$ equal to $1/q$. The [positive quartet theorem](../lean/Sic4/ThirdClassification.lean) now applies. See [the cubic maximum](../lean/Sic4/StarPeak.lean) and [the support argument](../lean/Sic4/StarSuffices.lean).

## Why these coefficients occur

In the standard configuration the four Walsh blocks are positive quartets after a change of phases. By the [cubic sums](../lean/Sic4/LinkWalsh.lean), $w_b=c$ for the other three members of the block of $a$ and $w_b=0$ elsewhere. For a member $b$ the sum on the left of (2) is $2cf(1)$. For an exterior $b$, its three real measurements against the other members of the block consist of $g$, zero and one of $\pm\sqrt g$. Thus only the value $g$ contributes, giving $ch$.

Here is a geometric check of the exterior calculation. For the four measured phases $z_1,\ldots,z_4$ of the exterior line the [quartet identities](edge-energy.md#the-four-roots-for-exterior-measurements) give $\sum z_i^2=0$ and $|\sum z_i|^2=2+2q$. For opposite pairs of indices the real parts of $z_i\bar z_j$ have equal absolute values and belong to $\{0,g,\pm\sqrt g\}$. The six real parts sum to $2g$. Irrationality of $\sqrt g/g$ then gives exactly two occurrences of $g$, on an opposite pair. Four unit complex numbers summing to zero can be paired into antipodes, since two unit numbers are determined as an unordered pair by their nonzero sum. Applied to the four squares, this supplies an opposite pair of zeros. The last opposite pair cannot also consist of zeros, since the four cross pairs would then all be orthogonal in the real plane and the two remaining real parts would have modulus one. Thus each vertex sees the claimed three values.

The [kernel calculation](../lean/Sic4/StarWalsh.lean) verifies (2) directly in integer coordinates at the fifteen edges through one reference label. The symmetries used to transfer this check act on the known standard configuration. For a general input the sufficiency proof uses only the angle conditions and (1)–(2).

## Relation to the earlier edge energy

Write $P(t)=t(t-g)(t^2-g)$. The contribution at a single middle label is

$$
 E_a=(s-3c)^2+\sum_{b\ne k}P(x_{bk})^2
       \big((w_b-w_k)^2+(1-x_{bk})w_b^2\big).
$$

Summing over $a$ gives the [earlier energy](edge-energy.md). In fact $E_a=0$ at just one mark suffices. Every nonzero weight then has its entire row in $\{1,0,g,\pm\sqrt g\}$ and all entries equal to one in that row lead to nonzero weights. The [restricted counts](../lean/Sic4/LinkCounts.lean) give two ones and four zeros, and [the cubic sum](../lean/Sic4/StarWeight.lean) gives weight $c$. The first square forces exactly three nonzero weights. They therefore form the [required triangle](../lean/Sic4/StarQuartet.lean). Conversely every standard configuration gives $E_a=0$. This [local energy equivalence](../lean/Sic4/StarLocal.lean) is independent of the degree-six proof.

## Why the sign of the root matters

The polynomial system obtained by dropping conjugation has an extra solution. In that system $G_{ij}=v_i u_j$ for covectors $v_i$ and columns $u_j$ of length four, $G_{ii}=1$ and $G_{ij}G_{ji}=1/5$ for $i\ne j$. Extend $x_{bk}$ to a polynomial on these arrays by taking $5q/2$ times the sum of the two opposite triangle products. It agrees with $x_{bk}$ on Hermitian Grams.

Take a [field embedding](../lean/Sic4/StarConjugate.lean) $\sigma$ of $\mathbb C$ into itself with $\sigma(q)=-q$. Apply it to both factors of the standard Gram. The reciprocal conditions persist. Keeping the positive $q$ in the definition of the polynomial, the new triangle values are $-\sigma(x_{bk})$. By the [transformed cubic sums](../lean/Sic4/StarTwist.lean), the weights are $3q-18$ within a block and $-24$ between blocks. Both values are below $-3$ and violate (1).

In a physical SIC, $x_{bk}\le1$ and $\sum_k x_{bk}^2=6$, so $\sum_k x_{bk}^3\le6$ and $w_b\ge7q-18>-3$. Thus the [reciprocal witness](../lean/Sic4/StarObstruction.lean) cannot represent a physical counterexample. It rules out a proof of (1) from the complex reciprocal equations alone with the sign of $q$ fixed externally.

## A target with rational coefficients

One can keep both conjugate branches in the algebraic search and select the physical one at the end. Use the following quantities, which do not contain a chosen square root:

$$
 y_{bk}=5\Re(G_{ab}G_{bk}G_{ka}),\quad
 p_b=7-5\sum_{k\ne b}y_{bk}^3,\quad
 s_p=\sum_b p_b,\quad
 r=\frac5{162}(s_p-9).
$$

On a physical input $x_{bk}=q y_{bk}$ and $w_b=q p_b-12$. The lower bound on $w_b$ gives $p_b>3$, so $r>0$. On a standard input $s=3c$, hence $r=q$. See [the sign and normalization lemmas](../lean/Sic4/StarRoot.lean).

Define $d(y)=5y^3+y/2$. The [rational test](../lean/Sic4/StarRational.lean) consists of $r^2=5$ together with the following two equations for every $b$:

$$
 5p_b(p_b-3)+72-18r(p_b-2)=0,
$$

$$
 \sum_{k\ne b}\left[5d(y_{bk})p_k+30y_{bk}
       -r\left(12d(y_{bk})+\frac52 y_{bk}p_k\right)\right]
       =\frac{r(13p_b+21)-25p_b-69}{2}.
$$

Indeed $r^2=5$ forces $r=q$ for physical inputs. Substitution then gives precisely (1) and (2). For algebraic arrays one may use the sum of opposite triangles divided by two in place of the real part. Since all coefficients are rational, the transformed standard array also satisfies these equations, with $r=-q$.

The bound of six factors and four labels above applies to the original equations (1) and (2). Substituting $r$ in the rational version can give seven factors of $y$ and six labels. All physical SICs satisfy the rational equations by the classification. Proving them even on the whole reciprocal variety would be stronger.
