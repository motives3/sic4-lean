# A seven-label obstruction for unequal pole orders

Work over an unramified dyadic ring $O$ as in [the cycle-mean theorem](dyadic-slopes.md). Suppose $T$ has rank at most four, diagonal $q$ with $q^2=5$, and reciprocal off-diagonal entries. Dephase at $a$ so all contacts to and from $a$ are one off the diagonal.

**Theorem.** Take three other distinct labels $e_1,e_2,e_3$ and three further distinct labels $b,c,d$. Suppose all nine entries from the $e_i$ to $b,c,d$ are units reducing to one. If $T_{bc},T_{cd},T_{bd}$ have positive pole orders $p,s,r$, then
$$
 p+s-r\le 1 .
$$
There is no assumption on the three pairs among the $e_i$. This strengthens the local test in the [three-quarters argument](dyadic-quarters.md#3-a-seven-label-obstruction-at-integral-weights). No moment or group action is used.

The [Lean statement](../lean/Sic4/DyadicSevenData.lean) uses three nonzero denominators $\alpha,\beta,\gamma$ with zero residue, whose products with the corresponding forward entries are units. In this application use $2^p,2^s,2^r$. If the inequality fails, $\delta=\alpha\beta/\gamma$ is divisible by four. This is the data excluded by [seven_excluded](../lean/Sic4/DyadicSeven.lean). The file uses a sixteen-label ambient array to agree with the rest of the library, and restricts to the indicated labels.

## Proof

Eliminate $a$ and multiply by $q$. On the remaining positions the [marked matrix](../lean/Sic4/DyadicMarkedRank.lean) $B_{ij}=qT_{ij}-1$ has rank at most three. Denote the two triples by $E$ and $Z$, with $Z$ ordered as $b,c,d$. Write
$$
 B[E,Z]=2X,\qquad B[Z,E]=2Y,\qquad H=B[Z,Z].
$$
The mixed blocks are even since the residue of $q$ is one. The [first deviations](../lean/Sic4/DyadicSevenData.lean) satisfy $\bar X=\bar Y^{\mathsf T}$ because every unit reducing to one agrees with its inverse modulo four.

Put $x=\alpha H_{bc}$, $y=\beta H_{cd}$, $z=\gamma H_{bd}$. All three are units. The lower entries $h=H_{cb}$, $k=H_{db}$ and $l=H_{dc}$ reduce to one. The diagonal is four. The [cleared determinant](../lean/Sic4/DyadicSevenPivot.lean) $\alpha\beta\det H$ reduces to $\bar x\bar y\ne0$. Indeed the other terms are multiples of $\alpha,\beta$ or $\delta$. Clearing the adjugate by the same factor makes its entries integral. Its only nonzero residue is $\bar x\bar y$ at $(b,d)$ and its central entry is $16\alpha\beta-\delta z k$, divisible by four. Thus
$$
 P=H^{-1}\in M_3(O),\qquad \bar P=E_{bd},\qquad 4\mid P_{cc}.
$$

By [interpolation](../lean/Sic4/DyadicSevenEval.lean), $B[E,E]=4D$ for $D=XPY$. Hence $D_{ii}=1$ and
$$
 D_{ij}+D_{ji}+4D_{ij}D_{ji}=1 \quad (i\ne j).
$$
In particular the sum of all nine entries is six modulo four. But $\bar D_{ij}=\bar X_{ib}\bar Y_{dj}$. The diagonal and opposite identities make the three entries of this column factor distinct scaled cube roots and the row factor their reciprocals. Both sums vanish. By transposition of the first deviations, the sums on the $b,d$ positions of both factors are even.

In $\sum_{u,v}(\sum_i X_{iu})P_{uv}(\sum_j Y_{vj})$ the only potentially odd entry of $P$ has even factors on each side. All terms with one middle index have an even entry of $P$ and an even outer sum. The term with two middle indices has $4\mid P_{cc}$. This makes the total zero modulo four, contradicting six modulo four. See [seven_sum_impossible](../lean/Sic4/DyadicSevenSum.lean).

## Reading the condition before dephasing

If the original array is $S$, the new entry at $i,j\ne a$ is $S_{ai} S_{ij} S_{ja}$. The gauge is diagonal similarity with left multipliers $S_{ai}$ for $i\ne a$ and one at $a$. The [order-two case](../lean/Sic4/DyadicTriangle.lean) is checked directly on these products in $S$, including preservation of rank. It excludes $p=s=r=2$ whenever the nine mixed residues are one.
