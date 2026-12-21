# Minimal supports for the odd moment test

Suppose a nonstandard four-dimensional complex SIC exists. Fix any mark $a$. The [odd moment construction](odd-moments.md) can be carried out with a set $A$ of labels containing $a$ and a word $w$ on $A$ such that

$$
4\le |A|\le14,\qquad g(w)=1,\qquad
g(v)=0\quad\text{for every word on a proper subset of } A \text{ containing } a.
$$

Here $g$ takes values in $\mathbb F_3$. The [target word](../lean/Sic4/TernaryLocal.lean) retains the degree bound 2,661, the bound of 45 distinct directed edges and the divisor bound $\prod_e(m_e+1)\le 2\cdot16!$. A support includes the mark even when the mark is absent from the letters of $w$.

## Choosing the support

In the signed sum before reduction, choose an inclusion-minimal marked set $A$ on which a word attains the largest valuation norm over all words. To apply the [divisor argument](odd-moments.md#counting-divisors) within $A$, replace every label outside $A$ by $a$ in the evaluation list. The modified list has the same maximum, since every evaluation is an old evaluation on $A$ and words on $A$ are unchanged. Any letter meeting the complement now has constant value, so a shortest maximizing word avoids those letters. The divisor and exponent bounds apply to this restricted list.

Divide the original sum by the value at this word. A nonzero residue on a proper marked subset would give another word attaining the maximum there. This contradicts [minimality](../lean/Sic4/TernaryOdd.lean). A linear retraction of the residue field onto its prime field preserves the equations, the zero values and the normalization.

After deleting letters at $a$ and loops, a word on at most three labels including $a$ has at most two other labels. Swapping them reverses every letter. The functional is [invariant under relabelling](../lean/Sic4/TernaryRename.lean) and odd under reversal, so [the value vanishes](../lean/Sic4/TernarySmall.lean).

## Removing a label

Take $x\in A$ other than the mark and put $B=A\setminus\{x\}$. A passage through $x$ is a pair of letters $(i,x),(x,j)$ with $i,j\in B$. One may supply a missing endpoint using $a$, since its row and column entries are nonzero constants. This [insertion or deletion](../lean/Sic4/TernaryPaths.lean) preserves nonvanishing.

Suppose a nonzero word consists of one or two such passages times a word on $B$, up to reordering and deletion of anchor letters. Sum over the common center of the passages. For one passage use $G^2=4G$, for two use the [polarized identity](odd-moments.md#finite-linear-system). The right side vanishes on $B$, as do the terms with center in $B$. The remaining $16-|B|$ terms agree by relabelling. Thus [the count must vanish modulo three](../lean/Sic4/TernaryContract.lean), or equivalently

$$
|A|\equiv 2\pmod3.
$$

Only sizes $5,8,11,14$ survive **when this one- or two-passage condition holds**. A word with higher incidence need not have this form.

## Why the first nonzero set cannot have fifteen or sixteen labels

[Express](../lean/Sic4/TernaryPack.lean) a nonzero word on $A$ as passages through $x$ times a word on $B$. Choose the least possible number $n$ of passages among all such nonzero expressions, allowing any factor on $B$. We have $n>0$. When $|A|=16$, summing over the first center leaves just $x$ outside $B$. All other terms and the right side vanish by minimality of $n$.

When $|A|=15$, there are two choices $x,y$ outside $B$. The case $n=1$ fails the congruence above. For $n\ge2$ fix the suffix of all but the first two passages and the old word. Write $W_{uv}$ for the moment with first two centers $u,v\in\{x,y\}$. With the suffix fixed, terms with an old prefix and zero or one extra passage through $x$ vanish by minimality of $n$. Tightness then also kills a single passage through $y$. Summing one center at a time and finally both together on the diagonal gives

$$
W_{xx}+W_{xy}=0,\qquad W_{xy}+W_{yy}=0,\qquad W_{xx}+W_{yy}=0.
$$

The last equality uses polarization. Thus $2W_{xx}=0$, a contradiction. This [two-center calculation](../lean/Sic4/TernaryDouble.lean) works with an arbitrary suffix and proves the [upper bound](../lean/Sic4/TernaryLast.lean).

## Finite criterion

For each candidate $A$, impose the previous window equations in degree $D\ge2661$ together with zero rows for all words in the window supported on proper marked subsets of $A$. Test the remaining targets on $A$ subject to the restrictions above. The functional is defined on **all sixteen** labels, so the relations can still involve outside labels. [Vanishing on these targets implies uniqueness](../lean/Sic4/TernaryLocal.lean). At the minimum allowed degree, [an explicit counterexample to this vanishing premise](window-gap.md) satisfies all these truncated constraints. The strengthened equations eliminate that example.
