# A false positive in the first finite window

The [odd moment criterion](odd-moments.md) is a sufficient condition for global uniqueness. Its shortest allowed window has degree $D=2661$. At this cutoff the proposed vanishing test **fails**, even with the [minimal support constraints](minimal-support.md). This is a statement about the test. The functional below cannot come from the normalization of a SIC.

## An explicit target

Fix label $0$ as the mark. On $A=\{0,1,\ldots,6\}$ take the word

$$
 m=(1,2)^{560}(1,3)^{560}(1,4)^{560}(1,5)^{560}(1,6)^{421}.
$$

Exponents here mean repeated letters. The length is $2661$, and the product of the five incremented exponents is $561^4\cdot422=41\,798\,807\,908\,902<2\cdot16!$. There are no reversed pairs. Each label other than the mark occurs at least 421 times. Thus removing one or two passages cannot remove any such label. The [target checks](../lean/Sic4/TernaryStarTarget.lean) include the additional condition on one or two passages in the definition of a local target.

On all words of length at most $D$, put $f(w)=1$ if $w$ is a permutation of the factors of $m$, $f(w)=-1$ if it is a permutation of the reversed word, and zero otherwise. The reversal here swaps the endpoints of every interior letter. The values lie in $\mathbb F_3$. The only permutations in this definition are permutations of the factors. The original window imposes a label permutation through its three-letter rerooting formula only when the expanded word fits.

## Why the truncated system accepts it

* Every nonzero value is at the top degree. All proper marked subsets of $A$ have value zero.
* Loops, letters through the mark and opposite pairs force a zero. The shorter side of each corresponding equation lies below the top degree.
* A directed path of two letters also forces a zero. This handles both moment equations. Every nonempty rerooted word contains such a path, and the original side of the rerooting equation has degree at most $887$.
* If some term in a signed five-minor sum is nonzero, all five row indices agree or all five column indices agree. In either case all 120 terms have the same value before multiplication by the sign. The [sign sum vanishes](../lean/Sic4/TernaryStarMinor.lean).

The [boundary calculation](../lean/Sic4/TernaryBoundaryWindow.lean) works at every positive cutoff for a star word of that degree. The [explicit false positive](../lean/Sic4/TernaryWindowGap.lean) at $2661$ disproves the vanishing premise of the original local test at this cutoff and mark. The proof of the conditional implication is unchanged.

## Why the full equations reject it

Interchange the center $1$ and the mark $0$. In the rerooted word each $(1,j)$ becomes

$$
 (1,0)\,(0,j)\,(j,1).
$$

The first two letters contribute $1/5$ and $1$. The factor of five in the rerooting formula cancels their contribution. The full equation therefore gives $g(m)=g(\rho m)$. Oddness gives $g(m)=-g(\rho m)$, so $g(m)=0$. This cancellation uses the equations with arbitrary suffixes and requires no multiplicativity of $g$. See [the star identity](../lean/Sic4/TernaryStarVanish.lean).

## Adding the missing equations

For a word $v$ write $C_a v$ for the word after deleting letters incident with $a$. Let $d_a(v)$ count off-diagonal letters entering $a$. Every full odd functional satisfies

$$
 g(C_a v)=5^{d_a(v)}g(v).
$$

For a word $w$ and a label permutation $\sigma$, take $v=R_\sigma w$ as in the original criterion. Write $b(w)$ for the number of letters of $w$ whose head differs from $a$. The further equations are

$$
 5^{b(w)}g(C_a v)=5^{d_a(v)}g(w)
 \quad\text{whenever}\quad |w|,|C_a v|\le D.
$$

The intermediate length $3|w|$ may exceed $D$. The [short rerooting test](../lean/Sic4/TernaryShortMoves.lean) proves these equations for every genuine obstruction and proves strict strengthening at $2661$. This rules out every interior directed star. It remains to show that all required target coordinates vanish, or to find an obstruction to this stronger test.
