# Third invariant factors and the height of a triangle of unit blocks

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with uniformizer $2$. Put $v(2)=1$. Work in its fraction field, with $q^2=5$. A reciprocal block has diagonal $q$ and satisfies $T_{ij}T_{ji}=1$ for distinct labels. For a square integral matrix $H$, let $s_j(H)$ be the valuation of its $j$th Smith factor in increasing order, taking $+\infty$ for zero.

## A local bound

**Lemma.** If the entries of a reciprocal block $H$ are units and its size is at least four, then $s_3(H)\le3$. If the size is at least five, $s_3(H)\le2$.

Gauge the first row and column off the diagonal to ones by unit diagonal similarity. Eliminating the diagonal pivot $q$ leaves, up to a unit, the matrix $C$ on the other labels given by $C_{ij}=qH_{ij}-1$. It has diagonal $4$ and
$$
 C_{ij}+C_{ji}+C_{ij}C_{ji}=4\quad(i\ne j).
$$
A unit entry has a unit opposite and gives an invertible two-by-two principal block modulo two. Otherwise $C/2$ reduces to an alternating matrix. A nonzero entry again gives a unit two-pivot in this divided matrix. This leaves $C=4D$, where $D$ has diagonal one and
$$
 D_{ij}+D_{ji}+4D_{ij}D_{ji}=1.
$$
Only rank one of $D$ modulo two needs attention. The entries then have the form $z_i/z_j$ with nonzero $z_i$. Opposite ratios add to one, so all $z_i$ are distinct. Relative to one fixed coordinate each other ratio satisfies $x^2-x+1=0$. There are at most three coordinates. If all two-minors also vanished modulo four, a diagonal unit pivot would give ratios modulo four as well. Each ratio $x$ for unequal indices satisfies $x^3=-1$. Three different indices give $xy=z$, contradicting $1\ne-1$ modulo four. Thus $s_2(D)\le1$ and the remaining case has size four.

The Lean proofs `incompatible_unit_ratios` and `three_ratios_repeat` in [DyadicHeight](../lean/Sic4/DyadicHeight.lean) check the two scalar exclusions. The Smith reduction is the argument above.

## Three possibly proper subsets

**Proposition.** Suppose a reciprocal array of rank at most four contains three disjoint sets $A,B,C$ of at least four labels each. On their union suppose the three internal blocks consist of units and that in some diagonal gauge the blocks $A\to B,C\to A$ consist of units while $B\to C$ has constant valuation $-m$ with $m>0$. Then
$$
 m\le s_3(T_{AA})+s_3(T_{BB})+s_3(T_{CC}).
$$
No coverage of the remaining labels or leading rank-one hypothesis is used.

For any integral matrix with $s_j=t<\infty$ there is a $j$-pivot with inverse entries of valuation at least $-t$. Choose a minor of minimum valuation and use the cofactor formula and the determinantal divisors of the Smith form. Equivalently, if $s_j\ge l$, the matrix modulo $2^l$ factors through $j-1$ columns, and conversely. For the converse the image over $O/2^l$ is a submodule of a module with at most $j-1$ generators. Over this principal ideal ring the inverse image of that submodule in a free module on those generators has at most $j-1$ generators. Smith reduction gives the asserted count.

Write $a,b,c$ for the three third valuations and suppose $m>a+b+c$. Eliminate one entry $T_{uv}$ with $u\in B,v\in C$, leaving the rank-at-most-three matrix
$$
 R_{ij}=T_{ij}-T_{iv}T_{uj}/T_{uv}.
$$
Retain the zero row and column. The block $R_{AA}$ agrees with $T_{AA}$ modulo $2^m$. A three-pivot there retains its inverse bound $-a$, since a perturbation times the old inverse is divisible by two. The blocks $R_{BA},R_{AC}$ are integral, so interpolation through this pivot shows that all entries of $R_{BC}$ have valuation at least $-a$. Directly $R_{CB}$ is divisible by $2^m$. The two diagonal blocks $R_{BB}, R_{CC}$ are integral rank-one perturbations of the original blocks. Each correction factors integrally, since the nonintegral factor in the numerator can be grouped with $1/T_{uv}$. Hence their second valuations are at most $b,c$ respectively. Otherwise the original block would factor modulo $2^{b+1}$ or $2^{c+1}$ through two columns.

Choose corresponding two-pivots $P,Q$ on the two diagonal blocks of $R$. In the resulting four-by-four submatrix, eliminating $P$ changes $Q$ by a matrix of valuation at least $m-b-a>c$. The new $Q$ is invertible, impossible at rank at most three.

In particular $m\le9$ on any such three subsets, and $m\le8$ if at least one subset has size at least five. This is a local height bound. It leaves smaller classes or varying weights open.

## A moment restriction at height at least two

Suppose a forward triangle through a fixed ordered pair has fourteen remaining products $t_i$, of sum $2q$ and square sum $-2$. If the products of valuation $-m$ have one common normalized residue and all other products have valuation at least $2-m$, then their number is divisible by eight for $m\ge2$. Scale by $2^m$ divided by a unit lifting that residue. The surviving terms are $1+2a_i$. Their sum is divisible by four and their square sum by eight because every omitted term is a multiple of four. Expanding the second sum gives $4\mid n$ and the first then gives $2\mid \sum a_i$. Thus $2\mid\sum a_i^2$ as well, whence $8\mid n$. The Lean lemma `constant_pole_digit` proves this last divisibility over the ring. Since the uniformizer is two this is equivalent to divisibility of the integer count.
