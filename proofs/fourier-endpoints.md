# Two adjacent Fourier triples are impossible

Let $G$ have size sixteen, rank at most four, diagonal one and opposite off-diagonal products $1/5$. Work over a valued field whose residue field has characteristic zero. Brackets denote reduction of integral elements. Suppose three labels form a bounded block with residue

$$
 H_{ij}=k+(1-k)u_i/u_j,\qquad
 u=(1,e^2,e),\qquad e^2+e+1=0,\qquad 15k(1-k)=4 .
$$

An outside label $x$ is an **endpoint** if all ratios $G_{ix}/G_{jx}$ on the triple are integral and their residues are all one or all $u_i/u_j$. The same choice must work for all pairs.

**Endpoint bound.** At most seven of the thirteen outside labels are endpoints.

**Adjacency obstruction.** No diagonal similarity of $G$ admits two disjoint triples of this form with constant cross-block residues $h$ and $1/(5h)$, $h\ne0$. Both choices of $e$ and both choices of $k$ are allowed independently at each end.

The Lean proofs are [Interior.endpoint_bound](../lean/Sic4/FourierCap.lean) and [no_adjacent_gauge](../lean/Sic4/FourierAdjacent.lean).

## 1. Subtract eight endpoints

Suppose eight endpoints are marked, with counts $a,b$ for the two modes. On the other five labels consider the cyclic ratios $X=G_{0x}/G_{1x}$, $Y=G_{1x}/G_{2x}$, $Z=G_{2x}/G_{0x}$. They satisfy $XYZ=1$ pointwise.

For each of $1,X,Y,Z,X^{-1},Y^{-1},Z^{-1}$ write $\chi$ for its value at the second mode, respectively $1,e,e,e,e^{-1},e^{-1},e^{-1}$. The first mode gives one everywhere. For any two of these functions $f,g$ the sum of products is integral and

$$
 \left[\sum_x f(x)g(x)\right]
   = c+d\chi(f)\chi(g),\qquad
 c=4+5k-a,\quad d=9-5k-b,\quad c+d=5 .
$$

For the derivation take the ratios $i/j$ and $l/m$. Before removing the eight endpoints the [polarized identity](../lean/Sic4/FourierExterior.lean) gives the residue

$$
 20(H_{ij}H_{lm}+H_{im}H_{lj})
 -25\sum_{x=0}^2 H_{ix}H_{xj}H_{lx}H_{xm}.
$$

The [character sum](../lean/Sic4/FourierKernel.lean) evaluates this to $4+5k+(9-5k)(u_i/u_j)(u_l/u_m)$, including repeated indices. Subtraction gives the formula above. Neither $c$ nor $d$ is an integer, since $(30k-15)^2=-15$ in characteristic zero.

## 2. Individual ratios are units

Set $S=c+de,\ U=c+de^2$. The cyclic ratios have first and second sums reducing to $S,U$. The reciprocal ratios have the two in reverse order. A forward and a reciprocal ratio have mixed sum reducing to five.

If a list has any pole, divide the list by an entry of greatest valuation magnitude. The residues are not all zero and have sum and sum of squares zero. At least three entries survive, so at least three original entries have poles. This cannot happen for both a list and its reciprocal, since there are only five sites.

Suppose $X$ has a pole. After interchanging $Y,Z$ if necessary, $Y^{-1}$ has a pole by $XYZ=1$. Thus $X^{-1}$ and $Y$ are integral everywhere. They have three common zeros after reduction. Indeed, if $Z$ is integral, use $X^{-1}=YZ$ at the poles of $Y^{-1}$. Otherwise $Z^{-1}$ is integral and $Y=X^{-1}Z^{-1}$ at the poles of $X$.

The two residue vectors therefore vanish off a common set of two sites. For two entries, twice the sum of squares minus the square of the sum is the squared difference. Applying the same identity to the mixed sum gives

$$
 (10-SU)^2=(2U-S^2)(2S-U^2).
$$

The [difference of the two sides](../lean/Sic4/FourierScalars.lean) is $-18cd\ne0$. Thus $X,Y,Z$ are integral and their product makes them units. The [valuation proof](../lean/Sic4/FourierTail.lean) works in arbitrary value groups.

## 3. Five finite sites cannot have these moments

Now work in the residue field. In the five-dimensional space of functions on the sites use the bilinear pairing $\sum_x f(x)g(x)$. The span of the seven test functions has Gram rank two. The functions $1,X$ already give a nonsingular plane with Gram determinant $cd(e-1)^2$. The radical lies in its three-dimensional nondegenerate orthogonal complement and has dimension at most one.

All differences among $X,Y,Z$ and among their inverses lie in this radical. If $X-Y$ is nonzero, its reciprocal difference $X^{-1}-Y^{-1}=-Z(X-Y)$ is proportional to it. Hence $Z$ is constant on its support. At least one of $X-Z,Y-Z$ is nonzero. Its support is the same, and the same reasoning makes another coordinate constant there. Their product now makes all three constant there. A nonzero constant on a nonempty support cannot sum to zero in characteristic zero.

Consequently $X=Y=Z$ and $X^3=1$ pointwise. Summing $(1+X+X^2)/3$ counts the sites with $X=1$ and gives $c$, a contradiction. See the [five-site argument](../lean/Sic4/FourierFinite.lean) and the [joint obstruction](../lean/Sic4/FourierObstruction.lean).

## 4. A six-label pivot would cover all labels

For two adjacent triples let $P$ be their joint residue matrix. Its two separate Fourier directions are nonzero. The two constant modes are coupled by a matrix of determinant $k_0 k_1-1/5\ne0$, from the equations for $k_0,k_1$. Thus [the rank of $P$ is four](../lean/Sic4/FourierPair.lean).

Take one of the ten exterior labels. Independently divide its six column entries and its six row entries by entries of largest magnitude in their respective lists. Their residues $x,y$ are nonzero vectors. Each product $x_i y_i$ is the same $w$. The scaled corner is integral with residue $5w$. The [rank-four pivot](../lean/Sic4/FourierRescale.lean) gives

$$
 x=P a,\qquad y=b^{\mathsf T}P,\qquad y a=5w.
$$

On either triple the column has form $A+B u_i$ and the row $C+D/u_i$. If $w\ne0$, comparison of the three characters gives $AD=BC=0$. This forces the constant or the Fourier endpoint on that triple.

If $w=0$, a nonzero vector of either form has at least two nonzero entries on its triple. The [supports](../lean/Sic4/FourierProfiles.lean) must therefore occupy opposite triples, say the column on the first and the row on the second. On the second triple, the vanishing column gives $\sum a_i/u_i=0$ and a vanishing constant coefficient. The equation $y a=0$ becomes $C\sum a_i=0$ there. If $C=0$ the row is a pure inverse mode. Otherwise the second sum vanishes and the nonzero cross coefficient forces the sum on the first triple to vanish too. The column on the first triple is then a pure mode. In either case all three entries of the selected mode survive, so the original ratios at that end are units. For a row mode one reads the ratios in reverse order by reciprocity. This is the [off-block pairing argument](../lean/Sic4/FourierLink.lean).

Each triple contributes three constant endpoints at the opposite end. Every exterior label contributes at least once. The two endpoint sets would cover all sixteen labels, whereas their [total capacity is at most fourteen](../lean/Sic4/FourierCover.lean).
