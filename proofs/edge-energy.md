# A scalar criterion on the edges

Let $v_1,\ldots,v_{16}$ be unit vectors in $\mathbb C^4$ with squared pairwise overlaps $1/5$. Write $G_{ij}=\langle v_i,v_j\rangle$ with the first argument conjugate linear. For distinct indices put

$$
 q=\sqrt5,\qquad g=\frac{q-1}{2},\qquad
 t_{ijk}=5qG_{ij}G_{jk}G_{ki},\qquad x_{ijk}=\Re t_{ijk}.
$$

The phase $t_{ijk}$ has modulus one. Its real part is unchanged by any permutation of the indices. Use the quartic

$$
 P(X)=X(X-g)(X^2-g).
$$

On an edge $ij$ define the real weight

$$
 w_{ij}=7q-12-\sum_{k\ne i,j}x_{ijk}^3.
$$

**Theorem.** The configuration is unitarily equivalent to the [standard SIC](../lean/Sic4/Example.lean), up to phases and relabelling, if and only if $E=0$, where

$$
\begin{aligned}
 E={}&\sum_i\left(\sum_{j\ne i}w_{ij}-9(q-2)\right)^2\\
 &+\sum_{i,j,k\ \mathrm{distinct}}P(x_{ijk})^2
       \big[(w_{ij}-w_{jk})^2+(1-x_{ijk})w_{ij}^2\big].
\end{aligned}
$$

The second sum runs over ordered triples. Equivalently, the homogeneous real linear system on 120 unordered edges

$$
 P(x_{ijk})\,(y_{ij}-x_{ijk}y_{jk})=0
 \qquad(i,j,k\text{ distinct})
$$

has a nonzero solution. Both tests hold under the original angle conditions alone. See the [scalar equivalence](../lean/Sic4/LinkScore.lean) and [linear equivalence](../lean/Sic4/LinkKernel.lean).

Every term of $E$ is nonnegative. The [three-anchor proof](unrestricted.md) implies $E=0$ on every such configuration. [The unrestricted target](../lean/Targets.lean) identifies this assertion with the original uniqueness problem. A positive value on an exact SIC would certify inequivalence.

## Real parts along three edges

For an edge $ab$ let its list consist of the fourteen entries $x_{abk}$ with $k\ne a,b$. Call the list restricted if its entries lie in

$$
 \mathcal A=\{1,0,g,\sqrt g,-\sqrt g\}.
$$

The [frame identities](../lean/Sic4/LinkSums.lean) give

$$
 \sum_{k\ne a,b}x_{abk}=2q,\qquad
 \sum_{k\ne a,b}x_{abk}^2=6,\qquad
 \sum_{k\ne a,b,c}x_{abk}\,x_{ack}=1.
$$

For the last equality extend the formula for $t$ to repeated labels. Summing the real parts of $t_{abk}t_{ack}$ and $t_{abk}\overline{t_{ack}}$ and dividing by two gives $6+2q x_{abc}$ by the second frame moment. The terms at $a,b,c$ contribute $5,q x_{abc},q x_{abc}$.

Write $u=\sqrt g$. The four numbers $1,g,u,gu$ are linearly independent over $\mathbb Q$. Indeed $g^2=1-g$ and $g$ has negative norm in $\mathbb Q(\sqrt5)$, so it cannot be a square there. In a restricted list the first sum is $2+4g$. There must be two ones, four entries equal to $g$, and equally many $u$ and $-u$. The second sum now forces four entries of absolute value $u$, leaving four zeros. Also, for two restricted lists with inner product one, the constant coefficient of their inner product counts the positions with pair $(1,1)$ or $(g,g)$. This uses $g^2=1-g$ and $u^2=g$. [The counting lemmas](../lean/Sic4/LinkCounts.lean) work with integer coefficients.

**Triangle lemma.** Suppose $x_{abc}=1$ and the three incident lists on $ab,bc,ca$ are restricted. Then the SIC is standard.

On the thirteen exterior labels each list has one remaining entry equal to one and four zeros. At a given exterior label $k$ put $z=t_{abk}$, $w=t_{bck}$ and $v=t_{cak}$. Cancellation of opposite factors gives $zwv=t_{abc}=1$. If $\Re z=\Re w=g$, either $\Re v=1$ or $\Re v=2g^2-1$. The second number is outside $\mathcal A$. If $\Re z=\Re w=0$, the alternatives are $1,-1$, and only $1$ belongs to $\mathcal A$. See [the phase calculation](../lean/Sic4/LinkAngles.lean).

Suppose no two lists attain one together. Each pair of lists has inner product one, so occurs together at $g,g$. At that position the third list has its unique one. Thus whenever a list takes value one, both others take $g$. Two zeros together are now impossible, since they would force a one in the third list. The three sets of positions with value zero or one are pairwise disjoint, requiring $15$ positions among $13$. This [contradiction](../lean/Sic4/LinkPigeon.lean) gives two ones at a common position. Then $zwv=1$ gives the third one. Dephasing the resulting four rays makes every off-diagonal overlap $1/q$. The [positive quartet theorem](../lean/Sic4/ThirdClassification.lean) proves standardness. The complete implication is [triangle_standard](../lean/Sic4/LinkRecognize.lean).

## Propagation of a nonzero coefficient

Take any nonzero solution of the edge equations and an edge $ab$ with $y_{ab}\ne0$. At an exterior label $k$ write $x=x_{abk}$. If $P(x)\ne0$, the three cyclic equations give

$$
 y_{ab}=x y_{bk}=x^2 y_{ka}=x^3 y_{ab}.
$$

Hence $x=1$ and all three coefficients coincide. This proves that the list on every nonzero edge is restricted. Such an edge has two entries equal to one. Either provides a triangle to which the lemma applies, since $P(1)\ne0$. The implication even allows separate unknowns on the two orientations.

Conversely, take a positive quartet and assign weight one to its six edges and zero elsewhere. Triangles inside the quartet have $x=1$. If just two vertices lie in the quartet, $P(x)=0$ as proved below. All other triangles have all coefficients zero. This supplies a nonzero solution. The standard configuration admits a positive quartet after rephasing, and the test is invariant under unitary equivalence.

## The four roots for exterior measurements

Measure an exterior ray against the four unit representatives of a positive quartet and multiply the overlaps by $q$. The resulting four numbers $a,b,c,d$ have modulus one. The [quartet frame](../lean/Sic4/QuartetFrame.lean) and [saturation](../lean/Sic4/QuartetSaturation.lean) identities give

$$
 |a+b+c+d|^2=2+2q,\qquad a^2+b^2+c^2+d^2=0.
$$

Set $x=\Re(a\bar b)$ and $h=\Re(c\bar d)$. These are real parts of the normalized triangle phases. The second identity gives $xab=-hcd$, hence $x^2=h^2$. With $A=a+b$ and $B=c+d$ we have

$$
 |A|^2=2(1+x),\quad |B|^2=2(1+h),\quad
 \Re(A\bar B)=q-1-x-h.
$$

Using $A^2=2(1+x)ab$ and $B^2=2(1+h)cd$ in $2(\Re Z)^2=|Z|^2+\Re(Z^2)$ for $Z=A\bar B$ gives

$$
 x(q-1-x-h)^2=2(x-h)(1+x)(1+h).
$$

If $x\ne0$, then $h=x$ gives $x=g$, and $h=-x$ gives $x^2=g$. This proves $P(x)=0$ for every pair of quartet indices. See [the pair calculation](../lean/Sic4/LinkPairs.lean) and [its application](../lean/Sic4/LinkBorder.lean).

## Evaluating the scalar

For the standard configuration group the labels by their four [Walsh seeds](../lean/Sic4/Example.lean). After changing column signs each group is a [positive quartet](../lean/Sic4/LinkBlock.lean). The cubic sums are

$$
 \sum_{k\ne i,j} x_{ijk}^3 =
 \begin{cases}
 4q-6 &\text{within one group},\\
 7q-12 &\text{between groups}.
 \end{cases}
$$

For a within-group edge this follows already from the restricted counts. [The exact calculation](../lean/Sic4/LinkWalsh.lean) checks both values in the basis $1,q,t,tq$ with $t^2=2+q$, keeping real and imaginary parts separately. Two verified symmetries preserving the block partition move a fixed label to any other. This reduces the integer check to the fifteen incident edges at one label.

Consequently $w_{ij}=3(q-2)$ within a group and zero between groups. Each row has three nonzero entries. The preceding quartet calculation shows that all terms of $E$ vanish. Conversely, if $E=0$ the row sums are nonzero and the second sum forces the edge equations with $y=w$. [Nonnegativity and the zero case](../lean/Sic4/LinkEnergy.lean) hold for arbitrary real weights.

## Size of the remaining identity

After expansion each monomial uses at most five labels and at most fifteen factors $x$. Indeed a summand on $i,j,k$ uses at most two cubic sums, each adding at most one label. The quartic squared contributes eight factors and $1-x$ at most one. Every triangle in such a monomial contains $j$. For a row square all triangles contain the row index. Replacing $x$ by $(t+\bar t)/2$ therefore uses only marked products. Repeated auxiliary labels are allowed and can be separated into equality patterns. This size bound follows by expansion of the displayed formula. The earlier [reality identities](moment-width.md) concern differences under conjugation. Here the quantities to be determined are themselves real.
