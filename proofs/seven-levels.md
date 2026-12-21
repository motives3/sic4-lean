# What the four scalar moments force at seven levels

Use the [edge normalization](edge-levels.md) over the algebraic closure of $\mathbb F_3$. A positive level has multiplicity one or four, a negative level multiplicity two, and a triple contributes zero. There are exactly eight partitions of fourteen into seven positive parts at most four. The four signed power sums leave exactly five of them as scalar possibilities.

| Profile | Positive, negative | Scalar test |
| --- | --- | --- |
| 4421111 | 6,1 | survives |
| 4331111 | 5,0 | survives |
| 4322111 | 4,2 | survives |
| 3332111 | 3,1 | excluded |
| 4222211 | 3,4 | survives |
| 3322211 | 2,3 | excluded |
| 3222221 | 1,5 | excluded |
| 2222222 | 0,7 | survives |

The cases $(3,1)$ and $(2,3)$ are excluded by the [elementary sum argument](edge-levels.md#multiplicities). For $(1,5)$ the single positive level must occur among the negative levels by the [five-double factorization](five-doubles.md). This argument depends only on the signs in the field.

To check sharpness of the scalar test, let $P$ be the monic polynomial of the positive levels, $D$ the monic polynomial of the negative levels. Write $\widehat{F}(t)=t^{\deg F}F(1/t)$ for a monic polynomial $F$. When $P,D$ have nonzero constant terms and $PD$ is squarefree, the four equations are equivalent to
$$
 \widehat{D}(t)\equiv (1-t)\widehat{P}(t)\pmod{t^3},
 \qquad
 \frac{D(t)}{D(0)}\equiv (1+t)\frac{P(t)}{P(0)}\pmod{t^3}.
$$
Indeed, a signed sum of $-1$ for both positive powers makes the first two elementary symmetric functions on the negative levels equal to those on the positive levels with one extra root $1$. For the reciprocal levels the extra root is $-1$. The implications reverse by Newton's identities since $2$ is invertible.

Here are witnesses with coefficients already in $\mathbb F_3$ and roots taken in the algebraic closure.

| Profile | $P$ | $D$ |
| --- | --- | --- |
| 4421111 | $X^6+X^3+X^2-X-1$ | $X-1$ |
| 4331111 | $X^5+X^4+X^3-X^2+X-1$ | $1$ |
| 4322111 | $X^4+X^3+X-1$ | $X^2-1$ |
| 4222211 | $X^3-X-1$ | $X^4-X^3-X^2+X-1$ |
| 2222222 | $1$ | $X^7-X^6+X+1$ |

Substitution gives the two congruences in each row, and polynomial division gives $\gcd(PD,(PD)')=1$ throughout. Choose the indicated number of quartet levels arbitrarily among the roots of $P$. Any required triple levels may then be taken distinct and nonzero outside the roots of $PD$. Thus further exclusions require more than the four signed power sums alone. These witnesses specify only level values and multiplicities. The [projection bound](level-bound.md) excludes every profile with a quadruple in a full array. Only seven doubles remain possible.
