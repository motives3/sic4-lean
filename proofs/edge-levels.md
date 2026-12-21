# At least six triangle values at every edge in characteristic three

Let $G$ have rank four and sixteen labels over the algebraic closure of $\mathbb F_3$, diagonal one and off-diagonal opposite products $-1$.

**Theorem.** For any distinct $h,k$ the fourteen values $G_{hi}G_{ik}G_{kh}$ with $i\notin\{h,k\}$ take at least six distinct values.

The [seven-product theorem](seven-products.md) builds on this lower bound to exclude six values as well.

Use [the two-anchor coordinates](two-anchor-recovery.md). After dephasing at $h$ the triangle values are $-\lambda_i$. In particular the number of distinct values is independent of the chosen gauge. The proof uses the coordinate identities there, without needing the reconstruction theorem.

## Multiplicities

Each value occurs at most four times: five rows with a single $\lambda$ and their corresponding columns would both be planar. The projections $G$ and $G^{[2]}$ (entrywise square) are idempotent by the frame identities. Their $(h,k)$ and $(k,h)$ entries give
$$
 \sum_i\lambda_i=-1,\qquad \sum_i\lambda_i^{-1}=1,\qquad
 \sum_i\lambda_i^2=\sum_i\lambda_i^{-2}=-1
 \tag{1}
$$
where the sums range over the fourteen exterior labels. A level of multiplicity one or four thus has weight $+1$, one of multiplicity two has weight $-1$, and one of multiplicity three disappears.

Suppose there are at most five levels. The partitions of fourteen with four or five parts of size at most four give this list of numbers of positive and negative levels.

| Positive | Negative | Multiplicities |
| ---: | ---: | --- |
| 0 | 1 | $3,3,3,3,2$ |
| 2 | 0 | $4,4,3,3$ or $4,3,3,3,1$ |
| 1 | 2 | $4,3,3,2,2$ |
| 3 | 1 | $4,4,4,2$ or $4,4,3,2,1$ |
| 2 | 3 | $4,4,2,2,2$ |
| 5 | 0 | $4,4,4,1,1$ |

The first case contradicts the two first powers in (1). In the second the two values have sum $-1$ and product one, hence coincide. In the third, writing $a$ for the positive level, the two negatives have sum $a+1$ and product $a$, again impossible for distinct levels.

With three positives and one negative $d$, the elementary sum and pair sum of the positives are $d-1,1-d$. Their reciprocals have sum and pair sum both $1+1/d$. But taking reciprocals interchanges the original two sums and divides them by the product. Thus both sums must be zero, forcing $d=1$ and $d=-1$.

With two positives of sum $s$ and product $p$, the three negatives have sum and pair sum $s+1,p+s$. Their reciprocals have sum and pair sum $s/p-1,(1-s)/p$. The same interchange gives
$$
 (p+s)(1-s)=(s+1)(s-p),
$$
or $p=s^2$. The positive pair has zero discriminant in characteristic three, a contradiction.

## The five positive levels

Let $c$ be the product of the five levels. The first two elementary symmetric functions are $-1,1$ and those on the reciprocal levels are $1,1$. The monic polynomial of the levels is therefore
$$
 P(X)=X^3(X-1)^2-c(X+1)^2 .
$$
No level equals $0,1,-1$. At a root $x$ we have $P'(x)=x^3(x-1)/(x+1)$.

Let $r_i=(u_i,w_i)$ be the two residual rows concatenated, and $s(x)$ the sum of these rows on a level $x$. Equation (1) of [the coordinate argument](two-anchor-recovery.md) gives
$$
 \sum_{P(x)=0} x^j s(x)=0\qquad (j=-2,-1,0,1).
$$
The four-by-five Vandermonde matrix has a one-dimensional kernel. Interpolating the polynomials of degree at most three at the five roots and taking their degree-four coefficients shows
$$
 s(x)=\frac{x^2}{P'(x)}v=\frac{x+1}{x(x-1)}v
$$
for a fixed row $v$.

Take the two singleton levels $x,y$. Their rows are nonzero and satisfy $r_y=t r_x$, where $t$ is the quotient of the two weights. The square of the weight at $x$ is $x/c$, so $t^2=y/x$. The diagonal of (4) in the two-anchor argument gives $u_x w_x^\mathsf T=x^2-x-1$. Consequently
$$
 y^2-y-1=(y/x)(x^2-x-1).
$$
Since $x\ne y$, we get $xy=-1$. Substitution in the weight quotient gives $xt=c$, so $c^2=x^2 t^2=-1$.

Put $p=x-1-1/x$. The symmetric offset in (4) at this pair is $1+x+y-xy=p$. Both cross terms are $t(x^2-x-1)=cp$. The opposite products thus give
$$
 \bigl(p(1+c)\bigr)^2=-xy=1 .
$$
Since $(1+c)^2=-c$, this forces $p^2=c$. Now $x$ would be a common root of
$$
 A=X^5(X-1)^2-(X+1)^2(X^2-X-1)^2,\qquad
 B=(X^2-X-1)^4+X^4 .
$$
In characteristic three the two polynomials satisfy
$$
 (-X^6+X^5+X^4-X^3-X^2+X+1)A+(X^5+X^3-1)B=1 .
$$
The [Lean proof](../lean/Sic4/EdgeLevels.lean) checks the phase implication, the Bézout identity and the final contradiction from the four scalar equations. The partition and interpolation arguments are separate.
