# Fourth moments on a six-point level

We finish the [parallel-level proof](parallel-levels.md) assuming $j\ne1$, $XY\ne0$. All calculations below are over the algebraic closure of $\mathbb F_3$. The [rank proposition](proportion_rank.md) gives an invertible evaluation matrix. This lets us test whether the specified inner products can arise from pointwise multiplication of coordinate functions on six labels.

## Five quadrics

Use the coordinates in the rank proposition with $r$ in place of its square root $m$ of $j$. Denote the **product** of the original middle entries by $Y$ after inverse rescaling. Set

$$
\begin{gathered}
 j=r^2,\quad F=r^4+r^2-1,\quad D=F/r^4,\quad
 H=j-j/D,\quad Y=(r^4+1)/F,\\
 \tau=1+1/r,\quad A=r-1,\quad
 P=-r^8/F-rt,\quad \Delta=-DP-(j+A)^2.
\end{gathered}
$$

The symbol $H$ here is the scaled constant $th_0$. We have

$$
 r(r^2-1)(r^4+1)F\Delta\ne0,\qquad
 r^8+FP=-rtF\ne0.
$$

Put $z=(1,\ell,p,o,n,q)^{\mathsf T}$ on $s=t\tau$. Thus $u/t=\ell-\tau$, $v/t=\ell+\tau$, $th=p+q$, $tc=p-q$, $x=n+o$, $y=Y(n-o)$. Let $G=[zz^{\mathsf T}]$ with brackets denoting summation over the six labels. Use the two blocks of the rank proposition reordered to match $z$.

The diagonal gives $1-\ell p+\tau q+Y(n^2-o^2)=0$. To write the three equations from the triple, put

$$
 b_\pm(a)=-1-\tau a-q+Yn\ \pm\ (a\ell+p+Yo).
$$

Put $M=(j/D)(\ell-\tau)+p-q$ and $N=(j/D)(\ell+\tau)+p+q$. With $\delta=d/t$, the directed entries at triple index $0$ are $b_+(H),b_-(H)$. At $i=\pm1$ they are $b_+(H+j)+i\delta M$ and $b_-(H+j)+i\delta N$. Their opposite products give

$$
\begin{aligned}
 b_+(H)b_-(H)+1&=0,\\
 b_+(H+j)b_-(H+j)+DMN+1&=0,\\
 M b_-(H+j)+N b_+(H+j)&=0 .
\end{aligned}
$$

Finally $z^{\mathsf T}G^{-1}z=1$ pointwise. Indeed the matrix $V$ with rows $z^{\mathsf T}$ is square and invertible, so $V(V^{\mathsf T}V)^{-1}V^{\mathsf T}=I$.

## Recovering fourth moments from third moments

There are 35 monomials of degree three in the five nonconstant coordinates. The five pure cubes have sums $[z_i^3]=[z_i]^3$. Multiplying each of the five quadrics by each nonconstant coordinate and summing gives 25 linear equations for the 30 other cubic sums. Use indices $1,\ldots,5$ for $\ell,p,o,n,q$ respectively, with $0$ for the constant. Write $abc$ for the sum $[z_a z_b z_c]$.

Give $\ell,p,o$ odd parity and $n,q$ even parity. Four quadrics are even and one is odd. Grouping by parity splits the linear system without forcing any odd cubic sum to vanish. The free variables are

| Parity | Equations | Unknowns | Free cubic sums |
| --- | ---: | ---: | --- |
| Even | 11 | 14 | $115,125,445$ |
| Odd | 14 | 16 | $145,244$ |

The [checker](../checks/proportion_generic.py) verifies the two square minors obtained by deleting these free columns. Their reduced numerators and denominators have factors only among those of $r(r^2-1)(r^4+1)F\Delta(r^8+FP)$. It also verifies the reduced solutions against every original equation. These assertions are in the rational function field in $r,P$. Only the final minors and reduced solutions are specialized, so a zero intermediate pivot imposes no extra restriction on the parameters.

For each pair $a,b$ let $v_{ab}=[z_a z_b z]$. The fourth moments must satisfy

$$
 [z_a z_b z_c z_d]=v_{ab}^{\mathsf T}G^{-1}v_{cd}.
$$

In fact $v_{ab}$ is $V^{\mathsf T}$ times the evaluation vector of $z_a z_b$. Equating the right sides for different pairings gives quadratic equations in the five free variables. Retain the equations of even parity. After adjoining the constant $1$ to the even variables there are ten even-even products and three odd-odd products. The resulting coefficient matrix $B$ has 28 nonzero rows and 13 columns, with the constant square first.

## Polynomial certificates

The remainder is polynomial arithmetic in $\mathbb F_3[r,P]$. Clear the denominators of each row of $B$. The checker verifies that each cleared denominator is nonzero on the parameter set above. To specify the row order, list the pairs of indices from 1 to 5 in lexicographic order with repetition. List unordered pairs of these pairs in the same manner. For each sorted quadruple, subtract the expression at its first occurrence from each later expression. Discard odd quadruples and zero rows. The column order is lexicographic on products from $1,115,125,445,145,244$, omitting products of opposite parity.

Number rows and columns from zero. The following two sets of rows give polynomial certificates.

| Set | Base rows | Additional rows |
| --- | --- | --- |
| I | 0, 1, 3, 27, 5, 2, 6, 8, 26, 11, 13 | 4, 10, 12, 17, 21 |
| II | 0, 1, 3, 27, 5, 2, 12, 15, 21, 10, 24 | 4, 7, 8, 16, 20 |

In each set use the base rows in order to eliminate columns $7,3,8,9,11,4,10,5,6,1,2$ from the additional rows. Carry an identity block through elimination. For each additional row the checker verifies the resulting polynomial identity

$$
 v^{\mathsf T}B=(f,0,\ldots,0)
$$

in **all thirteen columns**. Hence each $f$ must vanish, even at any specialization where this elimination would have encountered a zero pivot. Divide each list of five polynomials by its common gcd after checking that the gcd has only allowed nonvanishing factors.

For each list take the resultant in $P$ of the first polynomial with each of the other four. Any common zero gives a zero of all eight resultants. Their monic gcd is

$$
 r^{566}(r+1)^{50}(r-1)^{77}
 (r^2-r-1)^{17}(r^2+r-1)^{29}F^{232}.
$$

The degree is 1713. Since $(r^2-r-1)(r^2+r-1)=r^4+1$, every factor is nonzero. This contradicts the existence of the six labels.

Run `python -B checks/proportion_generic.py` with python-flint 0.9.0. The calculation uses two indeterminates throughout and does not enumerate field elements.
