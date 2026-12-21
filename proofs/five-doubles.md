# A quartet and five doubles cannot be the edge profile

Use the [edge moments](edge-levels.md) over the algebraic closure of $\mathbb F_3$. Suppose a level $a$ occurs four times and each of $d_1,\ldots,d_5$ occurs twice. Denote the elementary symmetric functions of the five $d_i$ by $e_j$, and put $c=e_5\ne0$.

The signed power sums of the edge levels give
$$
 \sum_i d_i=a+1,\qquad \sum_i d_i^2=a^2+1,\qquad
 \sum_i d_i^{-1}=a^{-1}-1,\qquad \sum_i d_i^{-2}=a^{-2}+1 .
$$
In particular $e_1=a+1$ and $2e_2=(a+1)^2-(a^2+1)=2a$. Applying the same identities to the reciprocals gives $e_4/c=a^{-1}-1$ and $e_3/c=-a^{-1}$. These determine
$$
 \begin{aligned}
 \prod_{i=1}^5(X-d_i)
 &=X^5-(a+1)X^4+aX^3+\frac ca X^2+c(a^{-1}-1)X-c\\
 &=(X-a)\left[X^3(X-1)+\frac ca(X+1)\right].
 \end{aligned}
$$
This contradicts $d_i\ne a$ for all $i$. Thus the [six-level reduction](six-levels.md) leaves only $(3,3,2,2,2,2)$, over arbitrary extensions of $\mathbb F_3$.

## A quartet cannot have a complementary singleton

Now take any number of levels. Suppose a quartet occurs at $a$ and $b$ is a distinct level with $A(a,b)=1+a+b-ab=0$. For a label $j$ on $b$ the [two-anchor formula](two-anchor-recovery.md) gives two affine equations on $M_i=w_i^{\mathsf T}u_i$ for each of the four labels on $a$:
$$
 \operatorname{tr}M_i=a^2-a-1,\qquad
 \operatorname{tr}(M_iM_j)=-ab.
$$
Since $M_j$ has rank one, the two linear forms are independent. The four matrices therefore lie in an affine plane and admit a relation with coefficients summing to zero. By [the level-relation test](residual-complement.md#2-levels-at-which-information-could-be-lost), this level and its partner $b$ are both active. The latter must consequently have at least two labels.

[Lean](../lean/Sic4/FiveDoubles.lean) proves the collision directly from the four power sums over any field in which two is invertible. The complementary-level statement uses the geometric projection argument above.
