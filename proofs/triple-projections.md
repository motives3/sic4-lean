# Projection ranks at a triple level

Use the [two-anchor coordinates](two-anchor-recovery.md) in characteristic three. Let $I$ be three exterior labels with common level $a$ and $J$ the other eleven. By [exclusion of four labels on one level](level-bound.md), no label of $J$ has level $a$.

**Hypothesis.** No distinct level $c$ satisfies $1+a+c-ac=0$. This is automatic for $a^2=-1$ and for $1-a-a^2=0$. We prove an exact projection rank in this setting and exclude $a^2=-1$.

Write $B=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$ for the upper pairing in Section 1 of the four-label argument and $\langle\, ,\,\rangle$ for the inverse pairing on upper linear forms. Use the same slots on both sides. On the fourteen exterior labels the upper slots are $(1,\lambda)$ on both sides, the residuals are $u,w$ and the scalar weight is $v=1/\lambda$. The anchors have zero residuals and weight one. Their upper pairs are $(-1,1),(1,1)$ at $h$ and the reverse at $k$. Define the upper form $A=(1+a,1-a)$ and put $b=\langle A,A\rangle=1-a-a^2$. Left and right evaluations of any upper form $L$ are denoted by $L_x,L_y$.

## 1. No zero denominator

We claim both $A$ evaluations are nonzero outside $I$. On the anchors they are $a,-1$ in the two orders. For $b=0$ the only root of $A(1,\lambda)$ is $\lambda=a$. For $a^2=-1$ the only root is $-a$. We exclude this latter level next.

On the triple at $a^2=-1$ the three $u$ directions are distinct, as are the three $w$ directions. Indeed by [the proportionality calculation](edge-field.md#1-possible-counts-on-the-eight-levels), proportionality on either side would give ratio $-1$ and an entry in $\mathbb F_9$. This gives a [rational quartet](rational-quartet.md) with the two anchors and hence a reference array, whose edge levels have no triples by the [checked profiles](../checks/two_anchor.py). If a label at $-a$ existed, the two-by-two matrix of residual products with any one label of the triple would have determinant zero since $q_a q_{-a}=-1$ and the two cross products also multiply to $-1$. Here $q_l=l^2-l-1$. Such a label would share either a $u$ or a $w$ direction with each of the three. This is impossible by distinctness in each list.

## 2. A projection of rank at least seven

Take the upper functional $F=(-a,1)$ so that $F=0$ on $I$ and $F\ne0$ on $J$. Form
$$
 C_i=(A_x,u_i)(A_y,w_i)^{\mathsf T}.
$$
These are outer products of three-entry columns. They span all $3\times3$ matrices by projecting the dyad basis. The first frame identity gives $\sum_i v_i C_i=\operatorname{diag}(b,1,1)$.

We show this matrix already belongs to the span outside $I$. If $b\ne0$, $\langle A,F\rangle=0$ and $\langle F,F\rangle=b$. The quartic frame identity with one extra $F$ slot from each side gives
$$
 \sum_i v_i^2 F_x F_y C_i=-b\operatorname{diag}(b,1,1).
$$
If $b=0$, take any upper form $L$ with $\langle A,L\rangle\ne0$ and use extra slots $A_x,L_y$ instead. This gives
$$
 \sum_i v_i^2 A_x L_y C_i=-\langle A,L\rangle\operatorname{diag}(0,1,1).
$$
Here $A$ pairs to zero with every projected slot, and $A_x=0$ on $I$. Either identity gives the claim, so $\sum_{i\in I}v_i C_i$ lies in the span outside $I$. As all $v_i$ are nonzero, the outside span has dimension at least $9-2=7$.

## 3. Weighted orthogonality

On the thirteen labels outside $I$ put $U=u/A_x,W=w/A_y$. The projected products, after division by $A_x A_y$, have coordinate span
$$
 Y=\langle 1,U,W,U_r W_s\rangle.
$$
Both anchors have the same normalized projection. On the resulting twelve points write $V=\langle1,U,W\rangle$.

For $b\ne0$ use the weight $v^2 F_x A_x A_y^2$, and for $b=0$ use $v^2 A_x^2 A_y^2$. Both choices are nonzero throughout $J$. Merge the two anchor weights by addition. We have
$$
 V\perp Y
$$
for this weighted dot product. Indeed the required moments are the monomials of degree at most two and the two mixed cubic types. For $b\ne0$ the quartic frame identity gives zero using one $F$ slot against projected slots. Use $F_y$ instead of $F_x$ if two residual row slots are needed. This change gives the same weights on $J$ and the same aggregate anchor weight $a(1+a^2)$. For $b=0$ use one $A$ slot against projected slots, giving aggregate anchor weight $2a^2\ne0$. All monomials in question use at most three residual slots, so the four-slot summands on $I$ vanish.

In both cases $V|_J$ has rank five. For $b=0$ take a linear form $L$ with $\langle A,L\rangle\ne0$. On $J$ use the auxiliary weights $v^2 A_x L_x A_y^2$. Against them the coordinates of $U,W$ sum to zero, their two pure quadratic moments vanish, and their mixed moment matrix equals $-\langle A,L\rangle I_2$. These follow from the quartic identity by using one slot $L$ and at least one slot $A$, interchanging the sides to accommodate pure terms. The labels of $I$ vanish by $A=0$ when $b=0$. When $b\ne0$ use the weights $v^2 F_x A_x F_y A_y$. The same moments hold with mixed moment $-bI_2$, by moving both $F$ slots to one side for pure terms. The four residual coordinates have nonsingular weighted Gram matrix and are orthogonal to the constant.

Unless $a^2=-1$, the twelve-dimensional weighted space is nondegenerate, so $Y=V^\perp$ has dimension exactly seven by Section 2. For $a^2=-1$ the merged weight at the anchor is zero. The nondegenerate space on $J$ has dimension eleven, so $Y|_J$ has rank at most six. Since the anchor can add at most one dimension, here again $\dim Y=7$, and $Y|_J=(V|_J)^\perp$ has dimension exactly six.

## 4. A rank-one matrix at $a^2=-1$

Let $N=U W^{\mathsf T}$ on $J$. Choose a function $X\in Y|_J$ outside $V|_J$. There are a constant matrix $M\ne0$, a linear map $\mathcal L$ and a constant matrix $C$ such that
$$
 N=C+\mathcal L(U,W)+X M.
$$
Write $m$ for weighted summation on $J$ with the weight from Section 3. Since $V|_J$ is the radical of $Y|_J$ for this form, $m(X^2)\ne0$. Taking determinants and summing gives $m(X^2)\det M=0$. Thus $M$ has rank one.

Put $A(\lambda)=1+a+(1-a)\lambda$ and $\xi_j=\lambda_j/A(\lambda_j)^2$. For $r\in I$ the opposite-product equations read
$$
 (1+u_r^{\mathsf T}W_j)(1+U_j^{\mathsf T}w_r)=-a\xi_j .
$$
Thus $\xi\in Y|_J$ and $\operatorname{tr}(M u_r w_r^{\mathsf T})$ is independent of $r$, by taking coefficients modulo $V|_J$. This common value cannot be zero. Indeed writing $M=xy^{\mathsf T}$ with nonzero columns would give
$$
 (y^{\mathsf T}u_r)(w_r^{\mathsf T}x)=0\qquad(r\in I).
$$
The three distinct $u$ directions and three distinct $w$ directions from Section 1 allow this at most twice.

We may therefore take $X=\xi$ in the decomposition, with the corresponding rescaled matrix $M$ satisfying
$$
 \operatorname{tr}(M u_r w_r^{\mathsf T})=-a\qquad(r\in I).
$$
Set $d=(\lambda-a)/A(\lambda)$. Since $a^2=-1$ we have $\xi=(a+d^2)/b^2$, and the diagonal formula gives
$$
 \operatorname{tr}N
 =\frac{\lambda^2-\lambda-1}{A(\lambda)^2}
 =\xi-\frac{1+d^2}{b}
 =(1-b)\xi+\frac{a-1}{b}.
$$
Hence $\operatorname{tr}M=1-b=a-1$. But $\operatorname{tr}(u_r w_r^{\mathsf T})=1-a$, so
$$
 \operatorname{tr}(M u_r w_r^{\mathsf T})
 =-a=(a-1)(1-a)
 =\operatorname{tr}(M)\operatorname{tr}(u_r w_r^{\mathsf T}).
$$
Two rank-one matrices satisfying this equality share a column or row direction, by expanding the determinant of their sum. Each of the three labels must therefore have $u_r$ pointing along $x$ or $w_r$ along $y$. This again covers at most two labels. The contradiction excludes $a^2=-1$.

## 5. All twelve projected directions on either side are distinct

This conclusion uses only the hypothesis at the beginning and the already established exclusion of $a^2=-1$. The anchor point differs from all other points in each projection since no exterior residual half vanishes. For $j\in J$ the values $U_j$ determine $(W_j,\xi_j)$ by
$$
 (1+u_r^{\mathsf T}W_j)(1+U_j^{\mathsf T}w_r)=-a\xi_j
 \quad(r\in I),\qquad \xi_j=\lambda_j/A(\lambda_j)^2.
$$
Indeed the three affine evaluations determine $(1,W_j)/\xi_j$ by affine independence on $I$, and every factor in this equation is nonzero. Likewise $W_j$ determines $(U_j,\xi_j)$.

Suppose two projected points agree. Write $\omega$ for the merged weights in Section 3. The difference of their two coordinate unit vectors, each divided by its weight, lies in $Y^\perp=V\subset Y$. Because every function of $Y$ agrees at the two points, their weights are opposite. For $b=0$ the two weights are both $\xi^{-2}$, impossible. Otherwise they are $d_j\xi^{-2}$ and $d_{j'}\xi^{-2}$, so $d_{j'}=-d_j\ne0$. But
$$
 \xi=\frac{a+(1+a^2)d+(a^2-1)d^2}{b^2},
$$
which cannot have the same value at two opposite nonzero arguments when $a^2\ne-1$. This proves distinctness.
