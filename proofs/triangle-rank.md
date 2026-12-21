# The two triangle matrices have disjoint column spaces

Let $G$ have rank four and sixteen labels over $k=\overline{\mathbb F}_3$, with diagonal one and off-diagonal opposite products $-1$. Write $f$ for entrywise cubing. For each unordered pair $e$ and label $s$ put
$$
 T_{es}=\begin{cases}
 \det G[e\cup\{s\},e\cup\{s\}]&s\notin e,\\
 0&s\in e,
 \end{cases}
 \qquad B_{es}=1-T_{es}.
$$

**Theorem.** The $120$-by-$32$ matrix $[B\ B^f]$ has rank thirty. For every $(a,b)\ne(0,0)$ the kernel of $aB+bB^f$ is exactly the constants. In particular this holds for $T-T^f$.

We use only the opposite products, rank and [frame identities](incidence.md#frame-identities). No choice of a regular mark or field degree enters the argument.

## The projection behind cubing

Write $G_{ij}=x_i y_j$, with $P_i=y_i x_i$. The trace Gram of the ordered dyads is invertible over the prime field. Write $R$ for the linear trace isometry from the cubed matrix space to the original one taking $P_i^f$ to $P_i$. Thus $R(I)=I$, and
$$
 R(D)=-\operatorname{tr}(D) I-\sum_i\operatorname{tr}(D P_i^f)P_i.
$$
Write $M_i=y_i^f x_i$, $N_i=y_i x_i^f$ and $F=G^{[2]}$. The frame gives $F^2=F$ and the pairing matrix with entries $\operatorname{tr}(M_i N_j)=G_{ij}G_{ji}^3$ is $-I-F^\mathsf T$, an involution. Hence both families are bases.

In matrix units define the operator $L$ on matrices $W$ from the cubed four-space to the original four-space by
$$
 L_{ri,sj}=R(E_{ij})_{rs}.
$$
The displayed formula for $R$ gives
$$
 L(W)=-W-\sum_i\operatorname{tr}(M_i W)N_i.
$$
In the $N_i$ basis it has matrix $F^\mathsf T$, so $L^2=L$. If $L(W)=0$, then
$$
 \sum_i\operatorname{tr}(M_i W)x_i^\mathsf T x_i=0. \tag{1}
$$
Indeed the coefficients of $W$ are $-\operatorname{tr}(M_i W)$, annihilated by $F^\mathsf T$. Thus the quadric on the left vanishes on all $y_j$, and the frame identities make it identically zero.

## Jordan multiplication

For a matrix $A$ put $J_A(X)=AX+XA$. We claim that $J_A R=R J_D$ implies $A,D$ are the same scalar matrix. Put $Z(W)=AW-WD$. In entries the identity on the matrix units reads $ZL+LZ=0$. Multiplying on both sides by $L$ gives $2LZL=0$ and hence $LZ=ZL=0$.

Apply (1) to $Z(W)$ for all $W$ and use trace duality. With
$$
 C(u,v,w)=\sum_i y_i^f(x_i u)(x_i v)(x_i w)
$$
this gives $C(u,v,Aw)=D C(u,v,w)$. The map $u\odot v\mapsto C(u,v,-)$ from symmetric squares is injective. Its coefficients in the basis $M_i$ are $(x_i u)(x_i v)$, and no nonzero quadric vanishes on the $x_i$. By symmetry we obtain
$$
 v\odot Aw=Av\odot w\qquad\text{for all }v,w .
$$
For each nonzero $v$, quotient the two slots by the line of $v$ and choose $w$ independent of $v$. The symmetric product of two nonzero vectors is nonzero, so $Av$ belongs to that line. Thus $A$ is scalar, and $R(I)=I$ gives the same scalar for $D$.

## The triangle columns

For traceless $A$ set
$$
 Q_A(X)=\operatorname{tr}(A X) I+\operatorname{tr}(X)A-J_A(X).
$$
Associate to it the edge weights $\operatorname{tr}(Q_A(P_i)P_j)$ for $i\ne j$. The diagonal entries vanish by $P_i^2=P_i$ and trace one. These weights determine $Q_A$ by the dyad basis and hence $A$ by $Q_A(I)=2A$. For $A=P_s-I$ the weights are exactly column $s$ of $B$: for distinct indices expansion gives the negatives of the two oriented triple products, and for $s=i$ or $j$ the weight is one. The sixteen $P_s-I$ span the traceless fifteen-space with sole relation their sum, since $\sum_sP_s=I$.

Thus $B$ has rank fifteen with kernel the constants. If a vector belongs to both column spaces, take its traceless representatives $A,D$ in the two bases. Equality of their weights including the zero diagonals implies $Q_A R=R Q_D$ by the trace isometry. Evaluation at $I$ gives $A=R(D)$, so the trace terms cancel and $J_A R=R J_D$. The preceding claim forces both matrices to be scalar, hence zero by trace. This proves the theorem.

As an equivalent tensor statement, consider the two symmetric trilinear forms on traceless matrices given by $\operatorname{tr}((XY+YX)Z)$ and its transport from the cubed array through $R$. Every nonzero linear combination has zero radical. For their difference this follows by testing on the spanning family $P_s-I$ in each variable: the entries on three distinct labels are the differences of the two principal determinants, and entries on repeated labels vanish. For coefficients of nonzero sum, evaluation on $A,P_i-I,P_i-I$ gives that sum times $\operatorname{tr}(AP_i)$ since $(P_i-I)^2=I-P_i$. This also forces a radical vector to vanish.

The [Lean lemmas](../lean/Sic4/TriangleRank.lean) prove the implication for an anticommuting projection and the scalar conclusion once the eigenrow identity has been extended to all rows. The [reference test](../checks/two_anchor.py) checks the two stated ranks at the reference configurations.
