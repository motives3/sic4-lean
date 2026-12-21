# Two blocks in a dyadic lift

Use the [unramified dyadic setting](dyadic-pivots.md). Thus $\mathcal O$ is a discrete valuation ring of mixed characteristic with uniformizer $2$, $q^2=5$, and $T$ is an integral matrix of size sixteen, rank four, diagonal $q$, with $T_{ij}T_{ji}=1$ for $i\ne j$. Write $G$ for its reduction. The [moment identities](dyadic-pivots.md#moment-identities-on-reduction) give $G^2=0$.

**Lemma.** There is no partition into two blocks of eight labels each such that in some diagonal gauge

$$
G_{AA}=G_{BB}=J,\qquad
G_{AB}=u v^{\mathsf T},\qquad G_{BA}=v^{-1}(u^{-1})^{\mathsf T},
$$

where $J$ denotes an all-ones matrix and inverse powers of vectors are entrywise. Assume that each of $u,v$ takes at least three different nonzero values.

## The first divided block

Fix $a\in A$. Lift the gauge to units, then make the entries from and to $a$ on the other seven labels of $A$ exactly one. This does not change $G$. On $A'=A\setminus\{a\}$ put

$$
U_i=u_i+u_a,\qquad V_i=u_i^{-1}+u_a^{-1}.
$$

[These vectors are independent](../lean/Sic4/DyadicFirst.lean), since $U_i/V_i=u_i u_a$ at each nonzero position. The same assumption of at least three values gives independence of $1,u,u^2$ on $A$ and $1,v,v^2$ on $B$.

Let $C$ be $q$ times the Schur complement at $a$ on the other fifteen labels. It has rank three, and so does its reduction because $G$ has rank four. On $A'$ we have $C_{ij}=qT_{ij}-1$. The diagonal is four, and off the diagonal

$$
C_{ij}+C_{ji}+C_{ij}C_{ji}=4.
$$

The block on $A'$ is even. The two rectangles from $A'$ to $B$ and back reduce to matrices of rank one with column direction $U$ on $A'$ and row direction $V^{\mathsf T}$ on $A'$, respectively.

We use the following elementary rule. In a rank-preserving integral factorization $C=XY$ through three coordinates, if a row $r$ annihilates the reduced $X$ and a column $s$ is killed by the reduced $Y$, then any lifts satisfy $rCs\equiv0\bmod4$. Such a factorization is obtained by pivoting on a unit minor. Since the two reduced factors have full rank, these annihilations can be tested on the reduction of $C$ itself.

Apply the rule to rows on $A'$ annihilating $U$ and columns there annihilated by $V^{\mathsf T}$. It follows that $H=C[A',A']/2\bmod2$ has the form $U b^{\mathsf T}+d V^{\mathsf T}$. This follows also by choosing bases adapted to the two kernels. But $H$ is alternating by the preceding entry identities. In the basis for both tensor factors starting with $U,V$, its only possible entries are in the first row or the second column. No nonzero alternating matrix has this support. This [alternating matrix argument](../lean/Sic4/DyadicFirst.lean) gives divisibility of $C[A',A']$ by four.

Write $D=C[A',A']/4\bmod2$. Its diagonal is one and

$$
D+D^{\mathsf T}=I+J.
\tag{1}
$$

The argument for divisibility by four applies to $B$ after marking one of its labels, also without changing the residue or the entries within $A$.

## The cross terms

After marking $a$ within $A$,
$qT_{AA}=J+4\widetilde D$ on $A'$ with $\widetilde D\bmod2=D$, while the marked off-diagonal entries of $qT$ equal $q$. Multiply the marked row by $q$ and the marked column by $1/q$. This gives
$qT_{AA}=J+4D_A$ everywhere, with $D_A[A',A']\bmod 2=D$, diagonal entries one, and marked off-diagonal entries of $D_A$ equal to one in the marked row and zero in the marked column. Make the same choice on $B$.

Choose unit lifts of $u,v$ and write $T_{AB}=uv^{\mathsf T}+2\widetilde E$. Let $E$ denote the reduction of $\widetilde E$. The row and column spaces of $G$ restrict on $A,B$ to the spans of the two factors in the corresponding blocks. In particular a row supported on $A$ annihilating $1,u$ and a column supported on $B$ annihilated by $1,v$ can be lifted to annihilate these pairs exactly. This uses a two-by-two unit minor on each side. The rank-preserving factorization rule for $T$ gives

$$
 E\in \langle1,u\rangle\otimes k^B+k^A\otimes\langle1,v\rangle.
$$

For the reverse rectangle the first-order deviation, transposed, is $E_{ij}u_i^{-2}v_j^{-2}$ by reciprocity. Hence

$$
 E\in \langle u,u^2\rangle\otimes k^B+k^A\otimes\langle v,v^2\rangle.
$$

Pass to the quotient by $u$ on the first factor and $v$ on the second. In bases starting with the images of $1,u^2$ and $1,v^2$, the common support consists of just two positions. Absorbing the discarded terms $u\otimes z+w\otimes v$ by changing the lifts of $u,v$ by multiples of two, we obtain

$$
E=\alpha u^2\otimes1+\beta 1\otimes v^2.
\tag{2}
$$

## The second divided block

Take any row $r$ on $A$ annihilating $1,u$ and any column $s$ there annihilated by $1,u^{-1}$. Lift them so the corresponding relations hold exactly with the corrected unit lifts. Extend both by zero on $B$. By (2), modulo two the row $rT/2$ is supported on $B$ and constant there with value $\alpha\sum r_i u_i^2$. Likewise $Ts/2$ is supported on $B$ and constant there with value $\beta\sum s_i u_i^{-2}$. Choose a unit four-pivot of $T$, so $T=T[:,J_0]T[I_0,J_0]^{-1}T[I_0,:]$. Contracting with these divided vectors gives a constant $\gamma$ independent of $r,s$ such that

$$
rD_A s\bmod2=\gamma\left(\sum r_i u_i^2\right)\left(\sum s_i u_i^{-2}\right).
$$

Here we used $q\equiv1\bmod2$ and $rJs=0$. Eliminate $r_a,s_a$ by the two zero sums. The matrix of the left-hand side is $D$ because the three correction terms from the marked row, marked column and diagonal add to zero in characteristic two. The other constraints are exactly $r' U=0$ and $V^{\mathsf T}s'=0$ on $A'$. We conclude that

$$
D=U b^{\mathsf T}+d V^{\mathsf T}+\gamma U^2(V^2)^{\mathsf T}
\tag{3}
$$

for some $b,d$. Finally $G^2=0$ on reduction by tightness. Its rectangular blocks give $\sum_{A}u_i=\sum_A u_i^{-1}=0$ since $u,v$ both vary (expand each rectangle as a sum of two independent rank-one directions). Thus $\sum_{A'} U_iV_i=0$.

Write (1) using (3) as $ML=I+J$ of order seven, with columns of $M$ given by $U,b,d,V,U^2,V^2$ and rows of $L$ given by the transposes of $b,U,V,d,\gamma V^2,\gamma U^2$. The right side has rank six and is idempotent. Hence $LM=I_6$ by cancellation. Its fifth diagonal entry is $\gamma(\sum U_iV_i)^2=0$, a contradiction. [DyadicPair](../lean/Sic4/DyadicPair.lean) checks precisely this last factorization obstruction over every field of characteristic two.
