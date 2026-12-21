# Several small marked Frobenius defects imply descent

Let $G=XY$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Use rows $x_i$ of $X$ and columns $y_i$ of $Y$. Write $\sigma$ for the 81st power, applied entrywise, and call its fixed elements rational. Write $G(h)$ for the diagonal conjugate with row $h$ identically one. Denote by $s_h,t_h$ the intersection dimensions of the column and row spaces, respectively, of $G(h)$ and $G(h)^\sigma$.

**Theorem.** Suppose two marks $h,k$ have $s_h,s_k\ge3$. Then the $h$ and $k$ columns of $G^{[80]}$ are proportional. The same holds for $t_h,t_k\ge3$. Thus three marks on either side give rationality of every dephasing by [three-row descent](rational-rows.md). In particular it suffices to have
$$
 \operatorname{rank}(G(h)^\sigma-G(h))\le3
$$
at five marks.

The [frame and incidence identities](incidence.md) give $G^2=G$. Thus the rank in the display is $8-s_h-t_h$, by splitting the kernel of the difference into the common image and the common kernel. The last assertion follows by the pigeonhole principle. Transposition exchanges the two intersection dimensions since dephasing a transpose only differs from transposing a dephasing by conjugation by rational signs. Rationality in one diagonal gauge implies rationality of every dephasing. We prove the assertion for column spaces.

## The columns of the entrywise quotient

Let $M$ consist of two marks as in the theorem, $U=\operatorname{col} G$, $H_{ih}=G_{ih}^\sigma/G_{ih}$ and $D_h=\operatorname{diag}(H_{ih})_i$. Since $H_{hi}=1/H_{ih}$, undoing the diagonal factors in the dephasing gives
$$
 R_h=D_h U\cap U^\sigma,\qquad \dim R_h=s_h\ge3\quad(h\in M).
$$
If three columns of $H$ are proportional, dephase at one of their indices. The corresponding quotient columns are then all ones, by their diagonal entries. The three corresponding rows are rational by reciprocity, and [three-row descent](rational-rows.md) finishes the proof.

For $h,k\in M$, choose two independent vectors in $R_h\cap R_k$ and write them as
$$
 D_h X a=D_k X b,\qquad D_h X c=D_k X d.
$$
Thus the quadratic $(x a)(x d)-(x c)(x b)$ vanishes on all $x_i$. It is identically zero by the frame identities. Since $a,c$ are independent, unique factorization gives $b=\lambda a,\ d=\lambda c$ with $\lambda\ne0$. The columns $H_h,H_k$ agree up to this scalar except possibly where $x_i a=x_i c=0$. There are at most two such positions by triple independence.

## Two possible exceptions

Suppose the two columns are nonproportional. Their exceptional set $S$ has one or two elements. Put $J=S^c$. On $J$ write $H_{im}=\beta_i c_m$ for $m=h,k$. Conjugate $G$ diagonally so the induced left scaling on $H$ is $\beta_i^{-1}$ for $i\in J$, and $c_m$ for $m=h,k$. These prescriptions coincide on the overlap by the diagonal. Such scalings exist by taking 80th roots. Then $H_{im}=H_{mi}=1$ for $i\in J$, $m=h,k$, and the two quotient columns still differ at all coordinates of $S$. The intersection dimensions at a mark are unchanged by any diagonal conjugation, since dephasing removes it.

If $S$ contains just one of $h,k$, that coordinate is constant across the two columns by reciprocity and the diagonal, impossible. If it contains both, the entry $(h,k)$ in $G^2=G$ gives
$$
 G_{hk}=-\sum_{j\in J}G_{hj}G_{jk},
$$
which is rational. This is again impossible. Thus $h,k\in J$. If $S=\{a\}$, the same idempotence equation now gives $G_{ha}G_{ak}$ rational. Hence $H_{ah}=H_{ak}$ by reciprocity, also impossible. So $S$ has exactly two elements.

Every vector in $R_h\cap R_k$ vanishes on $S$. Indeed its two representations $D_h f=D_k g$ with $f,g\in U$ agree off $S$, so $f=g$ since any seven rows span. The two diagonal matrices differ on both positions, proving the assertion. This intersection therefore has dimension at most two by independence of any two rows. Thus $R_h+R_k=U^\sigma$. Restricting to $J$ and using $D_h=D_k=I$ there yields
$$
 (U|_J)^\sigma=U|_J.
$$
Choose a rational basis of this space, for instance by reduced echelon form. Equivalently, choose coordinates making $x_i$ rational for all $i\in J$.

## Recovery from two moments

The remaining argument also proves a separate criterion. If fourteen row factors $x_i$ are rational in the same coordinates and at least two of these labels have rational column factors $y_h,y_k$, then every dyad is rational. Indeed the rectangular entries involving $h,k$ on these fourteen labels are then rational by reciprocity. The [Lean lemma on two moments](../lean/Sic4/FrobeniusDefect.lean) treats the unordered pair recovery over any field of characteristic different from two.

Write $S=\{a,b\}$. The columns $y_h,y_k$ are rational by testing on $x_J$, which span. Put $v_i=(x_h y_i)x_i$. The two identities
$$
 \sum_i v_i=x_h,\qquad
 \sum_i v_i^\mathsf T v_i=x_h^\mathsf T x_h
$$
follow from the frame identities, using $-2=1$ for the second. Every $v_i$ on $J$ is rational. Thus $v_a+v_b$ and
$$
 (v_a-v_b)^\mathsf T(v_a-v_b)
 =2\sum_{i\in S}v_i^\mathsf T v_i-(v_a+v_b)^\mathsf T(v_a+v_b)
$$
are rational. Frobenius fixes the difference up to sign, so it permutes the two rows.

Rescale the two exceptional rows $x_i$ to $v_i$ with reciprocal scaling of their columns. Apply Frobenius and permute the two exceptional labels if necessary. The resulting array has exactly the same row factors $X$ and the same column factors $y_h,y_k$ as the rescaled original. Moreover the two complete rows indexed by $h,k$ agree. For $h$ this follows from the normalization on $S$ and rationality on $J$. For $k$ it follows by reciprocity from the unchanged column indexed by $k$. Thus in the column factor difference each column is killed by the independent $x_h,x_k$, so the array difference has rank at most two. The [one-sided theorem](pure-side.md) gives equality.

An exchange is impossible. The dyads are independent and their basis determinant in matrix units belongs to $\mathbb F_9^*$ by the trace Gram. Frobenius fixes that determinant, whereas a single exchange changes its sign. Here equality of the arrays gives equality of the factors after alignment because $X$ has full column rank. Hence the two exceptional $v_i$ are rational. All rescaled row factors and hence all column factors are rational. This proves the separate criterion, and in the two-mark argument contradicts the nonproportional quotient columns.
