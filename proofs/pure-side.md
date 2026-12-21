# Two arrays with a common row or column space

Let $G,H$ be two arrays on the same sixteen labels over an algebraically closed field of characteristic three. Both have rank four, diagonal one and off-diagonal opposite products $-1$. We use the [frame and incidence identities](incidence.md): the sixteen dyads form a basis, their sum is the identity, every triple is independent on each side, every five labels span on at least one side, and every seven span on both sides.

**Theorem.** If the column spaces of $G,H$ agree and $\operatorname{rank}(H-G)\le2$, then $H=G$. The same holds for a common row space. No common mark, field of definition or orientation is required.

## The alternating pairing

By transposition it suffices to handle a common column space. Choose a full rank factorization
$$
 G=XY,\qquad H=XY',
$$
with rows $x_i$ of $X$ and columns $y_i,y'_i$ of $Y,Y'$. Write $K=H-G$. It is hollow and each zero entry has its reverse zero as well. If it has rank one, any nonzero entry and its reverse give a nonzero product of the two diagonal entries, a contradiction. Suppose it has rank two.

The image of $Y'-Y$ has dimension two. Choose coordinates putting this image on the last two axes. Let $t_i$ be the last two entries of $x_i$. The zero rows of $K$ are precisely the labels $A$ where $t_i=0$. They are also the zero columns, so $y'_i=y_i$ there. By triple independence $a=|A|\le2$. Put $B=A^c$, and denote the alternating two-by-two matrix with first row $(0,1)$ by $J$. On $B$ we have
$$
 y'_i-y_i=\delta_i \begin{pmatrix}0\\Jt_i^\mathsf T\end{pmatrix},
 \qquad K_{ij}=\delta_j[t_i,t_j],\qquad \delta_i\ne0,
$$
where the first vector has upper two slots zero and lower two slots $Jt_i^\mathsf T$, and $[t_i,t_j]=t_i Jt_j^\mathsf T$. Indeed $K_{ii}=0$ gives the unique direction and $K_{\bullet i}\ne0$ gives the nonzero factor. Group the labels in $B$ according to the lines of $t_i$. Each class together with $A$ lies in a plane on the row side, so its size is at most $6-a$.

Between distinct classes expansion of the two opposite products gives
$$
 G_{ij}/\delta_j-G_{ji}/\delta_i+[t_i,t_j]=0.
$$
Thus the vectors
$$
 z_i=(x_i,(y_i+y'_i)/(2\delta_i)),\qquad i\in B,
$$
are orthogonal between classes for the symplectic form
$\omega((x,y),(w,v))=xv-wy$ on the eight-dimensional direct sum. Both $x_i$ and $y_i/\delta_i$ are linear images of $z_i$, the latter by subtracting half the displayed alternating correction. Hence any subspace of dimension at most one, two or three contains respectively at most one, two or four of these labels, by the incidence identities.

## The dimension count

Write $W$ for the span of the $z_i$, and $N$ for the radical of the restricted form. Modulo $N$ the class images form a direct sum of nondegenerate even-dimensional spaces, since they are mutually orthogonal and span the nondegenerate quotient. Put $2r=\dim W/N$. As $W\subset N^\perp$, we have $\dim N\le4-r$. There are at most $r$ classes with nonzero image. A class with quotient dimension $b$ lies in a space of dimension at most $b+\dim N$.

For $r=1,2$ we have
$$
 |B|\le (6-a)+4\quad\text{or}\quad |B|\le 2(6-a)+2,
$$
respectively, counting all the zero classes together in the radical. For $r=3$ each two-dimensional image gives at most four labels, and the radical at most one. The partitions $2+2+2,4+2,6$ give at most $13,11,7$ labels, respectively. For $r=4$ the radical vanishes. A two-dimensional summand gives at most two labels, and the other summands each at most six. The partitions $2+2+2+2,4+2+2,4+4,6+2,8$ give at most $8,10,12,8,6$ labels. All bounds contradict $|B|=16-a$.

## The isotropic case

It follows that $W$ is totally isotropic. Its dimension is at most four, while the $x_i$ on $B$ span dimension four. Thus $W$ is a graph, and $y_i/\delta_i=M x_i^\mathsf T$ on $B$ for a fixed four-by-four matrix $M$. Consequently all $16-a\ge14$ dyads on $B$ belong to $M\operatorname{Sym}_4$, a space of dimension at most ten. This contradicts dyad independence and proves the theorem.
