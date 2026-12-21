# Two local facts about signs of triple products

Let $(v_i)_{i=1}^{16}$ and $(w_i)_{i=1}^{16}$ be two families of unit vectors in $\mathbb C^4$, with common off-diagonal overlap modulus $s=1/\sqrt5$ in each family. Write $G_{ij}=v_i^*v_j$ and $H_{ij}=w_i^*w_j$. Suppose

$$
H_{ij}=\sigma_{ij}G_{ij},\qquad \sigma_{ij}=\sigma_{ji}\in\{1,-1\}.
$$

The sign of a triangle on distinct labels is $\sigma_{ij}\sigma_{jk}\sigma_{ki}$. A set of labels is positive or negative when all its triangles have the indicated sign. Write $d_{ij}$ for the number of negative triangles containing $i,j$.

**Proposition.** There is no negative set of five labels. If $d_{ij}>0$ on every pair, every positive set of four labels gives four independent vectors in each family.

Changing the sign of one $w_i$ switches all its incident edge signs and preserves triangle signs. On a set whose triangles all have sign $\delta$, we can switch to make all internal edges have sign $\delta$. It suffices to do this on the edges at one vertex. Every triple of vectors in either family is independent since its Gram matrix is strictly diagonally dominant, with $2s<1$.

## Negative sets of five labels

Suppose a negative five-set exists. Label its members $1,\ldots,5$ and switch so that every internal edge has negative sign. The two principal Grams are $I+sC$ and $I-sC$, where $C$ is Hermitian with zero diagonal and unit off-diagonal moduli. The five eigenvalues of $I+sC$ lie in $[0,2]$, sum to $5$, and have sum of squares $5+20s^2=9$. On this cube slice a maximum of the sum of squares has at most one entry in $(0,2)$, since transferring a small amount from one interior entry to another of at least the same size increases that sum. The maximum is therefore $9$, attained only by permutations of $(2,2,1,0,0)$.

In particular the five anchors span a three-dimensional space in each family. The eigenvalues of $C$ are $\sqrt5,-\sqrt5$ twice each and $0$ once. Thus $I-C^2/5$ is a rank-one orthogonal projection with diagonal $1/5$. Rephasing corresponding representatives in both families by the same scalars gives

$$
C^2=5I-\mathbf{1}\mathbf{1}^*,\qquad C\mathbf{1}=0.
$$

For each of the eleven exterior labels $y$, write its two columns of overlaps with the five anchors, divided by $s$, as $d+t$ and $d-t$. The supports of $d,t$ partition the five labels and all nonzero entries have modulus one. Switching at $y$ interchanges $d$ and $t$, so we may assume $r=|\operatorname{supp}d|\le2$.

Each overlap column belongs to the range of its principal Gram, since $\operatorname{ran}(V^*V)=\operatorname{ran}V^*$ for the matrix $V$ of anchor vectors. On $\mathbf{1}^\perp$ the two ranges are the $+\sqrt5$ and $-\sqrt5$ eigenspaces of $C$, respectively. Writing $p_z=\mathbf{1}^*z$, addition and subtraction of the two eigenvector equations give

$$
Cd=\sqrt5(t-p_t\mathbf{1}/5),\qquad Ct=\sqrt5(d-p_d\mathbf{1}/5).
$$

Taking norms in the first equation and using $C^2=5I-\mathbf{1}\mathbf{1}^*$ yields

$$
r-|p_d|^2/5=5-r-|p_t|^2/5.
$$

If $r=0$, then $t$ is constant. The unit vector $\sum_{i=1}^5 v_i/\sqrt5$ has overlap of modulus one with $v_y$, so at most one exterior label has this type. If $r=1$, the equation for $Cd$ at the unique index supporting $d$ forces $p_t=0$, contradicting the norm identity.

If $r=2$, let the support be $\{i,j\}$ and rephase both exterior vectors so that $d_i=1$. The rows $i,j$ of $Cd$ give $C_{ij}d_j=C_{ji}=-p_t/\sqrt5$. Thus $|p_t|^2=5$ and $p_d=0$, so $d_j=-1$ and $C_{ij}=\pm\mathrm i$. Each pair determines the entire column $d+t$ by the equation for $Cd$. The projection of $v_y$ onto the anchor span is then fixed. All vectors for this pair lie in the span of that projection and the normal line, so at most two occur by triple independence.

For each occurring pair choose the ordering with $C_{ij}=\mathrm i$ and normalize at $i$ as above. Then $p_t=\sqrt5\,\mathrm i$. The other three rows of $Cd$ give

$$
|C_{ki}-C_{kj}+\mathrm i|=\sqrt5\qquad(k\notin\{i,j\}).
$$

The four off-diagonal entries in each row sum to zero and occur in opposite pairs. Indeed the monic polynomial with these four unit roots has zero cubic coefficient, and its linear coefficient is also zero since the third elementary symmetric sum is their product times the conjugate of their sum. Choose $k,l$ with $C_{ik}=-\mathrm i$ and $C_{jl}=\mathrm i$. The displayed formula gives $|2\mathrm i-C_{kj}|=|C_{li}+2\mathrm i|=\sqrt5$. Thus $C_{kj}$ and $C_{li}$ are real, and $k\ne l$. In row $i$ we now have the two entries $\pm\mathrm i$ and the real entry $C_{il}$. The fourth entry must be $-C_{il}$. The same holds in row $j$. Thus each endpoint of an occurring pair has exactly two imaginary entries and two opposite real ones.

There must be at least five occurring pairs to accommodate the eleven exterior labels. Their graph on five vertices has maximum degree two, so it is a five-cycle. The real edges form its complementary five-cycle. Hermitian symmetry gives the same real sign at both ends of each such edge, yet the signs must alternate around that cycle. This is impossible.

## A dependence with equal coefficient moduli

We prove a fact about a single family. Four unit representatives cannot sum to zero after rephasing. We first record the two moment identities used in the proof. Here sums run over all sixteen representatives $v$. The frame operators of the two lists $v$ and $v\otimes v$ act on $\mathbb C^4$ and $\operatorname{Sym}^2\mathbb C^4$ in dimensions $4$ and $10$, respectively. Both operators have trace $16$. The traces of their squares are $16+240s^2=64$ and $16+240s^4=128/5$. For a Hermitian operator $S$ in dimension $n$, equality in $(\operatorname{tr}S)^2\le n\operatorname{tr}(S^2)$ forces $S$ to be scalar. Here equality holds for both operators. Thus $\sum_v vv^*=4I$, and the second frame operator is $8/5$ times the symmetric projection. In particular for any $A,B,C,D\in\mathbb C^4$,

$$
\sum_v (A^*v)(B^*v)\overline{(C^*v)(D^*v)}
=\frac45\big((A^*C)(B^*D)+(A^*D)(B^*C)\big).
$$

### The three coordinates

Assume four representatives sum to zero. Index them by $\epsilon,\eta=\pm1$ and expand in the three nonconstant sign functions,

$$
u_{\epsilon,\eta}=\epsilon X+\eta Y+\epsilon\eta Z.
$$

The zero sum removes the constant term. Since the four vectors span a three-space $U$, the vectors $X,Y,Z$ form a basis of $U$. Comparing the four unit norms shows that their pairwise inner products are purely imaginary and that $x+y+z=1$, where $x=\|X\|^2$, $y=\|Y\|^2$ and $z=\|Z\|^2$.

Put $X^*Y=\mathrm i t$ and $X^*Z=\mathrm i r$ with $t,r$ real. Then

$$
u_{\epsilon,1}^*u_{\epsilon,-1}=2x-1-2\mathrm i(\epsilon t+r).
$$

The two moduli for $\epsilon=\pm1$ agree, hence $tr=0$. Permuting the three sign functions gives the same conclusion for each pair of imaginary parts, so at most one is nonzero. Put $h=(1+s)/2$ and $\ell=(1-s)/2$. If all vanished, $x,y,z$ would each be $h$ or $\ell$, inconsistent with their sum being one since $s$ is irrational. We can therefore arrange that $t\ne0$ and $Z$ is orthogonal to $X,Y$. Then

$$
(2x-1)^2+4t^2=(2y-1)^2+4t^2=s^2,\qquad (2z-1)^2=s^2.
$$

Since $z>0$ we have $x=y$. Now $4t^2=s^2-z^2>0$, forcing $z=\ell$ and $x=y=h/2$. Consequently $x^2-t^2=x\ell=1/10$ and $g=x^2+t^2=(s+s^2)/4$.

### Counting the twelve exterior vectors

Fix a unit normal $E$ to $U$. For any vector $v$ write $a=X^*v$, $b=Y^*v$, $c=Z^*v$, $d=E^*v$. For an exterior vector all four $|u_{\epsilon,\eta}^*v|$ equal $s$. Expanding gives

$$
|a|^2+|b|^2+|c|^2=s^2,\qquad
\Re(a\bar b)=\Re(b\bar c)=\Re(c\bar a)=0.
$$

For each exterior vector at most two of $a,b,c$ are nonzero since they are pairwise orthogonal in the real plane. Let $AB,AC,BC$ be the disjoint classes with the indicated two nonzero coordinates. At each anchor the squared moduli of $a,b,c$ are $g,g,\ell^2$. Subtracting these four contributions from the second moment yields

$$
\begin{aligned}
\sum_{\rm ext}|ac|^2=\sum_{\rm ext}|bc|^2
 &=\tfrac45x\ell-4g\ell^2=\frac{3-\sqrt5}{25}>\frac3{100},\\
\sum_{\rm ext}|ab|^2
 &=\tfrac45g-4g^2=\frac{\sqrt5-1}{50}>\frac2{100}.
\end{aligned}
$$

Each summand is at most $s^4/4=1/100$. Thus $|AC|,|BC|\ge4$ and $|AB|\ge3$.

### The rank obstruction at four members

On $AC$ we have $b=0$. The pair $X,Y$ has Gram determinant $x^2-t^2$, and $Z$ is orthogonal to both. Inverting the Gram matrix of $X,Y,Z$ gives

$$
\|\operatorname{proj}_U v\|^2
=\frac{x|a|^2}{x^2-t^2}+\frac{|c|^2}{\ell}
=\frac{s^2}{\ell}=h.
$$

Rephase each such $v$ so $d=\sqrt\ell$. Write $a=s f p$ and $c=\mathrm i s f q$, with $|f|=1$, $p,q$ real, $p^2+q^2=1$, and $\rho=pq\ne0$. All sums below are over $AC$. We have

$$
\sum \rho=\sum \rho p^2=\sum \rho fp=\sum \rho fq=\sum \rho f^2=0.
$$

Indeed the full sums of $a\bar c$ and $|a|^2a\bar c$ vanish by the two moment identities and $X^*Z=0$. The anchor terms cancel by the signs in $u_{\epsilon,\eta}$ and the constant value of $|a|^2$ there. For the last three sums apply the second moment to $a^2\bar c\bar d$, $c^2\bar a\bar d$ and $ac\bar d^2$. These sums vanish by orthogonality of $E$ to $U$, and their anchor terms are zero. Every exterior term outside $AC$ has $ac=0$.

Put $r=(p,q,\Re f,\Im f)^{\mathsf T}$. The first two vanishing sums give $\sum \rho q^2=0$. The last sum, together with $|f|=1$ and $\sum\rho=0$, makes the bottom right block of $\sum \rho rr^{\mathsf T}$ zero. The two mixed sums make the off-diagonal blocks zero. Since $pq=\rho$, the only nonzero entries are at $(1,2)$ and $(2,1)$, both equal to $\sum \rho^2$. Thus the matrix has the first coordinate plane as its image.

If $|AC|=4$, the four vectors $r$ cannot be independent, since then the matrix would be congruent to the diagonal matrix of the four nonzero weights $\rho$. Their span therefore has dimension at most three and contains the first coordinate plane. Its projection onto the last two coordinates has dimension at most one. All $f$ are then $\pm f_0$ for a fixed unit scalar $f_0$. Simultaneously negating $p,q$ absorbs the minus signs.

For any two of these four vectors the same inverse Gram calculation now gives $v_i^*v_j=\ell+h(p_ip_j+q_iq_j)$. Thus the corresponding real unit vectors $(p_i,q_i)$ have pairwise inner products either $(s-\ell)/h=\sqrt5-2$ or $(-s-\ell)/h=-1$. An antipodal pair forbids a third vector, whose two inner products would be opposites. Otherwise any triple has constant off-diagonal inner product $\sqrt5-2$ and an invertible Gram matrix, impossible in the plane.

Interchanging $X,Y$ only reverses the sign of $t$, so the argument also excludes $|BC|=4$. The three classes would require at least $5+5+3=13$ exterior labels. This proves the claimed exclusion of an equal-modulus dependence.

## Positive quartets

Let $Q$ be a positive four-set, and switch so that $G$ and $H$ agree on $Q$. Suppose $\sum_{i\in Q} a_i v_i=0$ is a nontrivial relation. Each $a_i$ is nonzero by triple independence. The identical Gram on $Q$ gives $\sum_{i\in Q} a_i w_i=0$ by computing its squared norm. Pair these relations with $v_y,w_y$ at any exterior label $y$. Adding and subtracting gives

$$
\sum_{\substack{i\in Q\\ \sigma_{yi}=\delta}}a_iG_{yi}=0
\qquad(\delta=\pm1).
$$

A single term cannot vanish. Thus each nonconstant sign pattern splits $Q$ into two pairs. The coefficients in each pair have equal moduli since both overlaps have modulus $s$. Every pair in $Q$ must be separated by some such split, as its negative triangle degree is positive and all internal triangles are positive. At least two distinct splits occur. Their two perfect matchings together form a four-cycle, so all four coefficient moduli coincide. Dividing by their common modulus gives the excluded sum of four rephased representatives. This proves independence in both families.
