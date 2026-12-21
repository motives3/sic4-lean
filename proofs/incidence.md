# Incidence bounds in characteristic three

Let $V$ be a four-dimensional vector space over $k=\overline{\mathbb F}_3$. Suppose sixteen labels carry rows $x_i\in V^*$ and columns $y_i\in V$ with

$$
x_i y_i=1,\qquad (x_i y_j)(x_j y_i)=-1\quad(i\ne j).
$$

**Theorem.** The following bounds hold for every choice of the indicated labels.

1. Any three columns are linearly independent, as are any three rows.
2. On any five labels, the columns span $V$ or the rows span $V^*$.
3. On any seven labels, the columns span $V$ and the rows span $V^*$.

## Frame identities

Write $P_i=y_i x_i$. The trace Gram of the $P_i$ is $-I-J$, where $J$ is the all-ones matrix. Its square is the identity in characteristic three. Thus the $P_i$ form a basis of $M_4(k)$, and the rows span $V^*$ and the columns span $V$. Testing on this basis gives

$$
\sum_i P_i=I,\qquad
\sum_i\operatorname{tr}(A P_i)P_i=-A-\operatorname{tr}(A)I .
\tag{1}
$$

In coordinates the second identity says that $\sum_i y_i^a y_i^b (x_i)_s (x_i)_t$ equals $-\delta^a_s\delta^b_t-\delta^a_t\delta^b_s$. Since $-2=1$, every homogeneous quadratic $Q$ satisfies $Q(z)=\sum_i Q(y_i)(x_i z)^2$.

## Independence of triples

The two-label principal determinants are nonzero. Suppose $\sum_{i=1}^3 c_i y_i=0$ with all $c_i\ne0$. Then

$$
Q(z)=\sum_{i=1}^3 c_i\prod_{\substack{1\le h\le3\\h\ne i}} (x_h z)
$$

vanishes on all exterior columns. Divide by the product of the three evaluations and use reciprocity. Thus $Q$ is a linear combination of the three squares $(x_i z)^2$. If the rows were independent, this would contradict independence of the six quadratic monomials in three variables.

Both spans therefore have dimension two. The nonzero two-label determinant splits the ambient space as the column span and the common kernel of the rows. Write $A_1,A_2,A_3$ for the two-dimensional blocks of the three dyads, and $S=A_1+A_2+A_3$. The blocks have invertible trace Gram $-I-J$. We have $\operatorname{tr}S=\operatorname{tr}(S^2)=0$, hence $S^2=0$. Their trace-orthogonal complement in $M_2(k)$ is spanned by $I+S$. Each exterior upper-left block $C$ pairs to $-1$ with all three blocks, so $C=-I+c(I+S)$. Since $\det C=(c-1)^2=0$, every exterior block equals $S$. This contradicts surjectivity of compression on the basis of sixteen dyads. Transposition proves row independence.

## Five labels cannot be planar on both sides

Suppose neither family spans on the first five labels. By triple independence each side has dimension three. The two spaces pair nondegenerately. Otherwise the first four labels would have Gram rank at most two and would factor through dimension two. Their four new dyads would be a basis of $M_2(k)$ by the invertible trace Gram. Their sum pairs to $1-3=1$ against each of them, so it would be $I_2$, whereas its trace is $4\ne2$ in $k$.

Split off the common kernel of the five rows. Use the first five labels as anchors in the three-dimensional block. Write each of the eleven other rows and columns as $(a_j,r_j)$ and $(b_j,s_j)^t$ with three-dimensional components $a_j,b_j$ nonzero. Write $\ell_i$ for the first five rows on the block and $u_i$ for the five columns there. For each relation $\sum c_i u_i=0$, the projected points $[b_j]$ satisfy

$$
F_c(b)=\sum_{i=1}^5 c_i \prod_{h\ne i}\ell_h(b)=0 .
$$

Indeed $a_j u_i=-1/\ell_i(b_j)$. These equations also determine $a_j$ once $b_j$ is fixed.

Let $c,d$ be a basis of the space of relations. Every two columns of the matrix with rows $c,d$ are independent, since otherwise there would be a relation on three anchors. The quartics $F_c,F_d$ meet transversely at the ten vertices of the five lines $\ell_i=0$. At the vertex of lines $i,h$ their linear parts are proportional to $c_i\ell_h+c_h\ell_i$ and $d_i\ell_h+d_h\ell_i$, respectively, by nonzero factors. No coordinate line divides both quartics. Any other common component would meet a coordinate line at a vertex, violating transversality. Bézout's theorem gives at most six distinct common points away from the five lines.

No four such points are collinear. On a line through four of them the restricted binary quartics would be proportional, allowing a zero restriction. Hence some nonzero combination $F_e$ vanishes along the line. For $e_i\ne0$, its restriction to $\ell_i=0$ shows that the line meets $\ell_i=0$ at a vertex. Both restrictions would then vanish at five points of the line, giving a common component.

Each projected point occurs at most twice by triple independence. With eleven exterior labels on at most six projected points there must be five doubles and a singleton. In a double, scale the two columns to have the same $b$, scaling the rows reciprocally. Their $a$ values then agree, the two $r$ values differ and the two $s$ values differ. Write $q=rs=1-ab$. In every double $q$ is nonzero. Otherwise one member has $r=0$, $s\ne0$. Against another double the two equations $(ab')(a'b+r's)=-1$ are inconsistent because $r'$ takes two different values.

For two doubles put $A=ab'$, $B=a'b$ and $z=r/r'$. The four pairs satisfy

$$
(A+q'z)(B+q/z)=-1 .
$$

If the two $r$ values of the first double are not negatives, there are at least three ratios. Indeed a nonidentity multiplier preserving a two-element set of nonzero scalars must be $-1$. Multiplication by $z$ now gives a quadratic with three roots, forcing $A=B=0$. Varying the second double puts the four other projected points on $ab'=0$, a contradiction. Each double therefore consists of $(r,s)$ and $(-r,-s)$. Its two dyads contribute at most one dimension to the pair of off-diagonal blocks of sizes $3\times1$ and $1\times3$. The two off-diagonal blocks cancel within each double. They vanish on each of the five anchors, so by (1) they also vanish on the singleton. The five doubles contribute at most five dimensions to a space of dimension six, contradicting surjectivity of the projection of the dyad basis onto these blocks. This proves the claim.

## Seven labels span on each side

Suppose a nonzero $s\in V$ is killed by the rows on a set $H=\{h:x_h s=0\}$ of at least seven labels. Write $J$ for the remaining $m\le9$ labels. By inverse scalings of each row and column normalize $x_i s=1$ on $J$. Project $y_i$ to $p_i$ in the three-space $V/\langle s\rangle$. These projections for $i\in J$ are nonzero by reciprocity with $H$.

For $v\in V$ write $s\odot v=(s\otimes v+v\otimes s)/2$. The coordinate form of the frame identities gives

$$
s\odot v=\sum_{i\in J}(x_i v)y_i^{\otimes 2},\qquad
\sum_{i\in J}p_i^{\otimes 2}\otimes x_i=0.
\tag{2}
$$

The second identity follows by projecting both tensor slots of the first and varying $v$. The span of the $y_i^{\otimes 2}$ on $J$ contains the four-space $s\odot V$. Thus those $y_i$ span $V$. Indeed a covector annihilating all of them would annihilate one slot of $s\odot v$ for every $v$, which first gives zero on $s$ and then on all of $V$. The four-space $s\odot V$ projects to zero, so the projected squares have rank at most $m-4\le5$. Hence the projected points span the projective plane and lie on some conic. Each direction occurs at most twice, by independence of any three original columns.

### A singular conic

A double line is impossible. On a union of two distinct lines each line must have points outside the other. Consider the indices exclusive to the first line. Products of an equation of the second line with arbitrary linear forms evaluate only at these indices. By (2) each such evaluation vector gives a relation on the corresponding rows $x_i$. Some vector is nonzero, so there are at least four exclusive indices. They give at least two distinct projected directions. The evaluation vectors thus have rank two, giving at least two independent relations. Since any three rows are independent, this requires at least five exclusive indices. The second line requires another five, contrary to $m\le9$.

### A smooth conic

Choose coordinates and parameter on the conic so all the projected points are finite, with

$$
p_i=\gamma_i(1,t_i,t_i^2)^t,\qquad \gamma_i\ne0 .
$$

Let $r$ be the number of distinct parameters. For each of them set $Z_t=\sum_{t_i=t}\gamma_i^2 x_i$. The rows $Z_t$ are nonzero since each sum has at most two terms with independent rows. By (2),

$$
\sum_t t^a Z_t=0\qquad (0\le a\le4).
$$

Vandermonde independence gives $r\ge6$. Put $L(T)=\prod_t(T-t)$. There exists a row $R(T)$ of polynomials of degree at most $r-6$ such that $Z_t=R(t)/L'(t)$. Indeed Lagrange interpolation gives $\sum_t t^b/L'(t)=0$ for $0\le b\le r-2$. The $r-5$ independent lists $(t^j/L'(t))_t$ for $0\le j\le r-6$ therefore span the nullspace of the five moment equations.

At least $2r-m$ parameters occur exactly once. For such a parameter $t=t_i$, take $h\in H$ and restrict the descended linear form $x_h$ to the conic. Write $\ell_h(T)$ for the evaluation on $(1,T,T^2)^t$. This is a nonzero polynomial of degree at most two. Reciprocity gives

$$
\ell_h(t) R(t)y_h
=\ell_h(t)\gamma_i^2 (x_i y_h)L'(t)
=-\gamma_i L'(t).
$$

The value is independent of $h$ and nonzero. The left-hand polynomials have degree at most $r-4$, and $2r-m>r-4$ since $r\ge6$ and $m\le9$. They agree identically.

Homogenize their common nonzero polynomial to degree $r-4$. Every $\ell_h$ homogenized to degree two divides it, including any root at infinity. No three of these binary quadratics have a common root, by triple independence of the descended rows. At each root the sum of their multiplicities is therefore at most twice its multiplicity in the common polynomial. Counting all roots gives $2|H|\le2(r-4)$, impossible for $|H|\ge7$ and $r\le9$. Thus any seven rows span. Transposition proves the column assertion.
