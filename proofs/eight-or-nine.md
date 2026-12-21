# At rank four the 80th power has eight or nine classes

Let $G=XY$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Write $x_i,y_i$ for its row and column factors, and $\sigma$ for the 81st power. We call elements fixed by $\sigma$ rational. Suppose
$$
 H_{ij}=G_{ij}^{80}=G_{ij}^\sigma/G_{ij},\qquad \operatorname{rank} H=4.
$$
Write $H_{ij}=u_i v_j$ in another rank factorization, so $u_i,v_i$ are row and column factors for $H$. A class consists of labels having proportional rows in $H$. The column classes are the same by $H_{ij}H_{ji}=1$.

**Theorem.** There are eight or nine classes. No projective line on either side of $H$ contains four distinct classes, and no plane contains five. If there are eight classes each has two labels. If there are nine, seven have two labels and two have one.

We distinguish the projective points $u_i,v_i$ from the original factors $x_i,y_i$. The [incidence bounds](incidence.md) apply to the latter. Diagonal similarity on $H$ lifts to diagonal similarity on $G$ by taking 80th roots. If any class had three labels, dephasing at one of them would give three full rational rows in $G$. Then [three-row descent](rational-rows.md) would give rank one for $H$. Thus every class has at most two labels and the number $n$ of classes is at least eight.

## 1. A line and its opposite projection

Suppose a projective line contains a set $L$ of $m\ge4$ distinct row representatives $u_i$. Its principal block in $H$ has rank one. Indeed its rank is at most two, and a reciprocal matrix with diagonal one cannot have rank two. Dephasing one row and column to ones and subtracting the all-ones matrix would give a rank-one hollow matrix with symmetric zero pattern, which is impossible.

After dephasing at a member of $L$, the entire row family on the line has the form
$$
 H_{ij}=1+c_i t_j \qquad(i\in L).
$$
Here $c_i$ are distinct, and $t_j=0$ on $L$. The span of $v_i$ on $L$ has dimension at most three, since its pairing with the two-dimensional span of the $u_i$ has rank one. The rows of $H_{*,L}$ are $(1/(1+c_i t_j))_{i\in L}$. For any $k\le m$ distinct parameters $t_j$ these rows are independent. Indeed a relation gives a rational function with numerator of degree at most $k-1$ vanishing on $m$ distinct $c_i$. Its simple poles and possible constant term then force all coefficients to vanish. Consequently there are at most three values of $t$, and at most two if the $v_i$ on $L$ are collinear.

We use the following observation about two groups of columns. Suppose that for a set of row labels $E$ the entries of $H$ across two groups $J_0,J_1$ are respectively $1,d_i$ on row $i\in E$. If both $Y_{J_0}$ and $Y_{J_1}$ have rank four, the two rectangles of $G$ have the same column space $\operatorname{col} X_E$. The first makes it rational and Frobenius on the second sends it to $\operatorname{diag}(d_i)\operatorname{col} X_E$. It follows that this space is stable under every projection onto a group of equal $d_i$, by polynomial interpolation in the diagonal operator. Hence
$$
 \operatorname{rank}X_E=\sum_d\operatorname{rank} X_{\{i\in E:d_i=d\}}. \tag{1}
$$
There is a dual version using $X_{J_0},X_{J_1}$, the transposed rectangles and $1/d_i$.

## 2. Five distinct points on a line are impossible

Suppose $m\ge5$. Partition the sixteen labels by the value of $t_j$, writing $J_0$ for the zero group. For every other value $r$ put
$$
 B_r=\{j:t_j=r\},\qquad d_{ir}=1+c_i r,\qquad
 A_r=G_{L,B_r}G_{B_r,L}=X_L\Big(\sum_{j\in B_r} y_j x_j\Big)Y_L .
$$
Each diagonal entry of $A_r$ is $-|B_r|$. Its $(i,k)$ entry is multiplied under $\sigma$ by $d_{ir}/d_{kr}$. The sum of the $A_r$ is rational by $G^2=G$ and rationality of the zero-group rectangles.

If there is just one nonzero value $r$, all off-diagonal entries of $A_r$ vanish. Its rank is at most four, so $A_r=0$ and $|B_r|$ is a multiple of three. If both groups have at least five labels, the larger has at least eight and spans on both sides of $G$. The other spans on at least one side. Apply (1) or its dual to $E=L$, a contradiction since there are $m$ distinct $d_{ir}$. Thus $|B_r|=3$. The sum of three dyads has rank three by triple independence. Multiplication by $X_L,Y_L$ loses at most one rank in total, since at least one has rank four and the other at least three. This contradicts $A_r=0$.

Now let the two nonzero values be $r,s$. For $i\ne k$ rationality of the sum gives
$$
 \frac{r}{d_{kr}}(A_r)_{ik}+
 \frac{s}{d_{ks}}(A_s)_{ik}=0, \tag{2}
$$
after dividing by $c_i-c_k$. The off-diagonal supports therefore coincide. For any nonzero entry the quotient $z=(A_s)_{ik}/(A_r)_{ik}$ depends only on $k$ by (2), and
$$
 \frac{z^\sigma}{z}=\frac{d_{is}/d_{ir}}{d_{ks}/d_{kr}} .
$$
The fractional linear map $c\mapsto (1+cs)/(1+cr)$ is injective on the given values. Thus each column has at most one off-diagonal position, and at that position $z$ is not rational.

Take a nonzero left null vector $\ell$ of $X_L$ and a $k$ with $\ell_k\ne0$. Both $\ell A_r$ and $\ell A_s$ vanish. If either diagonal entry were nonzero, cancellation at column $k$ would require a common off-diagonal position and a rational ratio $z$ given by the two diagonal entries. This is impossible. Thus both group sizes are divisible by three.

Since both diagonals vanish, each nonzero column is supported on just one row $i$. Every left null vector of $X_L$ then vanishes at $i$, so removing this row lowers the row rank. At most one row can have this property. If there were two, removing both would leave rank at most two but at least three labels. Hence both $A_r,A_s$ have rank at most one. At least one of the two groups has size three since $m+|B_r|+|B_s|\le16$. For that group the three-dyad argument above gives rank at least two. This contradiction proves the assertion, on both sides by transposition.

## 3. Plane sections

A plane on either side contains at most five classes. Suppose six distinct row points are coplanar, with index set $I$. Their span has dimension three by Section 2, and the column points have rank at least three. Thus the principal block $H_{I,I}$ has rank at least two and at most three, so exactly three. Its rows remain projectively distinct since the restriction to these columns is injective on the row span. Reciprocity gives the same for its columns.

We spell out the [rank-three reduction](power-descent.md). In a reciprocal rank-three matrix with projectively distinct rows, one can delete one label to leave a rank-one principal block. Dephase a mark and subtract the all-ones matrix. The difference has rank two and no zero rows outside the mark. On the other labels it has entries $p_j[a_i,a_j]$ with nonzero $p_j$, where the bracket is a two-dimensional determinant. Entries of the original matrix are one for parallel vectors and $p_j/p_i$ between different directions. With at least three directions $p_i$ is constant along each and deleting the mark suffices. With two directions the rank-one cross block of the difference has entries $p_j/p_i-1$, so on one direction the parameter is constant by the two-by-two minors. That direction consists of a single label by distinctness, and deleting it suffices.

The remaining five points on both sides each have rank at least three, so their pairing has rank at least two by the product rank inequality. This contradicts the rank-one principal block.

## 4. Four points on a line

Let $L$ consist of four distinct collinear row representatives. Suppose first that their column span has dimension three. The projective projection from the row space to the dual of this column span has a single center, lying on the original line by the rank-one principal block. The group $t=0$ lies on that line since its image is the same single point. By Section 2 it contains exactly the four given classes. Each of the other at most two groups lies on a line through the same center, by the reciprocal formula of Section 1. Such a line and the original line lie in a plane. Each other group therefore has at most one class by Section 3, contradicting $n\ge8$.

It remains that the four column points are also collinear. There are exactly two parameter groups. No fifth class belongs to the zero group. Otherwise those five labels have a rank-one principal block by reciprocity and the zero parameter, impossible by Section 2 and the product rank inequality. Thus the zero group consists exactly of the four classes on the line. The other group lies in a plane on the column side since its restrictions to the two-space of rows have rank one. Hence there are at most five other classes and $n\le9$.

Let $E=J_0$ include every copy of the four classes. The dephased column is one everywhere, so proportional rows are equal and $d_i$ is constant within each class. Its size is at least six since there are at most five other classes, and the other group has size at least eight. Formula (1) or its dual applies by incidence. Its right side is $|E|$ by pair independence, since the four values $d_i$ are distinct on the four classes and each occurs at most twice. This contradicts rank at most four. The argument for column lines is identical.

## 5. Counting classes

Section 3 now gives the stronger plane bound of four: with five row points in a plane the principal block again has rank three with distinct rows, and deleting one label would give a rank-one block on four points. Its two sides have rank at least three by Section 4, impossible.

For $n\ge10$ the [mixed plane cover](mixed-cover.md) puts every class in a row plane or a column plane. These account for at most eight classes together. This gives $n\le9$ and completes the proof. In particular with nine classes no mixed plane cover exists. The [tensor argument](tensor-gap.md) excludes both cases.
