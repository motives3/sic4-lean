# Two rank tests for descent

Let $G$ have rank four, sixteen labels, diagonal one and off-diagonal opposite products $-1$ over the algebraic closure of $\mathbb F_3$. Bracketed powers are entrywise. We allow diagonal similarity throughout.

## A gap for the 80th power

**Theorem.** For a positive even divisor $d$ of $80$, if $\operatorname{rank}(G^{[d]})\le3$, then $G$ can be written over $\mathbb F_{81}$. In particular the rank of $G^{[80]}$ is either one or at least four.

Put $H=G^{[d]}$. Its diagonal and opposite products are one. Every diagonal similarity on $H$ lifts to one on $G$ by taking $d$-th roots. A class of three proportional rows of $H$ suffices by [three-row descent](rational-rows.md): make the corresponding rows all ones by dephasing at one member. Then every entry in the three rows of $G$ has order dividing $d$. Assume therefore that all proportionality classes have size at most two.

Dephase at one label so that its row and column in $H$ are one. Subtract the all-ones matrix to get $K$. Its rank is $\operatorname{rank}(H)-1$, its diagonal is zero, and its zeros occur in symmetric positions. Rank one is impossible because two opposite nonzero entries would have nonzero product of the two diagonal entries. Rank zero proves the result.

At rank two, let $A$ comprise the zero rows and let $B$ be the other labels. Factor $K$ on a two-space. At each label of $B$ the column factor is nonzero and annihilates the corresponding nonzero row $a_i$. Hence
$$
 K_{ij}=p_j[a_i,a_j],\qquad i,j\in B,\quad p_j\ne0,
$$
where the bracket is the determinant. If the rows are not parallel the opposite products give $[a_i,a_j]=1/p_i-1/p_j$, hence $H_{ij}=p_j/p_i$. For parallel rows $H_{ij}=1$.

If there are at least three directions, $p_i$ is constant along each. Otherwise two proportional rows with distinct $p_i$ force all the $p_j$ outside their direction to agree by the determinant formula. That contradicts the existence of two other directions. Thus the principal block on $B$ has rank one, with $|A|\le2$ omitted labels. For just two directions, the cross block of $K$ has rank one. Its entries are $p_j/p_i-1$, so by the two-by-two minors the values on at least one direction are constant. That direction consists of proportional rows in $H$, so has size at most two. Deleting it again leaves a rank-one principal block.

After dephasing the remaining principal block the corresponding entries of $G$ belong to $\mathbb F_{81}$. Its rows and columns span by [incidence](incidence.md), so choose rank factors on that block over this field. The 81st power fixes the corresponding dyads. On at most two omitted labels it preserves the span of their dyads by (1) of [three-row descent](rational-rows.md), since their sum of tensor squares is fixed and its contraction image is their span. Its only rank-one lines are the given ones by independence of any two rows and columns. Thus the omitted dyads are permuted, with trace fixing the scale. The permutation is even by the basis determinant argument, so both dyads are fixed. Factoring these rational dyads over the base field gives the required gauge. Conversely if the Gram is defined over this field every entry has 80th power one, giving the gap. The [reference test](../checks/power_rank.py) also checks the 40th power on two specific reference arrays.

For $d=80$, [the tensor argument](tensor-gap.md) also excludes rank four, giving rank one or at least five.

## Cross-mark differences

A [single rank-two difference](single-defect.md) in any gauge already implies rationality up to diagonal similarity. For [differences of rank at most three](marked-defects.md), five marks suffice. The following elementary argument records the underlying triangle restrictions under the stronger hypothesis at every mark.

Let $G(h)$ denote the unique diagonal gauge in which the $h$-th row is one. Put $K(h)=G(h)^{[81]}-G(h)$.

**Proposition.** Suppose every $K(h)$ has rank at most two. Then at least one of the following holds, in a suitable gauge.

1. The array is defined over $\mathbb F_{81}$.
2. There is a four-label principal subarray over $\mathbb F_9$.
3. $G^{[81]}=G^\mathsf T$.

To prove this assume the first two alternatives fail. Group the labels by proportional rows of $G^{[80]}$. No class has three labels by three-row descent, so there are at least eight classes. Call a triangle balanced if its oriented product of $G$ entries belongs to $\mathbb F_{81}$. Repeated classes give balance automatically. On distinct classes the condition is independent of representatives, by reciprocity of the 80th powers.

For a fixed $h$ the zero rows of $K(h)$ are precisely its class. The matrix is hollow with symmetric zero pattern, so it has rank two by the same rank-one exclusion. Outside the zero rows factor it as $p_j[a_i,a_j]$ as before. Thus balance with $h$ is the equivalence relation of parallel row factors among the other classes. Moreover for $z=G(h)_{ij}$ a nonzero difference gives
$$
 K(h)_{ji}=K(h)_{ij}/z^{82},\qquad z^{82}=-p_j/p_i.
$$
Hence a triangle whose three edges are all unbalanced with $h$ has oriented product $t$ with $t^{82}=-1$.

Define the line through two classes to consist of them and every class balanced with them. By the equivalence relation at either endpoint, any two classes on a line generate that same line. No line contains all classes, since that would give the first alternative after dephasing. For a triple on a line, any outside class witnesses $t^{82}=-1$. As $t^{80}=1$, we have $t^2=-1$. Four classes on a line would therefore give the second alternative by dephasing a quartet. Every line has at most three classes. The three lines of any noncollinear triangle cover at most six classes and again there is an outside witness. This proves $t^{82}=-1$ for every triangle on three distinct classes.

Consequently $L_{ij}=-G_{ij}^{82}$ on cross-class edges has opposite products and triangle products one. Thus $L_{ij}=c_i/c_j$ on these edges. Indeed fix a base vertex $u$, put $c_u=1$, and use $c_i=L_{iu}$ off its class. For another member $v$ of its class use $c_v=L_{vj}c_j$ for any outside vertex $j$. Two choices in distinct classes agree by the triangle products with $u,v$ separately, and choices in the same class agree via a third class.

Taking 82nd roots to change gauge now gives $G_{ij}^{81}=G_{ji}$ across classes. The difference $G^{[81]}-G^\mathsf T$ has rank at most eight and is supported on a matching within the classes. Its nonzero entries come in pairs by reciprocity, so at most four edges differ. There are at least eight untouched labels. Their common principal block has rank four by incidence, hence contains a nonsingular four-by-four minor. Interpolation using the common full rows and columns of this minor recovers every remaining entry. This proves the third alternative.
