# Incident binary edges at a dyadic place

Let $O$ be a discrete valuation ring of mixed characteristic $(0,2)$ with maximal ideal $\mathfrak m$ and fraction field $K$. Write a bar for reduction modulo $\mathfrak m$. Let $T$ be a $16\times16$ matrix over $K$ of rank at most four, with diagonal $q$, $q^2=5$, and $T_{ij}T_{ji}=1$ for $i\ne j$. For distinct $i,j$ write

$$
 y_{ij}(x)=qT_{ix}T_{xj}T_{ji}.
$$

Both endpoints give $5$. Call an edge *binary* if all sixteen values are units and their residues take exactly two values. Write $Y$ for the positions with residue $1$ and $X$ for the others. Reversal preserves the partition and inverts the second residue.

**Theorem.** Suppose $\mathfrak m=2O$. If $ij$ and $jk$ are binary and $i,j,k$ are distinct, then they have the same ordered partition $(Y,X)$ with $|Y|=|X|=8$. Their second residues are reciprocal, and $y_{ki}(x)$ has residue one at every position. Each connected component of the graph of binary edges that contains an edge is complete bipartite on at most eight vertices.

The [incidence statement](../lean/Sic4/DyadicBinaryEdge.lean) starts with two lists of integral lifts and their respective residue values. The [graph statement](../lean/Sic4/DyadicBinaryGraph.lean) expresses the component by the two open neighborhoods of a single edge. No symmetry is assumed. The rest of $T$ need not be integral.

The [local incidence result](../lean/Sic4/DyadicIncident.lean) also holds when $2O$ is smaller than $\mathfrak m$, provided that on each of the two edges all entries in each part agree modulo $2O$. The two parts must still be distinct modulo $\mathfrak m$. The conclusion for the closing edge is modulo $\mathfrak m$.

## The two parts of one edge

Write $y=y_{ij}$ and $y'=y_{ji}$. The [edge moments](../lean/Sic4/DyadicEdgeMoments.lean) are $\sum y=20$ and $\sum y^2=40$ in either orientation. On $Y$ write $y=1+2a$ and $y'=1+2c$. On $X$ write $y=u(1+2b)$ and $y'=v(1+2d)$ for $uv=1$. Here $u$ lifts the second value modulo $2O$. The reversed expansions follow because $yy'=5$ except at the two endpoints, where it is $25$.

Let $m=|Y|$, $n=|X|$, and let $A,B,C,D$ be the sums of $a,b,c,d$, respectively. Then $m+n=16$ and $4$ divides $m+u^2 n-40$. Since $1-u^2$ is a unit, $4$ divides $n$. The two first moments give $\bar A+\bar u\bar B=\bar C+\bar v\bar D=0$. The reciprocal identity gives $\bar a=\bar c$ and $\bar b=\bar d$ at each position. Thus $\bar A=\bar B=0$ since $\bar u\ne\bar v$. In the square moment the terms beyond $m+u^2n$ lie in $4\mathfrak m$, using $\sum\bar a^2=\bar A^2$ and likewise for $b$. Dividing by four and reducing now shows that $n/4$ is even. This gives [eight positions in each part](../lean/Sic4/DyadicCounts.lean).

To divide the sums once more in the ramified case, observe that
$$
 A+uB=2(3-2u),\qquad C+vD=2(3-2v).
$$
Also $A+C,B+D\in2O$ by the reciprocal identity. Addition gives $(u-v)B\in2O$, so all four sums are [divisible by two in the ring](../lean/Sic4/DyadicDigits.lean). Write $A=2s,B=2t,C=2s',D=2t'$. In $(1+2a)(1+2c)=1+4r$, the correction $r$ equals six at the endpoints and one elsewhere. Thus $s+s'=\sum_Y(r-ac)$, with zero reduction. The same calculation gives $\bar t=\bar t'$. The first moments now give $\bar s=1,\bar t=0$.

For a list $a$ let $e_2(a)=\sum_{x<z}a_xa_z$. Substituting $\sum a^2=A^2-2e_2(a)$ and its counterpart on $X$ into the square moment, dividing by eight and reducing, yields
$$
 e_2(\bar a)+\bar u^2 e_2(\bar b)=1+\bar u^2.
$$
The reversed equation replaces $u$ by $v$. Since their squares have distinct residues,
$$
 e_2(\bar a)=e_2(\bar b)=1. \tag{1}
$$
This [single-edge statement](../lean/Sic4/DyadicTwoEdge.lean) uses multiplicative deviations in both parts. The [original calculation](dyadic-edges.md) uses additive deviations on $X$.

## The intersection of two partitions

For a binary edge define
$$
 P=\frac{u y'-v y}{u-v},\qquad Q=\frac{y-y'}{u-v}.
$$
Then $y=P+uQ$. On $Y$, $P$ is one modulo two and $Q$ is zero modulo four. On $X$ the roles are reversed. The extra factor of two follows from $a+c,b+d\in2O$ pointwise. These [linear combinations](../lean/Sic4/DyadicMaskLift.lean) separate the two parts to different precisions.

Write $y=y_{ij}, z=y_{jk}, z'=y_{kj}$ and $e=y_{ij}(k)=y_{ki}(j)$. The corresponding linear combinations for $z$ are $R,S$ with $z=R+wS$. Here $w$ is a unit lifting the values of $z$ on $X'$ modulo $2O$, where $(Y',X')$ is the partition of $z$. The [mixed moments](../lean/Sic4/DyadicAdjacent.lean) give
$$
 \sum yz=20(1+e),\qquad \sum yz'=\sum y'z=40,\qquad
 \sum y'z'=20(1+5/e).
$$
Thus the sums of $PR,PS,QR,QS$ are all divisible by four. Further,
$$
 y(x)z(x)=e\,y_{ik}(x)+20[\,x=j\,],\qquad
 \sum (yz)^2=40e^2+600\in 8O,
$$
where the exceptional product is $25$ in place of $5$.

Each of the four products of the separating lists is one modulo two on its own intersection $H$ and zero modulo four elsewhere. For any such product $L$, write $L=1_H+2d$. Since $\sum L\in4O$, $|H|$ is even and $\sum\bar d$ lies in the prime field. As $\bar d$ vanishes off $H$,
$$
 \frac{\sum L^2-|H|}{4}
 =\sum_H d+\sum d^2\equiv0\pmod{\mathfrak m}.
$$
This is the [divided square sum](../lean/Sic4/DyadicMask.lean).

Let $m=|Y\cap Y'|$. The four sizes are $m,8-m,8-m,m$. Every cross term in the square of $PR+wPS+uQR+uwQS$ is divisible by eight, since it includes $2PQ$ or $2RS$. Consequently
$$
 m(1-u^2)(1-w^2)\in 4\mathfrak m .
$$
Both factors after $m$ are units. An integer in $4\mathfrak m$ is a multiple of eight. Since $j\in Y\cap Y'$, we get $m=8$. This proves [equality of the partitions](../lean/Sic4/DyadicCells.lean) without assuming a common profile.

## Why the third edge is constant on reduction

If $\bar u\bar w\ne1$, the product identity and reversal give a third binary edge $ki$ with the same partition. The three endpoints all lie in $Y$. Even in the ramified case the third edge admits the [required lifts](../lean/Sic4/DyadicClosing.lean), since the cyclic product is $5e$ away from the three vertices and $25e$ at them, with $e\equiv1\bmod 2O$.

Index the edges $ij,jk,ki$ by $1,2,3$ and write $b_r$ for the reduced multiplicative deviations on $X$. Their sum is constant on $X$ by the [cyclic product](../lean/Sic4/DyadicCycle.lean). Each has coordinate sum zero and second elementary sum one by (1).

For each of the three edges take $Q_r$ as above. Write $Q_r=1_X+2d_r$. Then $\bar d_r$ is zero on $Y$ and equals $b_r$ on $X$, since $P_r\equiv0\bmod4O$ there. Every $\sum Q_r Q_s$ lies in $16O$. For $r=s$ use $\sum(y-y')^2=-160$. For consecutive edges the numerator of the cross sum is $20(e+5/e-2)$ and $e+5/e-2=((e-1)^2+4)/e$ is divisible by four. Dividing the [product of two differences](../lean/Sic4/DyadicSkewDelta.lean) by four and reducing gives
$$
 \sum_X(b_1-b_2)(b_2-b_3)=0.
$$
In characteristic two the left hand side equals the sum of the three pairwise dot products, as $\sum b_2^2=0$. By polarization of $e_2$, this forces $e_2(b_1+b_2+b_3)=1+1+1=1$. A constant list of length eight has second elementary sum zero. This [contradiction](../lean/Sic4/DyadicCommonSplit.lean) proves $\bar u\bar w=1$. The product identity gives residue one on the closing edge.

## Components

Write $B$ for the binary relation and $U$ for the relation in which all sixteen entries have residue one. For three distinct labels, $iBj$ and $jBk$ give $kUi$. In the other direction $iUj$ and $jBk$ imply $iBk$, using the product identity with $\bar e=1$. Reversal preserves both relations.

Fix $iBj$. Its two open neighborhoods are disjoint by the first rule. If $x$ is a neighbor of $i$, then $x=j$ or $xUj$. In the latter case $x$ and $j$ are nonadjacent, so applying the second rule in both directions gives them the same neighbors. Interchanging $i,j$ gives the other half. These two neighborhoods form an entire complete bipartite component. They lie in the same eight-element set $Y$ by the incident-edge theorem. The [five-vertex bound](dyadic-five.md) uses higher divisibility and a second calculation of the elementary sum to exclude components of size six or more.
