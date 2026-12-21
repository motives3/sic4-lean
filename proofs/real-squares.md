# Reconstruction from the squared real parts of triple products

Consider two families of sixteen equiangular unit representatives in $\mathbb C^4$, with squared overlap $1/5$. Write

$$
t_{ijk}=5\sqrt5\,(v_i^*v_j)(v_j^*v_k)(v_k^*v_i)
$$

on distinct labels, and use $t'$ for the other array. Assume $t'_{ijk}\in\{\pm t_{ijk},\pm t_{ijk}^{-1}\}$ on all triangles. This follows, for example, from equality of the squared real parts of the raw triple products, since their moduli are prescribed. The full-spark condition below bounds the multiplicity of any one triangle phase on an edge by three.

A triangle is white if $t\in\mu_4$, red if $t\notin\mu_4$ and $t'=\pm t$, and blue otherwise. These colors are independent of orientation. For a fixed mark $a$ the link is the complete graph on the fifteen remaining labels, with $ij$ colored as $aij$.

**Theorem.** Suppose every four vectors of the first family are independent (the full-spark hypothesis). If the squared real parts of all corresponding triple products agree, either a unitary or an antiunitary takes the first labelled configuration to the second. The labels stay fixed. We use four-column independence as an explicit assumption in this proof.

The main combinatorial step is that no link can have both its red and its blue graphs connected, where connectivity is on all fifteen vertices. We prove this first, independently of the fourth-root rectangle calculation.

## Triangle constraints in the link

Put $H=S^1/\mu_4$ and $g_{ij}=[t_{aij}]\in H$. Thus $g_{ji}=g_{ij}^{-1}$. On three link vertices $i,j,k$, the normalized triple product has class $g_{ij}g_{jk}g_{ki}$, by cancellation of opposite factors at $a$.

There is no rainbow triangle in the link. Further, whenever $ij,ik$ are red and $jk$ is blue, we have $g_{ij}=g_{ik}$. The same holds with the colors exchanged.

Indeed the quotient of the primed product by the unprimed product around the link triangle is, up to sign, the inverse square of the product of the blue factors. The product of the primed and unprimed products is, up to sign, the square of the product of the red factors, since the white factors have squares $\pm1$. One of these two expressions is a sign, so one of the two colored subproducts belongs to $\mu_4$. In a rainbow triangle neither does. In the stated two-color triangle the blue factor alone cannot, so the two red factors, taken around the triangle, have product in $\mu_4$, as required.

## A prime quotient with two colors

Call a set of vertices a module if every outside vertex has just one color to it, possibly depending on the outside vertex. Partition the link into modules so that the number of parts is minimal subject to being at least two. Such a partition exists by using singletons. Between any two parts all edges have one color. The quotient has no module of size strictly between one and the full order, since such a module would permit a merger. We call such a quotient prime.

For completeness, every complete graph without a rainbow triangle has a partition into at least two modules with at most two colors between them. To prove this by induction, take a partition of minimum size as above. If the quotient is smaller than the graph, apply induction to the quotient and lift. Otherwise the graph is prime. In a prime graph every color that occurs is connected, since a nonsingleton connected component is a module. Indeed any outside vertex sees the two ends of an edge of the component in the same color by the absence of a rainbow triangle, and this propagates along paths.

If the prime graph uses at least three colors, delete a vertex $v$ and use the inductive partition on the remaining graph. The claim is immediate for two or three vertices, so this deletion has at least two parts. Choose a color absent between these parts. By connectivity in the original graph, $v$ has a neighbor of that color in every part. Choose two other distinct colors present at $v$. An edge from $v$ of either of these colors forces every edge from its other end to every other part to have that same color, by looking at the chosen neighbor in the other part. If the two ends are in different parts, the edge joining them is forced to have both colors. If they are in the same part, their edges to another part would have to be both identical and different. This proves the claim.

Apply this argument to the prime quotient of the link. Both red and blue must remain connected and present since their graphs on the original link are connected. Thus these are its only colors. In particular its order is at least four, since two disjoint spanning trees need at least $2(n-1)$ edges.

## Forcing a single pair of inverse values in each color

On the red edges of the quotient, join two edges when they share an endpoint and their other endpoints are joined in blue. Call the components for this adjacency the forcing classes. The set of vertices incident with an edge of a given class is a module. Indeed, any vertex outside that set would extend the class to itself if its colors to the ends of one class edge were different. The edges of the class are connected by their endpoints. Hence the class meets every vertex by primeness.

We claim that every all-red triangle has its edges in one forcing class. Otherwise choose a class $C$ represented exactly once, say on $XY$, while $XZ,YZ$ are red outside $C$. At a forcing step from $XY$ to $YW$, the edge $XW$ is blue. In particular $W\ne Z$. The edge $ZW$ cannot be blue, since that would force $ZY$ into $C$. Thus $ZW$ is red and in the class of $ZX$, by the blue edge $XW$. This propagates the same property along every forcing chain, preventing $C$ from meeting $Z$. This contradicts the preceding paragraph. Every pair of incident red edges now belongs to the same class, by either a forcing step or an all-red triangle. Since the red graph is connected, all red edges belong to one class. The same proof applies to blue.

**Independence of representatives.** For a red quotient edge $XY$, choose representatives $x\in X,y\in Y$. The value $g_{xy}$ does not depend on these choices. To see independence of $x$ with $y$ fixed, follow a red forcing chain from $XY$ to some edge not incident with $X$. Such an edge exists because otherwise the red graph would be a spanning star and the blue graph disconnected. Until the first step dropping $X$, the other endpoint may change while $x$ stays fixed. The outgoing link values at $x$ agree at each such step by the triangle constraint. On dropping $X$ the shared endpoint is a different part. Hold its representative and the representative of the new part fixed. Their outgoing comparison at the shared endpoint shows that the value to $x$ is independent of $x$. Inverting and tracing back proves the assertion. Exchange $X,Y$ for independence of $y$.

The induced quotient values are therefore well defined. Along forcing chains the two outgoing values at the common endpoint agree. Consequently, in one orientation or the other, every red edge has value $\alpha$ for a single $\alpha\in H\setminus\{1\}$. Every blue edge likewise has value $\beta$ up to inversion. The two values need not be distinct from each other.

## Extremal parts

Call a quotient vertex favorable if all its outgoing red values agree and all its outgoing blue values agree, separately. We show that at least four vertices are favorable.

For a color with $\alpha\ne\alpha^{-1}$, orient its edges in the direction giving value $\alpha$. Either choice of the inverse pair is allowed. A directed two-step path in this color cannot have its endpoints joined in the other color, since the two outgoing values at the middle vertex would be different.

There is no directed monochromatic triangle. Suppose for example that there is a directed red triangle. Extend its vertices to disjoint nonempty parts $A,B,C$ with all red arcs $A\to B\to C\to A$, maximizing the size of their union. An outside vertex $v$ with blue edges to two parts must have only blue edges to the union. Indeed, on any such three selected vertices, two blue edges from $v$ and one red edge are impossible since the red edge and the two red arcs incident with its other endpoint would force opposite orientations. Using the two blue edges first forces blue to the third part and then to every part.

If $v$ has a blue edge to exactly one part, say to $a\in A$, then all its edges to $B,C$ are red. The blue edge to $a$ forces $v\to B$ and $C\to v$, so we may put $v$ in $A$, contradicting maximality. Thus every outside vertex has a single color to the union. The union is a module, hence all vertices by primeness. The blue graph would then be disconnected. This proves the assertion.

The orientation of each color with distinct inverse values is therefore transitive. If both colors have distinct inverse values, either independent choice of their directions gives a tournament without a directed triangle. A directed triangle with two colors would contain a forbidden directed two-step path. Hence the tournament has a source. The four choices give four distinct sources, since each vertex has an incident edge of each color. Every source is favorable.

If just one color has distinct inverse values, its transitive orientation has at least two sources and at least two sinks. A unique source in a finite acyclic graph reaches all vertices, and transitivity would make that source adjacent to every other vertex, disconnecting the other color. The same holds for a unique sink. Sources and sinks are disjoint by connectivity. These four vertices are favorable since the other color is self-inverse. If both values are self-inverse all vertices are favorable.

## A singleton and the two edge moments

Every nonsingleton part $X$ has size at least four. Fix $x,y\in X$ distinct. By independence of representatives, for every $z$ outside $X$ other than the original mark, $g_{xz}=g_{yz}$. Therefore $[t_{xyz}]=g_{xy}$, which also holds for $z=a$. All $16-|X|$ such products belong to one coset of $\mu_4$. Any individual value on the edge $xy$ occurs at most three times. Indeed equality of the triple products is equality of the ratios of overlaps with $x,y$, and four vectors with the same ratio would lie in one hyperplane. This is where the full-spark hypothesis is used. It follows that $16-|X|\le4\cdot3=12$.

The link has only fifteen vertices, so among four favorable parts at least one is a singleton $\{x\}$. On the edge $ax$ there are no white triangles. The red products lie in one coset of $\mu_4$ and the blue products in one coset, by favorability and independence of representatives.

For either SIC one has

$$
\sum_{y\ne a,x}t_{axy}^2=-2.
$$

Indeed put $h=v_a^*v_x$. The ordinary and tensor-square frame bounds $4,8/5$ follow from equality of trace moments in dimensions four and ten. More explicitly, both frame operators have trace sixteen, and their squared traces in the sense $\operatorname{tr}(S^2)$ are $16+240/5=64$ and $16+240/25=128/5$ respectively. For $r_y=(v_x^*v_y)(v_y^*v_a)$ the two identities are $\sum_y r_y=4\bar h$ and $\sum_y r_y^2=(8/5)\bar h^2$. Both omitted terms $r_a,r_x$ equal $\bar h$, and $t_{axy}=5\sqrt5 h r_y$. Consequently

$$
\sum_{y\ne a,x}t_{axy}=2\sqrt5,\qquad
\sum_{y\ne a,x}t_{axy}^2=5(8/5-2)=-2.
$$

Let $R,B$ be the red and blue sums of squares in the first array. The primed identity gives $R+\bar B=-2$ while $R+B=-2$. Both sums are real. Each is an integer multiple of a single nonreal complex number, since squaring one nonwhite coset gives a pair of opposite nonreal values. Both sums must vanish, contradicting $R+B=-2$.

This excludes a link with both colors connected.

## Disconnected links

Suppose both red and blue occur somewhere in the array. Then both occur in every link. For example, if the link at $a$ lacks red, every marked primed product equals the inverse unprimed product up to sign, including at the white edges. Multiplication around any link triangle gives the same conclusion for its unmarked triple, excluding red everywhere.

Fix a mark $a$ and take a disconnected color graph, say red. Since the graph has an edge it has a connected component $X$ of size at least two. Write $Y$ for the other labels, including $a$. Then $|Y|\ge2$. For any $y\in Y\setminus\{a\}$ and red edge $xx'$ of $X$, the two edges $xy,x'y$ are not red. They are either both white or both blue by the absence of rainbow triangles. In either case $g_{xy}=g_{x'y}$, by the triangle constraint in the blue case. Connectivity now gives, for fixed $y$, independence of $g_{xy}$ from $x\in X$.

Rephase the first family so all its overlaps at $a$ are positive. Then $\sqrt5\,v_x^*v_y=t_{axy}$ for $x\in X$ and $y\in Y\setminus\{a\}$. In each such column the normalized entries belong to a single coset of $\mu_4$. Rephase that column to put every entry in $\mu_4$. The column at $a$ already consists of ones. Thus the whole $X$ by $Y$ rectangular cross block, scaled by $\sqrt5$, has entries in $\mu_4$.

We show that its smaller side has at least six labels. On either side choose a pair of labels. On the edge of that pair, every triangle product with its third vertex on the opposite side lies in one coset of $\mu_4$, since its two cross factors are fourth roots of unity after normalization. If the opposite side has $n$ labels, these $n$ products have at most three copies of any value. In particular $n\le12$. Adding $12-n$ unit values would give three complete copies of the coset with sum zero. Thus their sum has modulus at most $12-n$. The remaining $14-n$ products on the edge contribute modulus at most $14-n$. The first moment forces

$$
2\sqrt5\le 26-2n,
$$

so $n\le10$. As both sides can be used, each side has at least six labels.

Every four-by-four minor of the rectangle is nonzero, since it is a scalar times the determinant of the product of two invertible matrices of representatives, by full spark. The whole block has rank four. The [fourth-root rectangle bound](fourth-roots.md) rules this out. If the shorter side has six or seven labels, it contains a forbidden $5\times9$ subrectangle after transposing if necessary. If both sides have eight labels it contains a forbidden $7\times8$ subrectangle.

## Recovering the lines

Only one of red and blue can therefore occur. If blue is absent, the two full arrays of triple products agree up to signs, so their marked squares agree. [Reconstruction from marked squares](square-rigidity.md) gives a unitary realizing the label correspondence. If red is absent, complex conjugation of the first family in an orthonormal basis reduces the comparison to the preceding case, giving an antiunitary. When all triangles are white either argument applies.

The converse follows from invariance of the triple products under unitaries and conjugation of the triple products under antiunitaries. The connected-link argument uses only the full-spark multiplicity bound and the SIC edge moments. The complete result also uses the separate fourth-root rectangle exclusion and the marked-square reconstruction theorem.

## The real field

Under the same full-spark hypothesis, let $u_{ijk}$ be the raw triples, $K=\mathbb Q(u_{ijk})$ and $F=K\cap\mathbb R$. Then
$$
F=\mathbb Q\big((\Re u_{ijk})^2:i,j,k\big).
$$
Indeed, the field on the right, say $D$, lies in $F$ by reversal of the oriented triples. For every $D$-embedding of $K$ into $\mathbb C$, each triple on three different labels maps to one of $u,-u,\bar u,-\bar u$. This follows from $u\bar u=1/125$ and the fixed value of $(u+\bar u)^2$. Repeated-index triples are rational.

To realize the conjugate table, use the [marked Gram chart](dyadic.md#an-obstruction-at-every-unramified-dyadic-place) with marked off-diagonal entries $1/5$, other diagonal entries $1/5$ and other off-diagonal entries $u_{aij}$. Apply the embedding entrywise. Opposite products and the prescribed moduli make the image Hermitian. Undo the positive scaling at the fifteen other labels by multiplying each of their rows and columns by $\sqrt5$. The resulting matrix has diagonal one, off-diagonal squared moduli $1/5$ and rank four. Its nonzero eigenvalues sum to sixteen and their squares sum to 64, so all four equal four. The raw triple products realize the image table because the scaling factors in each cycle occur in pairs.

By the theorem, every such embedding acts on $K$ as identity or conjugation. Thus it fixes $F$ pointwise. Since $K$ is a number field by [global finiteness](finiteness-status.md), separability and extension of embeddings give $F=D$.
