# Three-label blocks in residue characteristic three

Let $G$ have rank at most four, diagonal one and $G_{ij}G_{ji}=1/5$ for $i\ne j$ over a valued field. Write $k$ for the residue field and suppose $\operatorname{char} k=3$. An overbar on a sum denotes reduction of the sum. Its individual terms may have poles.

## A compatible block

For a [compatible triple](../lean/Sic4/PoleClass.lean) let $r_i,v_i$ be the two incident profiles and $w_i=r_iv_i$. All three $w_i$ are nonzero and both $\sum w_i$ and $\sum w_i^2$ vanish. Hence $\prod (X-w_i)=X^3-\prod w_i$. All three weights coincide.

Use units lifting $1/r_i$ to change the outgoing profile to a constant. The incoming profile is then constant as well. The bordered minor identity reduces to
$D_{ij}-D_{i0}-D_{0j}+D_{00}=0$.
With $D_{ii}=1$ this gives $D_{ij}=1+t_i-t_j$, where $t_0=0$. The opposite products equal $1/5=-1$, so $(t_i-t_j)^2=-1$ for distinct labels. Thus $t_1$ and $t_2$ are the two opposite roots. In the order $0,1,2$ the [block](../lean/Sic4/TernaryMode.lean) is

$$
H_{ij}=1+q(i-j),\qquad q^2=-1.
$$

Here $q$ is a residue scalar. Its sign can depend on the ordering. Normalizing the incoming profile gives the same form.

## The endpoint bound

For an exterior label $t$ write $r_{ij}(t)=G_{it}/G_{jt}$. Call $t$ an endpoint if all these ratios reduce to one. The degree of $r_{ij}$ is $j-i$ in $k$. The three cyclic ratios $X=r_{01},Y=r_{12},Z=r_{20}$ have degree one and $XYZ=1$ pointwise.

The [polarized identity](../lean/Sic4/FourierExterior.lean) gives

$$
\overline{\sum_{t\ \mathrm{exterior}} r_{ij}(t)r_{\ell h}(t)}
=20(H_{ij}H_{\ell h}+H_{ih}H_{\ell j})
 -25\sum_{t=0}^2 H_{it}H_{tj}H_{\ell t}H_{th}
=1+q(j-i+h-\ell).
$$

The [last equality](../lean/Sic4/TernaryMoment.lean) follows by expanding the three internal terms at $0,1,-1$. If there are eight endpoints, remove any eight. On the five remaining sites the seven functions $1,X,Y,Z,X^{-1},Y^{-1},Z^{-1}$ satisfy

$$
\overline{\sum AB}=-1+q(\deg A+\deg B).
$$

In particular each forward ratio has first and second sums reducing to $S=-1+q$ and $U=-1-q$ respectively. For inverse ratios these values are interchanged.

### Integral ratios

If the three cyclic ratios are integral at every site, all are units by the product relation. Consider the seven residue vectors in $k^5$ with the ordinary dot product. Their Gram matrix has rank two. Its restriction to $1,X$ has determinant $-q^2=1$. Differences of vectors of equal degree lie in the radical of their span. This radical is totally isotropic inside a nondegenerate three-space, so it has dimension at most one.

Suppose $X-Y\ne0$. On its support, $X^{-1}-Y^{-1}=-Z(X-Y)$ forces $Z$ to take one value $d$. Off the support $X-Z$ also vanishes, and $X=Y=Z=1$ by the cube equation. No forward ratio $C$ can take values only in $\{1,d\}$. Indeed

$$
\sum C(C-1)=d\sum (C-1)
$$

gives $q=dq$, forcing $d=1$ and contradicting $\sum C=S$. Cycling the argument leaves only $X=Y=Z=1$, the same contradiction. See [the finite case](../lean/Sic4/TernaryFinite.lean).

### Poles

A ratio with a pole has at least three poles. Scale by an entry of maximal absolute value and use the vanishing first and second sums of the leading terms. One or two nonzero terms cannot satisfy both identities. Hence, of a ratio and its inverse, at least one is integral everywhere.

If there is a pole, permute the cyclic ratios so that $X$ and $Y^{-1}$ each have one. This is possible by $XYZ=1$. We may take $Z$ integral, since otherwise replacing $(X,Y,Z,q)$ by $(Y^{-1},X^{-1},Z^{-1},-q)$ achieves this. Let $b,c,d$ be the residues of $X^{-1},Y,Z$. Then $b=cd$ and both $b,c$ are supported on at most two common sites. With $B=\sum b$ and $C=\sum c$, expansion on those two sites gives

$$
 B^2C-2B\sum cb+C\sum b^2
  =\left(C^2-\sum c^2\right)\sum db.
$$

Substitution of $B=U$, $C=S$, $\sum cb=\sum db=-1$, $\sum b^2=S$, $\sum c^2=U$ gives $2S^2=0$, impossible since $US=2$. This [identity](../lean/Sic4/TernaryPole.lean) allows either site to vanish. The [orientation argument](../lean/Sic4/TernaryTail.lean) and [endpoint theorem](../lean/Sic4/TernaryCap.lean) therefore cover all five-site cases.

## Two adjacent triples

Two adjacent compatible classes can be put in a [single gauge](../lean/Sic4/PoleAdjacent.lean) with respective diagonal blocks $H(q_r)$ and constant nonzero cross blocks $h_r$, $r=0,1$. Call this six-label residue matrix $P$. For a coefficient vector $a$ let $A_r=\sum_i a_{ri}$ and $A'_r=\sum_i i a_{ri}$. Then

$$
(Pa)_{ri}=A_r-q_r A'_r+h_r A_{1-r}+q_r i A_r.
$$

On vectors supported at positions 0 and 1 of each block, $Pa=0$ forces $A_r=A'_r=0$ on both blocks. Thus $P$ has rank at least four, and reduction gives the reverse inequality.

For each remaining label, [scale its column and row separately](../lean/Sic4/FourierRescale.lean) to obtain nonzero leading vectors $x,y$. The rank-four pivot gives $x=Pa$, $y=b^tP$, $x_i y_i=w$ and $y a=5w$. On each block $x,y$ are affine in $i$. Their product is constant at three points, so at least one slope vanishes.

Suppose no block carries a nonzero constant column or row. Then every zero slope kills that whole block. The two vectors are supported on opposite blocks, say $x$ on $r$ and $y$ on $t=1-r$. Now $A_r\ne0$, $A_t=0$, and $x_{t0}=0$ gives $q_t A'_t=h_t A_r\ne0$. But $w=0$ and $y a=0$ force the slope of $y$ on $t$ times $A'_t$ to vanish, a contradiction. This proves the [constant profile assertion](../lean/Sic4/TernaryPair.lean).

A nonzero constant row gives an endpoint by reciprocity, just as a nonzero constant column does. The ten exterior labels are thus covered by the two endpoint sets. Each triple also contributes its three labels to the other set. The two sets would cover all sixteen labels, exceeding their combined capacity of fourteen. This [excludes adjacency](../lean/Sic4/TernaryAdjacent.lean).
