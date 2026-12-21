# Why the leading dyads split

Take a directed triangle $t_i\to t_{i+1}$ in the active matrix $N$, with indices modulo three. We use the [triangle pivot](../lean/Sic4/DyadTrace.lean) **without** assuming that quadrangles are absent. Put
$$
 A_i(x)=N_{x,t_{i+1}}/N_{t_i,t_{i+1}},\quad B_i(x)=N_{t_i,x}.
$$
The rank-one remainder after the three pivots gives scalars $l_x,r_y$ with
$$
 N_{xy}=\sum_i A_i(x)B_i(y)+l_xr_y.
$$
Since there is no digon, $A_i(x)B_{i+1}(x)=0$. Write $T_i$ for the labels with $A_i(x)B_i(x)\ne0$, namely the intermediates of two-step paths from $t_i$ to $t_{i+1}$. These three sets are pairwise disjoint.

## Two nonempty sets give a direct summand

For $x\in T_i$ we have $l_xr_x=-A_i(x)B_i(x)\ne0$. After dividing $A(x)$ by $l_x$ and $B(x)$ by $r_x$, their entries in the order $i,i+1,i+2$ are
$$
 (p_x,O_x,0),\qquad (-1/p_x,0,I_x),\qquad I_xO_x=0.
$$
For $x,y\in T_i$ the normalized entry $N_{xy}/(l_x r_y)$ is $1-p_x/p_y$. At least one of the two opposite entries vanishes, so $p_x=p_y$.

Suppose $T_i$ and $T_{i+1}$ are nonempty. Call their constant parameters $p,q$. For $x\in T_i,y\in T_{i+1}$ the two opposite entries give
$$
 (1+p I_y-O_x/q)(1+O_y I_x)=0.
$$
This [scalar identity](../lean/Sic4/DyadInterface.lean) makes both contact parameters constant on at least one of the sets. If all $I_x$ vanish, fixing $y$ fixes all $O_x$. If all $O_y$ vanish, fixing $x$ fixes all $I_y$. Otherwise take $u$ with $I_u\ne0$ and $v$ with $O_v\ne0$. Thus $O_u=I_v=0$. If some $O_z=0$ on the second set, the equation with $y=z$ makes all $O_x=O_u=0$. Then taking $y=v$ gives $O_v I_x=-1$ for every $x$. If instead all $O_y\ne0$, then all $I_y=0$ and $O_y I_u=-1$ for every $y$.

On the [constant set](../lean/Sic4/DyadBypass.lean) the normalized profiles fix both the entire row up to $l_x$ and the entire column up to $r_x$. The corresponding $D_x=N_{\cdot x}N_{x\cdot}$ are proportional. In the case of $T_i$, the coordinate $(t_i,t_{i+1})$ is nonzero precisely there, so their line meets the span of the other dyads only at zero. The [complement](../lean/Sic4/DyadSeparator.lean) contains $t_i$. This gives a nontrivial split.

## If at most one set is nonempty

Allow only $T_k$ to be nonempty, choosing any $k$ when all are empty. Define
$$
 L_i(x)=l_xB_i(x),\quad R_i(x)=r_xA_i(x),\quad h(x)=l_xr_x.
$$
The three triangular products $A_i(x)B_i(x)$ vanish except possibly at $k$, where the product is $-h(x)$. In the product of the triangular parts of $N_{xy}$ and $N_{yx}$, terms with distinct indices vanish by the forbidden reverse positions. The product is therefore $h(x)h(y)$. Expanding $N_{xy}N_{yx}=0$ gives
$$
 L(x)\cdot R(y)+R(x)\cdot L(y)+2h(x)h(y)=0.
$$
The seven-coordinate vectors $(L,R,h)$ span a totally isotropic subspace for a nondegenerate bilinear form. Their [rank is at most three](../lean/Sic4/DyadSeven.lean).

Three more coordinates $C_j(x)=A_j(x)B_{j+2}(x)$ suffice to recover the whole dyad. Indeed,
$$
\begin{aligned}
 (D_x)_{ab}
  &= \sum_j A_{j+2}(a) C_j(x) B_j(b)-A_k(a)h(x) B_k(b)\\
  &\quad + \sum_j A_j(a)L_j(x)r_b
          + \sum_j l_a R_j(x) B_j(b) + l_a h(x)r_b .
\end{aligned}
$$
This [linear reconstruction](../lean/Sic4/DyadCoordinates.lean) bounds the dyad dimension by six. An unsplittable family would have dimension at least seven by the [factor bound](dyad-splitting.md). In either case the dyads [must split](../lean/Sic4/DyadMixed.lean).
