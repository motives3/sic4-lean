# Recognizing a SIC from six rays

Let $S$ consist of sixteen complex lines in dimension four with squared overlap $1/5$. Write $v_i$ for unit representatives, $P_i=v_iv_i^*$, and

$$
 T(a,i,j)=\langle v_a,v_i\rangle\langle v_i,v_j\rangle\langle v_j,v_a\rangle .
$$

Assume that any four columns of $S$ are independent. This is the explicit [full spark hypothesis](../lean/Sic4/SignSpan.lean) in the Lean theorem. The proof uses no group action on $S$. A second configuration need not satisfy this extra hypothesis.

**Six-ray test.** There is a six-element set $B$ of labels whose lines determine the entire unordered SIC in the given coordinates. For any $a\in B$, the following are equivalent.

1. $S$ is unitarily equivalent to the reference configuration.
2. There is one injection $\tau:B\to\{0,\ldots,15\}$ such that
   $T(a,i,j)=\overline{T(\tau a,\tau i,\tau j)}$
   for all ten pairs $i<j$ in $B\setminus\{a\}$.

An injection extends to a permutation, as used in [six_reduction](../lean/Sic4/SixTen.lean). Reversing one pair of indices conjugates one entry. For a simultaneous match one can restrict the antiunitary symmetry given by the [classification](unrestricted.md) to the entire set $B$.

## Seven common rays

Suppose $S$ and $S'$ share at least seven lines. Delete all common lines, leaving lists $X,Y$ of length at most nine. Use the sesquilinear form

$$
 Q(f,g)=\sum_{x\in X} f(x)\overline{g(x)}
        -\sum_{y\in Y} f(y)\overline{g(y)}
$$

on homogeneous polynomials of the same degree. It vanishes on quadratics by the [second moment identity](../lean/Sic4/SixResidual.lean). Write $\ell_i(x)=v_i^*x$ and $m_I=\prod_{i\in I}\ell_i$ for a triple of common labels. If two triples meet, $Q(m_I,m_J)=0$ because the common factor contributes $1/5$ at every residual point. This argument also allows the other two factors on each side to be arbitrary linear forms.

Choose six common labels $B$. Index rows by its twenty triples $I$ and columns by the complements $B\setminus J$. Then $Q(m_I,m_{B\setminus J})$ is diagonal. Its rank is at most $|X|+|Y|\le18$, since each point contributes a rank-one matrix. Thus some [diagonal entry is zero](../lean/Sic4/SevenRank.lean).

Take the corresponding disjoint triples $I,J$. Hold $m_I$ fixed and vary one factor of $m_J$. The resulting functional vanishes on that factor and on each of the three factors indexed by $I$. These four directions span by hypothesis. Repeat for the other two factors of $m_J$. This gives $Q(m_I,g)=0$ for every cubic $g$. Conjugate symmetry passes this conclusion to every disjoint triple by the same argument. The [graph of disjoint triples is connected](../lean/Sic4/SevenConnect.lean) on at least seven labels. Indeed two triples differing in one element have a common disjoint triple. Finally the products of three distinct linear forms from six labels span all cubics. After fixing two distinct factors there are four available choices for the last, and one repeats this extension with successively fewer factors fixed. Thus [all third moments agree](../lean/Sic4/SevenCommon.lean).

To recover a projector $P$ of $S$, write $c_i=(5\operatorname{tr}(PP'_i)-1)/4$. The SIC expansion is $P=\sum_i c_iP'_i$. The first three moments give $\sum_i c_i^2=\sum_i c_i^3=1$ by comparison with the coordinates of $P$ in $S$. The real coefficients satisfy $c_i\le1$, so $\sum_i c_i^2(1-c_i)=0$ makes exactly one coefficient equal to one and the rest zero. This [identifies the unordered sets](../lean/Sic4/SevenIdentify.lean).

## A determinant for six common rays

Fix six labels and order their forms $A_l=5P_l-I$. A unit vector $x$ outside the six satisfies $x^*A_l x=0$ for all $l$. Use the eight-row determinant

$$
 H_x(a,z)=\det\begin{pmatrix}
  x^*A_1 & (A_1 z)^t\\
  \vdots & \vdots\\
  x^*A_6 & (A_6 z)^t\\
  a&0\\
  0&x^t
 \end{pmatrix},
 \qquad J(x)=H_x(x^*,x).
$$

Here $a$ is a row, and $t$ denotes ordinary transpose. Lean puts the last two rows in two fixed slots, which changes at most the common sign. Representative phases cancel in $J$.

Suppose two SICs contain these six rays. Again remove every common ray, allowing additional common rays. Denote the difference of the two remaining sums by $\Delta$. For rows $a,b,c$ put

$$
 F(a,b,c;z)=\Delta_x (b x)(c x)H_x(a,z).
$$

The following properties are the key to comparing completions.

* The first six rows annihilate $(x,0)$. Exchanging the last two rows with a third trial row gives $(a x)H_x(b,z)=(b x)H_x(a,z)$. Thus $F$ is symmetric in its three row arguments.
* They also annihilate $(z,-\bar x)$. The [same row identity](../lean/Sic4/SixExchange.lean) now gives
  $(a z)H_x(b,z)-(b z)H_x(a,z)$ equal to the determinant with final rows $(a,0),(b,0)$. In each term only two of the four left columns still contribute factors of $\bar x$. Multiplying by $(c x)(d x)$ and applying the [second moment identity](../lean/Sic4/SixSecond.lean) gives
  $(a z)F(b,c,d;z)=(b z)F(a,c,d;z)$.
* If $z$ is another unit solution of the six equations on a different ray, the first six rows annihilate $(x,0),(0,\bar z),(z,-\bar x)$. These three vectors are independent. The final rows cannot remove the whole kernel. Hence $H_x(a,z)=0$ for every $a$. At $z=x$ and $a x=1$ the first row identity gives $H_x(a,x)=J(x)$. See the [bordered determinant identities](../lean/Sic4/SixKernel.lean).

For two distinct directions $z,w$ in the first SIC outside the six, including any additional common directions, choose dual rows $a,b$ with $a z=b w=1$ and $a w=b z=0$. Symmetry and the second identity give

$$
 F(b,b,b;z+t w)=t^3 F(a,a,a;z+t w).
$$

For a fixed row $a$, the polynomial $F(a,a,a;z+t w)$ has degree at most three in $t$ and cubic coefficient $F(a,a,a;w)$. This follows by expanding the four right columns, one of which supplies the last row in each nonzero term. Comparing cubic coefficients gives $F(b,b,b;w)=F(a,a,a;z)$. The [Lean comparison](../lean/Sic4/SixCubic.lean) uses evaluations at $\pm1,\pm2,\pm3$.

Consequently $J$ has one common value on the disputed rays of the first SIC. Any additional common ray has evaluation zero in $F$, so its presence forces that common value to be zero. In particular, if two exterior $J$ values differ, they cannot both be disputed. At least one exterior ray is therefore common. The seven-ray argument now proves [unique completion](../lean/Sic4/SixTest.lean). This implication also covers singular overlap equations.

## Finding a determining set

Choose any ray $x$. The sixteen projectors span all complex matrices. The rows $(x^*A,(Ax)^t)$ together with $(x^*,0),(0,x^t)$ therefore span the eight-dimensional row space. For example $A=xu$ produces $(u,(u x)x^t)$ for any row $u$, and $A=v x^*$ supplies the other half. The identity matrix contributes the sum of the two fixed rows. Extend the fixed rows to a basis with [six measurement rows](../lean/Sic4/SixTransverse.lean). This gives $J(x)\ne0$.

Fix any five of those six rows. Let $D(k,j)$ denote the determinant at $v_j$ when the remaining row is supplied by $v_k$. Entries with repeated rows vanish. The diagonal is zero because the measurement at $v_j$ is a linear combination of the fixed border rows there. Also $\sum_k D(k,j)=0$ by $\sum_k P_k=4I$. Both facts are [row identities](../lean/Sic4/SixJacRows.lean).

Suppose every choice $k$ gives a constant $d_k$ on the exterior labels. Restrict $j,k$ to the eleven labels outside the fixed five. Then $\sum_{k\ne j}d_k=0$ for all $j$, so all $d_k$ coincide and are zero. This contradicts the starting determinant. [Changing at most one row](../lean/Sic4/SixDetermine.lean) therefore yields a determining set. After selecting the initial basis, one can leave any five measurement labels in place and try at most eleven choices for the last label.

## From ten entries to one symmetry

The omitted marked entries are fixed by the common overlap or by conjugate reversal. The ten equalities thus give the full marked table on $B$. Rephase the conjugate columns at $a$ to obtain [equal Gram matrices](../lean/Sic4/SixRephase.lean). Four independent columns give one unitary aligning all six columns. The resulting copy of the conjugate SIC contains $B$, hence is $S$ by unique completion. This supplies a global antiunitary symmetry. Conversely a global antiunitary symmetry matches every such subset. The [antiunitary classification](../lean/Sic4/AntiClassification.lean) identifies precisely the standard class.

The [unrestricted target](../lean/Targets.lean) names the four-column independence and simultaneous matching inputs separately. The proof of the six-ray test uses no prior classification of the possible six-ray shapes.
