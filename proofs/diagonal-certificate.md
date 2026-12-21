# Separation by 637 diagonal measurements

The [Gram certificate](anchor-certificate.md) uses all 75,165 entries of the twelve compressed blocks. There is a shorter separation test. It uses each diagonal entry once. The replacement for the Gram estimate is a bound on the columns of a left inverse.

## The criterion

Write $M_h$ for the linear map in (5) of the Gram certificate and $T$ for the proposed change of parameters. In the notation of (6), put

$$
 H_h(x)=D_h M_h(Tx)D_h,\qquad
 p_{hi}(x)=(K_h^tH_h(x)K_h)_{ii}.
$$

Let $A$ have 637 rows and 539 columns, and let $B$ have the transposed dimensions. Use the rows in [block order](../lean/Sic4/AnchorDiagIndex.lean). Assume

$$
 \max_i\|Be_i\|_2\le165,\qquad
 \|A^t\mathbf 1\|_2\le 1/900,\qquad
 \|BA-I\|_F\le1/8.
$$

Suppose $p_{hi}(x)\ge0$ for every $h,i$. If the sum of the negative parts of $y=Ax$ is at most $\|x\|_2/550$, then

$$
 \frac78\|x\|_2\le\|By\|_2\le165\|y\|_1
 \le165\left(\frac1{900}+\frac2{550}\right)\|x\|_2.
$$

The last step uses $\|y\|_1=\sum_i y_i+2\sum_i\max(0,-y_i)$. The rightmost coefficient is strictly smaller than $7/8$. Thus $x=0$. See [the general criterion](../lean/Sic4/AnchorDiagCriterion.lean).

Applying the criterion to $Tx=0$ proves injectivity of $T$, hence surjectivity in dimension 539. For any physical Gram difference in the image of $M$, we can now write it as $M(Tx)$. The reference columns are killed by the corrected kernels. Each $p_{hi}(x)$ is consequently a diagonal entry of a positive semidefinite matrix. The same criterion forces this $x$ to vanish. [The Lean argument](../lean/Sic4/AnchorDiagInputs.lean) keeps these two uses separate.

## Error budget

Take $Y_h$ at denominator $2^{40}$ as in the Gram certificate. The squared Frobenius norm of the array $(H_h(e_a))_a$ is at most $m_h^2$, where in block order

$$
 (m_h)=(341,116,31,109,23,7,32,22,7,18,8,8),\qquad \sum_h m_h=722.
$$

The [row norms](../lean/Sic4/AnchorAllNorms.lean) and [weighted bounds](../lean/Sic4/AnchorScaleSpecific.lean) are kernel checked. To replace $K_h$ by $Y_h$, write the difference of the two quadratic forms as two bilinear terms, each containing one factor $K_h-Y_h$. Cauchy–Schwarz over the kernel columns bounds the total absolute diagonal error in block $h$ by

$$
 (\|K_h\|_F+\|Y_h\|_F)\|K_h-Y_h\|_F m_h\|x\|_2
 \le 81\cdot 2^{-25}m_h\|x\|_2.
$$

If the error of $A$ relative to the diagonal coefficients computed with $Y_h$ is at most $2^{-31}$ per entry, the total negative part is at most

$$
 (81\cdot 2^{-25}\cdot722+637\cdot24\cdot2^{-31})\|x\|_2
 <\|x\|_2/550,
$$

since $\sqrt{539}<24$. See [the error estimate](../lean/Sic4/AnchorDiagError.lean) and [its application](../lean/Sic4/AnchorDiagCombination.lean).

## Integer comparisons

Both $A$ and $B$ have denominator $2^{32}$. Write $A_0,B_0$ for the numerators. Lean checks the two [column estimates](../lean/Sic4/AnchorDiagDigits.lean) and bounds every entry of $B_0A_0-2^{64}I$ in absolute value by $2^{50}$. This gives $\|BA-I\|_F\le539/2^{14}<1/8$. Each check of a [packed row](../lean/Sic4/AnchorDiagProduct.lean) includes a proof that no carry alters another entry.

To check the proposed measurements, replace each $\sqrt p$ by $2^{-80}\lfloor2^{80}\sqrt p\rfloor$ for $p=1,5$. Multiply the resulting diagonal coefficient by $4320\cdot2^{256}$ to obtain the integer $Z_{hia}$ defined by [diagNumerator](../lean/Sic4/AnchorDiagTrunc.lean). The denominator 4320 clears every rational row. The remaining powers of two account for the two kernel factors, the parameter matrix and the truncated radical. The required inequality is

$$
 |Z_{hia}-(A_0)_{(h,i),a}\,4320\cdot2^{224}|\le4320\cdot2^{223}.
$$

[The external checker](../checks/anchors/diagonal.py) reads the integer literals in the Lean sources and checks all 343,343 inequalities with arbitrary-precision arithmetic. Run it from the repository root with Python and gmpy2.

```sh
python -B checks/anchors/diagonal.py
```

## Scope of verification

[AnchorDiagonal](../lean/Sic4/AnchorDiagonal.lean) gives the classification from the entry inequalities and a common graph reduction. To check a whole row at once, [the packed test](../lean/Sic4/AnchorMeasureCheck.lean) uses signed coefficients spaced 416 bits apart. The unrounded integer residuals have magnitude at most $2^{405}$. Add $2^{414}+4320\cdot 2^{223}$ to each digit of the residual and to each digit of its negative. Both words have bit 414 set and bit 415 clear in each lane exactly when the two inequalities hold. The magnitude bound prevents carries between lanes.

Lean verifies the packed linear forms and the symmetry of the selector. The [initial columns](../lean/Sic4/AnchorMeasureRemaining.lean) comprise all 27 columns in blocks 7 through 11 and the first column in block 0. [The other 609 columns](../lean/measurements/JoinMeasures.lean) complete the verification of all 343,343 entries. Combined with the [graph identities and rational elimination](graph-replay.md), these inequalities give the [classification of sixteen lines](../lean/FullClassification.lean).

The [integer verifier](../checks/README.md#three-anchor-certificate) provides a separate check. The original comparison with two full matrix norms remains available as `of_full_comparison` in [Targets.lean](../lean/Targets.lean).
