# Checking the Lean proofs

For the classification start with [FullClassification.lean](FullClassification.lean). See [Main.lean](Sic4/Main.lean) for the equivalent recognition tests and [EquilibriumSymmetry.lean](Sic4/EquilibriumSymmetry.lean) for reconstruction by edge weights. [Audit.lean](Audit.lean) includes a direct check of the theorem about sixteen vectors. It expands the equivalence and orbit predicates and distinguishes unitary permutations from scalar changes of phase.

The toolchain is [Lean 4.24.0](lean-toolchain). All nine dependencies are pinned in [lake-manifest.json](lake-manifest.json), including mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`.

The [clean Linux build and audit](REPRODUCTION.md) covered all 2,830 modules and 70,849 local declarations. The report gives the build method, the axiom check and a digest of the proof sources.

## Checking the proofs without generating C

Start in a fresh checkout with Git, elan, curl, tar and Python 3.9 or later. Run the following in a POSIX shell from the repository root.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake env python3 -B verify_lean.py --jobs 4
```

In PowerShell use

```powershell
Set-Location lean
$env:LEAN_NUM_THREADS="1"
lake exe cache get
lake env python -B verify_lean.py --jobs 4
```

The cache supplies external dependencies. If the default endpoint is unavailable, the pinned mathlib version also supports `USE_FRO_CACHE=1 lake exe cache get` in a POSIX shell. In PowerShell set `$env:USE_FRO_CACHE="1"` before retrying the cache command.

The [driver](verify_lean.py) checks the import graph and compiles 2,829 modules followed by [Sic4.lean](Sic4.lean). It invokes Lean with `-j1 -DautoImplicit=false -DwarningAsError=true`, the source root and `-o` for each output. It then runs the original [Audit.lean](Audit.lean) against those outputs. Each run starts with a new output directory under `.lake/`. Set `--jobs 1` on a machine with limited memory. With `--plan` the script checks only the import graph.

The proof needs the Lean modules. Generating C as well can take hours because of the large integer literals in the elimination tables. To use the standard Lake build, replace the driver command with

```sh
lake build Sic4
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
```

[Verify.ps1](Verify.ps1) runs this Lake build and audit in PowerShell. A full check of the graph records and diagonal measurements takes several hours even without generating C.

## Proof of uniqueness

The main result is [Working.sixteen_lines](FullClassification.lean). It determines the common squared overlap of sixteen distinct equiangular lines in dimension four and proves unitary equivalence to the reference configuration. The theorem `Working.unrestricted` proves the [original target](Targets.lean). The four finite conditions in [Pending](Sic4/ReplayFrontier.lean) are discharged by `Anchor.Replay.completed`.

* [Graph replay](Sic4/ReplayGraphAll.lean) proves all 1,090,840 node tests. [Induction on node numbers](Sic4/ReplayGraph.lean) interprets the sparse rows.
* [Determinants](Sic4/ReplayMinorRanges.lean) and [requests](Sic4/ReplayQueryRanges.lean) supply the remaining intervals of the [signed root identities](Sic4/ReplayFastRoots.lean). Together with the initial intervals, these checks cover 8,194 slots and 11,792 requests.
* [Column assembly](measurements/JoinMeasures.lean) supplies the last 609 columns. [The diagonal argument](Sic4/AnchorMeasureChain.lean) uses all 637 measured columns, each with 539 entries.

The [entry map](Sic4/ReplayQuery.lean) covers all twelve matrices. [Rational elimination](Sic4/ReplayLinear.lean) and the [common span](Sic4/ReplaySpan.lean) use one vector of 539 coefficients. See [the derivation](../proofs/graph-replay.md) for the distinction between an equation on graph variables and the assertion that its value on a SIC is zero.

The [reference kernels](Sic4/AnchorKernels.lean), [scale estimates](Sic4/AnchorAllNorms.lean), [matrix bounds](Sic4/AnchorDiagDigits.lean) and [left inverse residual](Sic4/AnchorDiagLeft.lean) are kernel checked. The proof uses a reference action only for the explicit frame. The final [reconstruction](Sic4/AnchorRecovery.lean) requires equality of just two real Gram tables. See the [mathematical proof](../proofs/unrestricted.md) and [diagonal criterion](../proofs/diagonal-certificate.md).

The [full comparison](../proofs/anchor-certificate.md) with two squared norms gives an alternative implication. The Lean proof above uses the diagonal argument. Running the [external arithmetic checks](../checks/README.md#three-anchor-certificate) is optional for this proof.

Several modules check large blocks of integers. On a machine with limited RAM set `LEAN_NUM_THREADS=1` before building. The `eval%` expressions generate candidate numerals. Each cached value used in a proof is checked against its defining expression in the kernel.

## Target statements

[Targets.lean](Targets.lean) is a separate file for the statements at the two ends of the argument. Its definitions of `Unrestricted` and `DyadicSlope` serve as explicit targets. The first takes sixteen arbitrary distinct equiangular lines with an unspecified common squared overlap. The second asks for a triangle of weight at least three or a quadrangle of weight at least four under the original local matrix assumptions. The checked implications explain exactly what follows from a proof of each input. For instance, `phases_from_slope` requires `DyadicSlope` as an explicit hypothesis. Check these implications separately after building the library.

```sh
lake env lean -DautoImplicit=false -DwarningAsError=true Targets.lean
```

## Checking a single step

After installing the dependencies, run [CheckStep.ps1](CheckStep.ps1) from this directory. For example,

```powershell
./CheckStep.ps1 -Modules Sic4.DyadicBinary,Sic4.DyadicGauge -Theorems Sic4.Dyadic.binary_row_balance,Sic4.Dyadic.missing_ab_weights
```

The command builds the selected modules and prints the types and axioms of the named theorems. It checks that each belongs to one of the selected modules and runs the dependency audit on the imported local modules. Use the printed hypotheses to check the application in the written argument. The full build above also covers the other modules and statement regressions.

## A fixed mark

[StarTest](Sic4/StarTest.lean) proves that the binary weight and cubic balance equations at one mark characterize the standard class. [StarLocal](Sic4/StarLocal.lean) shows that the older energy can also be evaluated at one mark. [StarObstruction](Sic4/StarObstruction.lean) gives an explicit obstruction to deducing the binary equation from reciprocal dyads with no Hermitian constraint. [StarRational](Sic4/StarRational.lean) eliminates the fixed square root. The three universal statements in [Targets.lean](Targets.lean) are equivalent to unrestricted uniqueness. See the [proof and equations](../proofs/one-mark.md).

## A scalar criterion for all SICs

[LinkRecognize](Sic4/LinkRecognize.lean) obtains a positive quartet from the real parts along three edges. [LinkKernel](Sic4/LinkKernel.lean) gives an equivalent linear system on the edges. [LinkWalsh](Sic4/LinkWalsh.lean) computes the reference cubic moments using integer arithmetic checked by the kernel. [LinkScore](Sic4/LinkScore.lean) proves that the nonnegative polynomial in the [edge criterion](../proofs/edge-energy.md) vanishes exactly on the standard class. In [Targets.lean](Targets.lean), `unrestricted_iff_energy` proves that uniqueness for arbitrary distinct equiangular lines is equivalent to the universal upper bound `∀ S : SIC, Link.energy S ≤ 0`.

## Shorter witnesses

[FlowPairing](Sic4/FlowPairing.lean) proves independence of Laurent characters under a triangular vanishing condition. [FlowDiamond](Sic4/FlowDiamond.lean) treats the integer exponents and [FlowCaps](Sic4/FlowCaps.lean) derives lengths 598, 653 and 631 under the three sets of bounds. [FlowCut](Sic4/FlowCut.lean) uses these to shorten the test to lengths 7 through 653. The construction of the three profiles is a [written argument](../proofs/moment-width.md). The target `of_short_flows` explicitly assumes four-column independence, the short identities, this profile argument and cancellation of the longer moments. The [degree-eighteen certificate](../checks/check_flow18.py) is checked outside Lean.

## A finite test using six labels

[FlowTable](Sic4/FlowTable.lean) keeps both orientations of each ordered injection. [FlowWidth](Sic4/FlowWidth.lean) gives a bound on the shortest word, and [FlowWitness](Sic4/FlowWitness.lean) applies it to a missing conjugate table. [FlowMoment](Sic4/FlowMoment.lean) proves that, under four-column independence, reality of the finite list of ordinary complex moments is equivalent to standardness.

[FlowLocal](Sic4/FlowLocal.lean) proves the elementary Gram identities. The [weighted determinant certificate](../checks/check_flow16.py), graph enumeration and passage to the short injective sums are outside Lean. [FlowRange](Sic4/FlowRange.lean) takes the short identities as an explicit hypothesis. In [Targets.lean](Targets.lean), `of_flows` still requires four-column independence and both ranges of cancellation identities. The main classification supplies an antiunitary symmetry, which gives cancellation at all lengths by permuting the summation indices. See the [proof](../proofs/oriented-moments.md).

## Recognition from five rays

[FiveJet](Sic4/FiveJet.lean) gives one linear form for the derivatives of a common mixed cubic. [FiveCompare](Sic4/FiveCompare.lean) excludes a second configuration with exactly five or six common rays under an eight-pencil certificate. [FiveSurjectionProof](Sic4/FiveSurjectionProof.lean) obtains these pencils from a linear map. [FiveRecognition](Sic4/FiveRecognition.lean) proves the six-entry test.

The implication `of_five` in [Targets.lean](Targets.lean) requires `FourIndependent` and `FiveWitnesses`. The latter asks for a passing set with one simultaneous conjugate match in each input. The [worked minor](../proofs/five-recognition.md#a-reproducible-minor) is an external check of the rank condition for one reference set.

## Recognition from a sextuple

[SevenCommon](Sic4/SevenCommon.lean) identifies two configurations with seven common rays. [SixCompare](Sic4/SixCompare.lean) compares the exterior determinants at six common rays. [SixDetermine](Sic4/SixDetermine.lean) explains how to select a determining set. [SixTen](Sic4/SixTen.lean) tests ten entries for a single injection of this set. See the [proof](../proofs/six-recognition.md).

The final implication `of_six` in [Targets.lean](Targets.lean) takes `FourIndependent` and `SixConjugates` as hypotheses. The first is a statement about all four-column minors of physical inputs. The second requires a common conjugating match for each marked sextuple. Both inputs are explicit in the formal reduction to the original angle problem.

## Global finiteness

The [theorem](Sic4/GlobalFiniteness.lean) gives finiteness of the normalized complex chart and algebraicity of its entries. The last statement starts with sixteen unit representatives of distinct equiangular lines, with an unspecified common squared overlap. It gives a finite set of labelled unitary representatives.

The [proof](../proofs/finiteness-status.md) uses a valuation ring to construct a [strict leading witness](Sic4/PoleWitness.lean). [PoleRankFour](Sic4/PoleRankFour.lean) and [PoleQuadrangle](Sic4/PoleQuadrangle.lean) give rank four and both critical cycles. [PoleStability](Sic4/PoleStability.lean) controls deletion of proportional rows and columns. [DyadDecomposition](Sic4/DyadDecomposition.lean) supplies the factor bound for the selected parts. [DyadMixed](Sic4/DyadMixed.lean) forces a mixed part and [MixedExclusion](Sic4/MixedExclusion.lean) rules it out. The proof uses no external arithmetic files.

## At two

[DyadicFirst](Sic4/DyadicFirst.lean) proves independence of the shifted reciprocal factors and vanishing of the first alternating quotient. [DyadicPair](Sic4/DyadicPair.lean) proves the reverse product identity and the final contradiction for the second quotient. The [unramified dyadic obstruction](../proofs/dyadic.md) also uses the lift, line and finite linear-section arguments in the notes. These steps remain outside Lean.

### Pole heights

The [cycle-mean bound](../proofs/dyadic-slopes.md) and [order-three bound](../proofs/dyadic-third-order.md) have written proofs. Two of their local obstructions are proved in Lean from the undivided contact data.

* [half_excluded](Sic4/DyadicHalf.lean) starts with [HalfData](Sic4/DyadicHalfData.lean). It gives the contradiction on ten selected labels, including the [integral factorization](Sic4/DyadicDivide.lean), [pivot](Sic4/DyadicHalfPivot.lean), [interpolation](Sic4/DyadicHalfEval.lean), [nonzero sum](Sic4/DyadicCorner.lean) and [zero sum](Sic4/DyadicBalance.lean).
* [seven_excluded](Sic4/DyadicSeven.lean) starts with [SevenData](Sic4/DyadicSevenData.lean) and allows unequal pole orders. The [triangle version](Sic4/DyadicTriangle.lean) specializes to order two and includes dephasing.
* [The chord lemmas](Sic4/DyadicChord.lean) and [profile implication](Sic4/DyadicProfile.lean) combine in [order_three_from_geometry](Targets.lean). The cycle bound and the geometric condition `QuartetProfiles` are explicit inputs to this implication. Extracting the required profiles from the sixteen labels is part of the written proof.

| File | Lean checks | Additional steps in the written proof |
| --- | --- | --- |
| [DyadicBinary](Sic4/DyadicBinary.lean) and [DyadicQuartet](Sic4/DyadicQuartet.lean) | For a seven-by-seven matrix over a domain reducing modulo two, a factorization through three coordinates and the divided reciprocal identities imply the binary row sum. Also the total of the three-by-three second quotient is six modulo four. | For the half-slope application, derive the ten undivided contacts from the critical classes. |
| [Two unit residues](Sic4/DyadicTwoEdge.lean) | Derive the edge moments from the rank bound and determine both multiplicities and logarithmic second elementary sums. | Within each part the values must agree modulo two. This follows from the residues when two generates the maximal ideal. |
| [Incident edges](Sic4/DyadicIncident.lean) and [components](Sic4/DyadicBinaryGraph.lean) | Two consecutive binary edges have the same partition. The third edge has constant residue. Every nontrivial binary component at an unramified place is complete bipartite on at most eight labels. | The graph may have isolated vertices. The [written proof](../proofs/dyadic-incidence.md) distinguishes the hypotheses on ramification. |
| [Five-vertex bound](Sic4/DyadicBinarySize.lean) | At a pole through the mark, [six vertices force a contradiction](Sic4/DyadicFive.lean). Over an unramified dyadic valuation ring [the same exclusion](Sic4/DyadicNoSix.lean) holds without a pole hypothesis. | The [proof](../proofs/dyadic-five.md) uses comparability of divisibility in the second argument. |
| [Three residues](Sic4/DyadicEdge.lean) | Force the product in the divided three-residue equations and exclude three distinct coordinates under additivity. | Derive the three-residue equations from the original entries and prove the required additivity. |
| [DyadicHeight](Sic4/DyadicHeight.lean) | Deduce divisibility by eight for a retained list of terms and exclude incompatible ratios in the Smith argument. | Control the valuations of omitted terms and perform the pivot reductions. |
| [DyadicGauge](Sic4/DyadicGauge.lean) | Classify the exterior triangle weights at height two. For a missing AB side, derive the normalized forward weights and all entries after column scaling. | Derive the weight hypotheses from the strict gauge and exclude the resulting rank and profile patterns. |

## Reduction at three

The [seven-label square tests](../proofs/seven-squared.md) use an external integer calculation in finite fields. Their enumeration and completion checks are separate from the following formal results.

[Integrality](Sic4/TernaryIntegral.lean) covers arbitrary valuation rings of residue characteristic three. [TernaryRaw](Sic4/TernaryRaw.lean) accepts the equivalent matrix convention with diagonal $q$, $q^2=5$, and opposite products one. [TernaryPhysical](Sic4/TernaryPhysical.lean) identifies the reduced oriented phases in both normalizations. [TernaryUniversal](Sic4/TernaryUniversal.lean) gives one Frobenius period across all fields and [TernaryDescent](Sic4/TernaryDescent.lean) puts every physical array at a fixed place into a common finite subfield. See the [proof](../proofs/reduction-at-three.md) for the exceptional sizes in the counting argument.

[SevenMark](Sic4/SevenMark.lean) proves the symmetric trace implications in the [seven-label test](../proofs/seven-label-test.md). The principal-block enumeration and the uniqueness argument for completing the remaining nine dyads are outside Lean.

## What the audit checks

The build checks proofs and treats warnings as errors. The separate audit checks the types of selected statements and traverses the dependencies of all declarations in the imported Sic4 modules, including private proofs and generated helpers. The named checks share a visited set. The all-module pass starts from a fresh set. The log reports both unions of dependencies. Use [CheckStep.ps1](CheckStep.ps1) for the precise axioms of a particular theorem. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. An unfinished proof using `sorryAx` would fail this check.

The [snapshot log](VERIFIED.txt) records strict incremental checking of the source modules, the original classification, the aggregate import and the full audit. It counts 70,849 declarations in 2,829 modules. That count includes definitions and generated declarations. The [machine-readable catalogue](formalization.json) identifies selected results and any additional hypotheses. A successful build of a conditional statement leaves its hypotheses to be established in each application.

[SquareReference](Sic4/SquareReference.lean) recovers the labelled reference array from one marked square table. For arbitrary inputs [FaceFive](Sic4/FaceFive.lean) proves the [homogeneous five-set theorem](../proofs/homogeneous-five.md), using the overlap bound in [SkewUnique](Sic4/SkewUnique.lean). [FaceReduction](Sic4/FaceReduction.lean) proves the alternative without additional hypotheses. The final recovery, field and symmetry statements in that file take `NoFiveObstruction` as a hypothesis. The [written proof](../proofs/square-rigidity.md) discharges it with the [local sign arguments](../proofs/signed-anchors.md) and a [finite graph check](../checks/signed_five.py) outside Lean.

[FlipRigidity](Sic4/FlipRigidity.lean) and [OneEdge](Sic4/OneEdge.lean) give [labelled recovery](../proofs/one-edge.md) from the marked squares and any prescribed incident list. The argument uses [polarization](Sic4/FlipPolar.lean), [counting](Sic4/FlipCount.lean) and a [strict energy bound](Sic4/FlipStrict.lean). The four columns in the [quartet step](Sic4/FlipQuartet.lean) are proved to span for that particular support.

[FlipQuadratic](Sic4/FlipQuadratic.lean) proves the relative degree bound of two. [FlipStandard](Sic4/FlipStandard.lean) shows that the reference class has degree one. In the case of degree two, [FlipFiber](Sic4/FlipFiber.lean) gives uniqueness of a second labelled class and [FlipMate](Sic4/FlipMate.lean) realizes it. See [the field and fibre proofs](../proofs/square-fields.md).

The [edge product theorem](Sic4/EdgePhaseProducts.lean) gives the sixteenth powers of the triangle phases. [FlipPower](Sic4/FlipPower.lean) and [FlipCyclic](Sic4/FlipCyclic.lean) give the cyclic extension over any field containing all directed edge products and sixteenth roots of unity. A single good edge suffices for descent.

[TernaryLocal](Sic4/TernaryLocal.lean) retains the divisor bounds and imposes zero coordinates on all proper marked subsets of a [minimal support](../proofs/minimal-support.md). Its finite criterion still requires a proof of vanishing.

The [reference lifting proof](../proofs/reference-lifts.md) is in Lean, including the [packed inverses](Sic4/TernaryCertData.lean) and the [identification of the coefficients](Sic4/TernaryCertChart.lean). These calculations run in the Lean kernel. The [counting gap](Sic4/TernaryGap.lean) applies to complex matrices. The [finite test](Sic4/TernaryWindow.lean) requires vanishing on a collection of target words. At the smallest cutoff an [explicit functional](Sic4/TernaryWindowGap.lean) violates this premise even with the minimal support conditions. The [short rerooting equations](Sic4/TernaryShortMoves.lean) rule out this functional. Vanishing for all remaining targets is open. See the [proof](../proofs/window-gap.md). The [divisor argument](Sic4/TernaryDivisors.lean) and [exponent count](Sic4/TernaryConcentration.lean) reduce the maximum target degree to 2,661, with at most 45 different letters. See [odd moments](../proofs/odd-moments.md#counting-divisors).

In characteristic three, [MarkedLevel](Sic4/MarkedLevel.lean) gives the weighted level sum, and [EndpointDescent](Sic4/EndpointDescent.lean) proves the cubic substitution and its nonvanishing conditions. [FiberMeans](Sic4/FiberMeans.lean) handles the weighted diagonal step. [EndpointPencil](Sic4/EndpointPencil.lean) and [OuterSwitch](Sic4/OuterSwitch.lean) check the block determinant and local algebra of reconstruction. The [thirteen-pair theorem](../proofs/twelve-exclusion.md) uses the weighted diagonal step and the earlier [eleven-pair exclusion](../proofs/eleven-exclusion.md). Its remaining moment arguments and [arithmetic checks](../checks/README.md#eleven-endpoint-pairs) are outside Lean.

[FrobeniusDefect](Sic4/FrobeniusDefect.lean) proves local algebra for [rank-two descent](../proofs/single-defect.md) and the two-moment recovery used for [marked differences](../proofs/marked-defects.md). The geometric reductions and finite graph elimination are given in the English proofs and arithmetic checks.

[RankFourPower](Sic4/RankFourPower.lean) gives two scalar implications in the line bound, Sylvester’s inequality, and the final tensor rank contradiction in the [gap theorem](../proofs/tensor-gap.md). The lower bounds of eleven on the two ranks are hypotheses of the Lean theorem.

[DoubleReduction](Sic4/DoubleReduction.lean) covers the reciprocal-quartic identities, the weighted norm of the mean at a doubled level, exceptional pairs and the final two Bézout certificates. The [seven-product proof](../proofs/seven-products.md) also uses written geometry and exact checks outside Lean.

[FiveDoubles](Sic4/FiveDoubles.lean) proves the collision from four signed power sums. [EdgeField](Sic4/EdgeField.lean) covers the rank transfer, two quadratic implications and the reduction of a squared real trace. [TriangleCount](Sic4/TriangleCount.lean) gives the bounds 211 and 56 from the local incidence inequalities. The [edge theorem](../proofs/edge-field.md) also uses the written geometric arguments, the [quartet certificates](../proofs/rational-quartet.md) and finite tables outside Lean.

[TwoAnchor](Sic4/TwoAnchor.lean) covers the skew-square equation, two graph identities, the common-slot argument, a moment obstruction and the Frobenius sign. [EdgeLevels](Sic4/EdgeLevels.lean) checks the Bézout identity and its application in the [five-level exclusion](../proofs/edge-levels.md). [TriangleRank](Sic4/TriangleRank.lean) proves two algebraic implications in the [triangle rank argument](../proofs/triangle-rank.md). The geometric reductions, interpolation and tensor contractions remain in the written proofs.
