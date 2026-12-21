# Exact arithmetic checks

The [Lean build](../lean/README.md) runs separately. These programs check arithmetic used in the English proofs. They use integer graph counts, finite fields and polynomial arithmetic. Run from the repository root with assertions enabled.

## Three-anchor certificate

The [Gram lemma](../proofs/anchor-certificate.md) and [transfer argument](../proofs/unrestricted.md) use the files in [anchors](anchors/separation.py). Run the verifier in integer mode with Python 3.12, NumPy 1.26.4, gmpy2 2.2.1 and a C++17 compiler. Run the following commands from the repository root.

```sh
python -m pip install numpy==1.26.4 gmpy2==2.2.1
python -B checks/anchors/separation.py --integer
```

The program compiles the graph reducer in a temporary directory, reconstructs the determinant equations, checks the reference table and tests the separation inequalities. Use a developer command prompt for MSVC or put a C++17 compiler on PATH. The environment variable `CXX` can specify the compiler. This step may take several minutes. Omitting `--integer` enables a faster optional mode using binary64 for small integer dot products.

* [rank_rows.bin](anchors/rank_rows.bin) is a zlib-compressed ASCII graph dictionary and list of signed minor expansions specified by their base graph and five row and column indices. [reduce_graphs.py](anchors/reduce_graphs.py) and [reduce_graphs.cpp](anchors/reduce_graphs.cpp) reconstruct all coefficients.
* [triangle_flags.py](anchors/triangle_flags.py) constructs and glues the diagrams. [reference.py](anchors/reference.py) computes the reference values and the three common-row ranks. [reference_rank.py](anchors/reference_rank.py) verifies the real rank upper bounds.
* [witness.npz](anchors/witness.npz) contains signed 64-bit integer arrays. The parameter matrix has numerator `hi * 2^48 + lo` and denominator $2^{96}$. For block $j$, keys with prefix `b{j}` give the selected rows and columns (`i,c`), powers of two (`d`), and the numerators of $X$ and $Y$ (`x,y`) at denominators $2^{42}$ and $2^{40}$. [separation.py](anchors/separation.py) checks their validity and the rounding bounds described in the proof.

The last two integer numerators are 28432635974516965757 and 279085851. A successful run ends with `The separation and transfer checks passed.` The supplied inputs contain no saved elimination results or optimization state.

## Diagonal measurements

To check the proposed rows for the [diagonal argument](../proofs/diagonal-certificate.md), use Python 3.10 or later with gmpy2. From the repository root run

```sh
python -B checks/anchors/diagonal.py
```

[The checker](anchors/diagonal.py) reads the packed coefficients, selectors, kernel and parameter data from the Lean sources. It verifies all 343,343 comparisons against the stored measurements using integer arithmetic. The graph reduction is common to both certificates. The Lean checks of the column norms and the product with the left inverse are documented in the [verification guide](../lean/README.md).

## Five-ray test

Run `python -I -B checks/five_jet.py` to verify the [reference minor](../proofs/five-recognition.md#a-reproducible-minor) modulo 29.

## Oriented graph sums

From the repository root, run these standard-library checks in order.

```sh
python -I -B checks/check_flow16.py
python -I -B checks/check_flow18.py
python -I -B checks/seven_flows.py
```

The [first certificate](flow16.txt) proves reality through degree sixteen and excess six. The [second](flow18.txt) uses those identities to reach degree eighteen. The last check enumerates the [six reversal pairs](../proofs/oriented-moments.md#the-first-remaining-length) at word length seven before applying the second certificate. This leaves [five pairs of degree nineteen](../proofs/moment-width.md#degree-eighteen).

## Fourth-root rectangles

The [rectangle proof](../proofs/fourth-roots.md#6-reproduction) uses [an enumeration](fourth-roots/rectangles.py) for the upper bounds and [a direct determinant check](fourth-roots/witness.py) for the example. Both need only the Python standard library.

## Squared triangle products at seven labels

The [seven-label tests](../proofs/seven-squared.md#6-verification) use C++17 and Python 3.9 or later with the standard library. The [verification script](seven-squared/verify.py) can regenerate the 5,871 records and check the complementary nine-dimensional spaces, or check the stored records alone.

## Python

Use Python 3.12 with NumPy and SymPy. To install the versions used here, run

```sh
python -m pip install numpy==1.26.4 sympy==1.13.3
```

The following checks need no network access or external data after installation.

| Command | What it checks |
| --- | --- |
| `python -B checks/signed_five.py` | [Positive five-set](../proofs/square-rigidity.md). Checks 98 profiles, 70,479 nodes and the two leaf counts. Python 3.10 or later, standard library only. |
| `python -B checks/edge_field.py` | [Rational edge](../proofs/edge-field.md). Six triple-level choices, their factorizations, and both singleton minors. |
| `python -B checks/triangle_counts.py` | [Triangle counts](../proofs/edge-field.md#5-counting-triangles-over-the-nine-element-field). Each reference array has 112 rational triples and 21 through each label. |
| `python -B checks/six_levels.py` | [Six edge levels](../proofs/six-levels.md). The eight exceptional ordered pairs form one orbit. The two polynomial differences in the remaining level have gcd one. |
| `python -B checks/two_anchor.py` | [Two anchors](../proofs/two-anchor-recovery.md), [edge spectra](../proofs/edge-levels.md) and [triangle ranks](../proofs/triangle-rank.md). On each reference array, 96 edges have eleven distinct values and 24 have nine. The two triangle matrices together have rank thirty. |
| `python -B checks/reconstruction.py` | [Reconstruction](../proofs/reconstruction.md) from three stresses on the reference array. The alternating space has dimension five and the contraction has rank nine. |
| `python -B checks/stresses.py` | [The moment derivative and obstruction](../proofs/stresses.md) at two Frobenius-related choices. The derivative has rank 97 and the dual has dimension three. |
| `python -B checks/fourfold.py` | Polynomial coefficients in the [multiplicity proof](../proofs/endpoint-multiplicities.md), including the exceptional coefficient and the sign in the mixed square test. |
| `python -B checks/endpoint_count.py` | The [support bound](../proofs/endpoint-count.md), including the ninth-degree remainder and the eleven-pair boundary. |
| `python -B checks/eleven_poles.py` | The normal form and the two pole equations for [eleven pairs](../proofs/eleven-pairs.md). |
| `python -B checks/eleven_surface.py` | The parameter substitution and outer-coordinate equations used in the dimension bound. |
| `python -B checks/local_equilibrium.py` | Linear and cubic equations for the four-neighbor cases of the [ternary equilibrium proof](../proofs/ternary-equilibria.md). |

[Field arithmetic](field81.py) is shared by the matrix checks. It builds the field of 81 elements as two quadratic extensions and computes kernels by elimination. The sixteen reference columns are from [equation (32) of arXiv:1103.2030](https://arxiv.org/abs/1103.2030).

## Parallel levels at a regular mark

The [projection theorem](../proofs/parallel-levels.md) has six checks. The first five use SymPy. The last uses python-flint for polynomials in two variables over the field of three elements. Install it separately with `python -m pip install python-flint==0.9.0`.

| Command | What it checks |
| --- | --- |
| `python -B checks/proportion_zero.py` | [Zero fourth moments](../proofs/parallel-zero.md). The last two triples admit no further label on the zero level. |
| `python -B checks/proportion_triple.py` | [Normalization](../proofs/parallel-levels.md). Cubic contractions after the shears and the directed entries on the triple. |
| `python -B checks/proportion_unit.py` | [Unit parameter](../proofs/proportion_unit.md). The two labels above a common root violate reciprocity. |
| `python -B checks/proportion_singular.py` | [Singular anchors](../proofs/proportion_singular.md). Two polynomial combinations give incompatible identities. |
| `python -B checks/proportion_rank.py` | [Rank](../proofs/proportion_rank.md). Determinants and four exact residue-field contradictions. |
| `python -B checks/proportion_generic.py` | [Full rank](../proofs/proportion_generic.md). Two cubic systems, ten polynomial row identities and a resultant gcd of degree 1713. |

## Further marked and field calculations

The following checks use the Python packages above. The first three verify the listed identities in the written arguments. The last three use [arithmetic in the field of 81 elements](field81.py).

| Command | Scope |
| --- | --- |
| `python -B checks/twelve_pairs.py` | [Twelve-pair exclusion](../proofs/twelve-exclusion.md). Moment and polynomial identities for the simple and triple poles. |
| `python -B checks/mixed_nine.py` | [Nine pairs](../proofs/mixed-nine.md). Fiber differences, the mixed Jacobian and the multiplicity profiles. |
| `python -B checks/mixed_ten.py` | [Ten pairs](../proofs/mixed-ten.md). Nodal parametrization, residue coefficients and profiles. |
| `python -B checks/rational_rows.py` | [Three-row descent](../proofs/rational-rows.md). Both tables of projected pairs and the final diagonal sum test. |
| `python -B checks/power_rank.py` | [Power ranks](../proofs/power-descent.md). Entrywise 40th power on two reference arrays. |
| `python -B checks/single_defect.py` | [Rank-two descent](../proofs/single-defect.md). For 1,592 nonsquare and 80 opposite-ratio pivots, repeatedly deleting vertices of degree below six leaves the empty graph. |

## Seven distinct triangle products

For the [seven-product theorem](../proofs/seven-products.md) run the two earlier edge checks above, the quartet check below and these three checks. The first uses only the Python standard library. The other two use python-flint 0.9.0. Use a separate environment for python-flint if your SymPy installation requires a different version.

```sh
python -B checks/three_pairs.py
python -m pip install python-flint==0.9.0
python -B checks/singular_doubles.py
python -B checks/independent_doubles.py
```

[Three pairs](../proofs/three-pairs.md) give a constant pivot among 495 rows. [The singular case](../proofs/double-reduction.md) checks three families of characteristic polynomials. [Four independent half-differences](../proofs/independent-doubles.md) give two resultant bounds and fifteen parameter pairs. Six pairs violate a nonvanishing condition identically, and nine require a gcd check in one unrestricted variable.

## Seven-label field test

The [seven-label proof](../proofs/seven-label-test.md) uses [seven.cpp](seven.cpp) for coverage and [check_seven.py](check_seven.py) with NumPy and [field81.py](field81.py) for the remaining blocks. Enable assertions in both languages. From the repository root run

~~~sh
c++ -O3 -std=c++17 -fopenmp checks/seven.cpp -o /tmp/seven
python -B checks/check_seven.py /tmp/seven
~~~

On Windows, in a Visual Studio developer shell, use

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /openmp checks/seven.cpp
python -B checks/check_seven.py .\seven.exe
~~~

The two runs cover 8,061,269 split triangles and 11,258,609 inert triangles. Only 175 split blocks survive the linear filter. Independent matrix tests exclude 38 and the other 137 have unique reference completions. The counts are for pivot records. The optional log mode only rechecks the recorded counters and survivors.

## Eight-label field test

Use the [coverage argument](../proofs/eight-label-test.md) with both runs of the C++17 checker and the independent embedding check. From the repository root on a POSIX system with a compiler supporting OpenMP, run

~~~sh
c++ -O3 -std=c++17 -fopenmp checks/eight.cpp -o /tmp/eight
/tmp/eight split >/tmp/eight-split.txt
/tmp/eight inert >/tmp/eight-inert.txt
python -B checks/check_eight.py /tmp/eight-split.txt /tmp/eight-inert.txt
~~~

OpenMP is optional. For a Windows developer shell with MSVC, use

~~~powershell
cl /nologo /O2 /EHsc /std:c++17 /openmp checks/eight.cpp
.\eight.exe split | Out-File -Encoding ascii eight-split.txt
.\eight.exe inert | Out-File -Encoding ascii eight-inert.txt
python -B checks/check_eight.py eight-split.txt eight-inert.txt
~~~

The C++ runs cover 3,017 and 3,163 nonsingular pivot orbits. Keep assertions enabled. Both outputs must end with `truncated 0`. The Python check uses NumPy and [field81.py](field81.py) to match 112 surviving split blocks to reference arrays and verify the rank of the mixed minor columns. There are no surviving inert blocks. The two optional orbit indices in the C++ interface are for partial runs. The Python checker expects the complete outputs.

## An edge over the field of 81 elements

The [intersection test](../proofs/intersection-test.md) needs the first check below. The [rank-six exclusion](../proofs/odd-coefficients.md) uses the second. Both use the field tables in [field81.py](field81.py) and NumPy.

```sh
python -B checks/seven_pairs_81.py
python -B checks/chain_six.py
```

Among 38 products of distinct complementary pairs there is no seven-element subset with the four prescribed sums. In the rank-six case 2,143 profiles satisfy the moment and multiplicity tests. The outside-label condition leaves 288. All ten polynomial choices for each profile yield inconsistent linear systems, for 2,880 exclusions.

## Recognition from a rational quartet

The [proof and build instructions](../proofs/rational-quartet.md#coverage-and-verification) specify the C++17 verifier and the Python command for the two compressed certificates. This test needs a little-endian machine with assertions enabled in both languages. It verifies all 34 elimination systems over the nine-element field, including the dimension bounds used over its algebraic closure.

## Eleven endpoint pairs

The [twelve-pair bound](../proofs/eleven-exclusion.md) uses the normal form and the outer equations checked above. For the remaining calculation install `python-flint==0.9.0` and use a C++17 compiler. From the repository root on a POSIX system run

```sh
python -m pip install python-flint==0.9.0
build=$(mktemp -d)
c++ -std=c++17 -O2 -pthread checks/eleven_interpolate.cpp -o "$build/interpolate"
python -B checks/eleven_exclusion.py "$build/interpolate"
```

In a Visual Studio Developer PowerShell with the same Python package installed, run

```powershell
$build = New-Item -ItemType Directory -Path (Join-Path $env:TEMP ([guid]::NewGuid().ToString()))
cl /nologo /std:c++17 /EHsc /O2 /utf-8 "/Fo$build/interpolate.obj" "/Fe:$build/interpolate.exe" checks/eleven_interpolate.cpp
python -B checks/eleven_exclusion.py "$build/interpolate.exe"
```

The [driver](eleven_exclusion.py) derives the polynomials from the [outer equations](eleven_curve.py) and [two determinants](eleven_differences.py), compares the [coefficient calculation](eleven_differences_check.py), checks the [substitution](eleven_frobenius.py) and [exceptional locus](eleven_exceptional.py), and tests the [interpolation program](eleven_interpolate.cpp) on lower degrees before the two large resultants. It reads no saved search output. A successful run exits with status zero and reports a monic gcd of degree 16601 followed by the exclusion of all five remaining parameter values.

## Coverage of the signed graphs

The [ternary equilibrium proof](../proofs/ternary-equilibria.md) gives the full C++17 and Python commands for POSIX and Windows. The three C++ programs verify finite coverage by enumerating the signed graphs and applying the stated eliminations. The checks for seven and eight labels are [the trace identities](seven_trace_gcd.py) and [the final projection test](quadratic_projection.py).

For a short check of the final 60 cases use the supplied [list](mixed_graphs.txt). In a POSIX shell or Windows Command Prompt run

```sh
python -B checks/quadratic_projection.py < checks/mixed_graphs.txt
```

In PowerShell use

```powershell
Get-Content -LiteralPath checks/mixed_graphs.txt | python -B checks/quadratic_projection.py
```

The expected counts are 42 exclusions by symmetric products, 16 by the quartet test, and one representative of each of the two remaining patterns. The C++ stages are needed to verify that this list covers all earlier cases.
