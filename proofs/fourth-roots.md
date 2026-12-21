# Fourth-root rectangles of rank four

Let $\mu_4=\{1,i,-1,-i\}$. A rectangle here is a complex matrix with entries in $\mu_4$, rank four and every four-by-four minor nonzero.

**Proposition.** There is no $5\times9$ or $7\times8$ rectangle. There are $5\times8$ and $6\times8$ rectangles. In particular, if both sides have at least five labels and their sizes sum to sixteen, no such rectangle exists.

To see the last statement, orient the shorter side as rows. For five, six or seven rows and at least nine columns use the $5\times9$ exclusion. For eight rows and eight columns use the $7\times8$ exclusion. Every submatrix on at least four rows and columns still has rank four by the minor hypothesis. A rectangular block of a four-dimensional Gram array meets this hypothesis whenever both sides are full spark, since each corresponding four-by-four matrix is the product of two invertible matrices. This last application presupposes full spark on both sides.

## 1. Reduction without losing any solutions

Take $p=65537$ and reduce Gaussian integers by the homomorphism to $\mathbb F_p$ sending $i$ to $256$. Indeed $256^2=-1\bmod p$. The generator test in [rectangles.py](../checks/fourth-roots/rectangles.py) verifies that the powers of $3$ visit all $65536$ nonzero elements and return to one. In particular every nonzero residue has an inverse. The four images of $\mu_4$ are distinct and form a subgroup $H$.

Each four-by-four determinant is a Gaussian integer $D$ with $|D|^2\le4^4=256$ by Hadamard's inequality. If its image vanishes then $D\bar D$ maps to zero as well, so $p$ divides $|D|^2$. Therefore all nonzero four-by-four minors stay nonzero. The five-by-five minors remain zero under reduction. Thus the image has rank four with all four-by-four minors nonzero. This is the only implication required for the exclusion.

In fact every matrix with entries in $H$ has a unique entrywise lift to $\mu_4$. If the reduced matrix has rank four, each lifted five-by-five determinant has norm at most $5^5=3125<p$, so it vanishes by the same argument. Even without this converse an upper bound on the number of extra rows over the finite field suffices. Distinct rows normalized at the same column have distinct reductions.

## 2. A finite list of five-coordinate hyperplanes

Consider any five rows and four columns. Multiply rows and columns by elements of $H$ to make the first row and first column one. Other rows now come from the list of 64 points $(1,x,y,z)$ with $x,y,z\in H$. No two can coincide, since four rows including them would be dependent. Up to permutation of the last four rows there are $\binom{63}4=595665$ seeds.

Let $c_j$ be $(-1)^j$ times the determinant obtained by deleting row $j$, with rows numbered from zero. Discard a seed if any $c_j=0$. The signed minors give the unique row relation up to a nonzero factor. Every column $w$ of the larger five-row rectangle satisfies

$$
\sum_{j=0}^4 c_j w_j=0,
$$

since the first four columns span. The dephasing of a seed extends to the larger matrix by applying the same row operations and column multiplications. Permuting these five rows or multiplying them independently by elements of $H$ preserves possible extensions. Multiplying the relation by a common nonzero scalar also preserves its hyperplane.

As $H$ is the unique subgroup of order four, the discrete logarithms of $c_j$ to the base $3$ modulo $16384$ classify the five coefficients up to independent factors in $H$. A common scalar translates these five residues by one amount. The sorted multiset of five points on the cyclic group is classified up to translation by its five cyclic gaps up to cyclic shift, including zero gaps for repetitions. Indeed a gap sequence recovers the multiset by choosing one starting residue and taking partial sums. The function `key` uses the lexicographically least cyclic shift. No identification by complex conjugation is needed.

There are 358770 admissible seeds and 489 different keys. Retain one coefficient vector for each. The representative need not identify the original seed's four distinguished columns. The next step examines the entire section of the respective hyperplane.

## 3. Columns and the ninth-column exclusion

Fix a key representative and put $f_j=-c_j/c_4$ for $0\le j<4$. Normalize each column independently to make its first coordinate one. The complete candidate list of first-four-coordinate columns is

$$
\mathcal V_f=\{v=(1,x,y,z)^{\mathsf T}: x,y,z\in H,\ f v\in H\}.
$$

The last coordinate is necessarily $f v$. The projection onto the first four positions is an isomorphism on this hyperplane. Projection onto any four positions is an isomorphism as well, since all $c_j$ are nonzero. Thus the minor condition on the five-row block amounts exactly to independence of every four selected members of $\mathcal V_f$. Repeated normalized columns are impossible.

| Section size | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 | 13 | 14 | 16 | 18 | 24 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Keys | 285 | 100 | 45 | 22 | 13 | 5 | 8 | 5 | 2 | 1 | 1 | 1 | 1 |

The function `arcs` lists increasing eight-subsets. At a prefix of size $d$ its remaining list contains exactly the larger candidates that form an independent quartet with every three selected columns. When appending $v$, it keeps $u$ only when $\det(a,b,v,u)\ne0$ for every previously selected pair $a,b$. This checks precisely the new triples. A branch with fewer than eight available columns including the prefix is skipped. At size eight the remaining list gives all possible larger ninth columns. Any nine-set would be detected at the prefix of its eight least columns.

There are exactly twelve eight-subsets across the representatives. Each has an empty remaining list. This rules out $5\times9$.

## 4. Extra rows and the seven-row exclusion

Let $v_0,\ldots,v_7$ be such an eight-subset, and use the first four rows as basis rows. The fifth row has coefficient vector $f$. An additional row has coefficient vector $r$ and entries $r v_j$. Multiplication of this row by an element of $H$ makes its value at $v_0$ equal one. It is determined by the four values

$$
(r v_0,r v_1,r v_2,r v_3)^{\mathsf T}=(1,x,y,z)^{\mathsf T},\qquad x,y,z\in H.
$$

The function `extensions` solves the invertible four-by-four system for every one of the 64 right sides. It retains $r$ exactly when

* each coordinate $r_i$ is nonzero,
* $r_i f_j-r_j f_i\ne0$ for all $i<j$,
* the values $r v_4,\ldots,r v_7$ are in $H$.

The first two conditions check independence with three basis rows, or with the fifth row and two basis rows, by expansion along the standard basis vectors. They are necessary in every seven-row rectangle.

Each of the twelve eight-subsets permits exactly one additional normalized row. Two further rows in a putative seven-row rectangle must both occur on that list and must be distinct, since proportional rows violate the minor condition. This rules out $7\times8$.

## 5. A witness for the two possible sizes

Replace each digit $e$ below by $i^e$. The full matrix gives a $6\times8$ rectangle, and the first five rows give a $5\times8$ rectangle.

~~~text
00000000
21333202
12130122
00112233
33322021
02123323
~~~

The independent check [witness.py](../checks/fourth-roots/witness.py) evaluates determinants directly by signed permutations with integer real and imaginary parts. All 336 fifth-order minors vanish, and the 1050 fourth-order determinants have the following squared norms.

| Squared norm | 8 | 16 | 32 | 40 | 64 | 80 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Count | 504 | 270 | 60 | 168 | 6 | 42 |

Each deletion of one column still has rank four in characteristic three and at both places over five. There are 525 nonzero fourth-order minors after each deletion in characteristic three and at least 465 and 480 for $i\mapsto2$ and $i\mapsto3$ modulo five, respectively. This rectangle alone does not exhibit a SIC completion.

## 6. Reproduction

Run Python 3.9 or later with assertions enabled from the repository root.

~~~sh
python -B checks/fourth-roots/rectangles.py
python -B checks/fourth-roots/witness.py
~~~

Both scripts use the standard library. The decisive frequency table in the first script has one entry, the pair $(0,1)$ occurring twelve times. Its components count larger ninth columns and normalized additional rows.
