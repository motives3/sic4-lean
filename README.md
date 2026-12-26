# Uniqueness of the complex SIC in dimension four

**Xuan Li** · [Read the paper (PDF, 21 pages)](paper/sic4.pdf) · [LaTeX source](paper/sic4.tex) · [Three-page overview](overview.pdf)

Do sixteen distinct equiangular lines in $\mathbb C^4$ necessarily have any symmetry? The angles alone force the lines to form a Weyl–Heisenberg orbit. Up to a unitary transformation there is exactly one such configuration. Its unit representatives form a maximal complex equiangular tight frame, and the associated projectors, divided by four, give a symmetric informationally complete measurement (SIC-POVM).

## The theorem

Let $v_0,\ldots,v_{15}$ be unit vectors on distinct lines in $\mathbb C^4$. Suppose $|\langle v_i,v_j\rangle|^2=c$ whenever $i\ne j$. Write $w_0,\ldots,w_{15}$ for the [reference vectors](lean/Sic4/Example.lean). Then

$$
c=\frac15,\qquad Uv_i=z_i w_{\sigma(i)}\quad (0\le i<16)
$$

for a single unitary matrix $U$, a permutation $\sigma$ and complex scalars $|z_i|=1$.

The reference coordinates appear in [Bengtsson, equations (32)–(33)](https://arxiv.org/abs/1103.2030). The [Lean theorem](lean/FullClassification.lean#L32) assumes no symmetry of the input. Conjugating each operator $W$ of the [reference action](lean/Sic4/ExampleWeyl.lean#L166) by $U$ gives the transitive action $U^\dagger WU$ on the given lines. Section 1 of the paper explains how this relates to the classification of covariant configurations and to the [regroupings of Zhu, Teo and Englert](https://arxiv.org/abs/1008.1138).

## The proof

The key is to find four lines whose six mutual inner products can all be made positive by choosing phases. Such a quartet admits two completions. A unitary swapping two of the four lines and fixing the other two exchanges them.

To find the quartet, the proof compares twelve Gram matrices built from products of overlaps on the 3,360 ordered triples of distinct labels. [Graph identities and rational elimination](proofs/graph-replay.md) express all twelve differences from the reference matrices in terms of **one vector of 539 real parameters**. Positivity on the reference kernels gives [637 diagonal measurements](proofs/diagonal-certificate.md) that force this vector to vanish.

Equality of the Gram matrices then recovers information about each triangle separately. [Multiplication around a triangle](proofs/unrestricted.md#4-going-once-around-a-triangle) transfers an edge identity from the reference configuration. An [edge of nonzero weight](proofs/edge-energy.md) leads to the quartet.

## Checking the result

The [guide to the paper](paper/README.md) connects the numbered statements to the proof files. Appendix B.4 follows one Gram entry through a five-by-five determinant.

| What to check | Where to start |
| --- | --- |
| The full classification and its axiom dependencies | [Lean build guide](lean/README.md) and [audit](lean/Audit.lean) |
| The 6,645 selected minors and the 637 diagonal measurements used in the paper | [Graph certificate](proofs/graph-replay.md) and [diagonal certificate](proofs/diagonal-certificate.md) |
| An alternative calculation with 11,158 independent relations and all 75,165 entries of the compressed matrices | [Python and C++ instructions](checks/README.md) and [proof](proofs/anchor-certificate.md) |

With Git, elan, curl, tar and Python 3.9 or later, start in the repository root in a POSIX shell.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake env python3 -B verify_lean.py --jobs 4
```

The [project's Linux build record](lean/REPRODUCTION.md) covers 2,830 modules and an audit of 70,849 local declarations. That run took about 27 hours on four cores, including interruptions. The [driver](lean/verify_lean.py) checks modules directly with Lean to avoid generating C for the large integer tables. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [Windows audit record](lean/VERIFIED.txt) for the named checks.

From the repository root, `python -B verify.py` checks the file manifest, local documentation links, module list and theorem index. For the mathematical checks, use the Lean build above.

The [results index](CONTENTS.md) also covers [recognition by symmetry](proofs/recognition.md), [reconstruction from equilibrium equations](proofs/reconstruction.md) and [finiteness for reciprocal matrices](proofs/finiteness-status.md).

## Citation and licenses

**Paper.** Xuan Li, [*Uniqueness of the complex SIC in dimension four*](paper/sic4.pdf), Zenodo preprint (2026). [DOI 10.5281/zenodo.25644914](https://doi.org/10.5281/zenodo.25644914).

**Lean proofs and certificate data.** Xuan Li, [version 1.0.0](https://github.com/motives3/sic4-lean/releases/tag/v1.0.0), Zenodo (2026). [DOI 10.5281/zenodo.25517547](https://doi.org/10.5281/zenodo.25517547).

The paper, its LaTeX source, the overview and the written proofs and guides use [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean sources, verification code and certificate data use the [MIT License](LICENSES/MIT.txt). See the [license terms by file](LICENSE.md) and [citation metadata](CITATION.cff).

## Acknowledgments

I used OpenAI Codex throughout the project to explore proof strategies, develop the graph reduction and separation arguments, generate certificates, write and debug the Lean proofs and verification programs, and draft and revise the English exposition. I take responsibility for the statements, proofs and accompanying materials.
