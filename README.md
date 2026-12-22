# Uniqueness of the complex SIC in dimension four

**Xuan Li**

How many ways can sixteen distinct complex lines in $\mathbb C^4$ meet at a common angle? Up to a unitary transformation there is exactly one. Such a set of lines is called a symmetric informationally complete configuration (SIC).

[Three-page overview](overview.pdf) · [Proof](proofs/unrestricted.md) · [Lean theorem](lean/FullClassification.lean#L32) · [Build and audit](lean/README.md)

## The theorem

Let $v_0,\ldots,v_{15}$ be unit vectors on distinct lines in $\mathbb C^4$. Suppose $|\langle v_i,v_j\rangle|^2=c$ whenever $i\ne j$. Write $w_0,\ldots,w_{15}$ for the [reference vectors](lean/Sic4/Example.lean). Then

$$
c=\frac15,\qquad Uv_i=z_i w_{\sigma(i)}\quad (0\le i<16)
$$

for a single unitary matrix $U$, a permutation $\sigma$ and complex scalars $|z_i|=1$.

The reference coordinates appear in [Bengtsson, *From SICs and MUBs to Eddington*, equations (32)–(33)](https://arxiv.org/abs/1103.2030). The theorem assumes no symmetry of the input. Each operator $W$ of the [reference Weyl–Heisenberg action](lean/Sic4/ExampleWeyl.lean#L166) acts on the given lines by $U^\dagger WU$. These operators act transitively.

## How the proof works

The angle determines the magnitudes of the inner products. To recover their phases, fix three labels and consider products around oriented triangles. Each triangle product is unchanged when the individual vectors are rephased.

1. **Compare sums over triples.** Directed graphs encode products of inner products. Summing over the 3,360 ordered triples gives twelve real Gram matrices. The [graph identities and rational elimination](proofs/graph-replay.md) express their differences from the reference matrices in terms of the same 539 real parameters.
2. **Use positivity.** Restricting to directions in the reference kernels makes all twelve differences positive semidefinite. The [637 diagonal measurements](proofs/diagonal-certificate.md) force every parameter to vanish.
3. **Recover individual triangles.** Equality of the Gram matrices constrains each triple separately. The [transfer argument](proofs/unrestricted.md#4-going-once-around-a-triangle) and an [edge identity](proofs/edge-energy.md) yield four lines whose pairwise inner products can all be made positive. This [quartet determines the configuration](lean/Sic4/ThirdClassification.lean).

## Verification

The final Lean theorem is `Sic4.Working.sixteen_lines`. With Git, elan, curl, tar and Python 3.9 or later available, run the following from the repository root in a POSIX shell. The [clean Linux build](lean/REPRODUCTION.md) took about 27 hours on four cores, including interruptions.

```sh
cd lean
export LEAN_NUM_THREADS=1
lake exe cache get
lake env python3 -B verify_lean.py --jobs 4
```

The [driver](lean/verify_lean.py) calls Lean directly to avoid generating C for very large integer literals. The [verification guide](lean/README.md) includes PowerShell instructions and the standard Lake commands. The [audit](lean/Audit.lean) checks the statement and allows only `propext`, `Classical.choice` and `Quot.sound`. The [Windows audit record](lean/VERIFIED.txt) lists the named checks.

From the repository root, `python -B verify.py` checks the file manifest, local documentation links, module list and theorem index. The [optional arithmetic programs](checks/README.md) cover a second separation argument and related results. The Lean classification can be built without them.

## Further results

The [index](CONTENTS.md) links individual theorems to their source and lists the [English proofs](CONTENTS.md#english-proofs). Separate arguments treat [recognition by symmetry](proofs/recognition.md), [reconstruction from equilibrium equations](proofs/reconstruction.md) and [finiteness for reciprocal matrices](proofs/finiteness-status.md). The index records the hypotheses of these results, including questions about matrices over finite fields.

## Citation and licenses

Xuan Li, *Uniqueness of the complex SIC in dimension four*, [software and proofs](https://github.com/motives3/sic4-lean). Please include the Git revision you used. [Citation metadata](CITATION.cff) · [License scope](LICENSE.md)

The Lean sources, verification code and certificate data use the [MIT License](LICENSES/MIT.txt). The written proofs, documentation and overview use [CC BY 4.0](LICENSES/CC-BY-4.0.txt).

## Acknowledgments

I used OpenAI Codex throughout the project to explore proof strategies, develop the graph reduction and separation arguments, generate certificates, write and debug the Lean proofs and verification programs, and draft and revise the English exposition. I take responsibility for the statements, proofs and accompanying materials.
