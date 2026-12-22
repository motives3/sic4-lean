# Clean build and axiom audit

On 22 December 2026 a clean Linux build verified [`Sic4.Working.sixteen_lines`](FullClassification.lean#L32) and the other declarations in this library. The result holds for arbitrary unit representatives of sixteen distinct equiangular complex lines in dimension four. The common squared overlap is a variable in the hypotheses. The conclusion fixes it at $1/5$ and gives a single unitary transformation, a permutation and the sixteen phases.

## What Lean checked

All 2,829 imports and the aggregate module [Sic4.lean](Sic4.lean) compiled successfully. The unmodified [Audit.lean](Audit.lean) checked 1,181 named declarations and audited axiom dependencies across 70,849 local declarations, including private and generated ones. The named checks matched the [earlier Windows run](VERIFIED.txt).

A separate file imported the finished library and printed the theorem type and its axioms.

```lean
import Sic4
#check @Sic4.Working.sixteen_lines
#print axioms Sic4.Working.sixteen_lines
```

The last command reported

```text
'Sic4.Working.sixteen_lines' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The full audit found the same three axioms across the library.

## Build procedure

The run started with an export of the source tree on x86-64 Linux, with four CPU cores and 16 GiB of memory. It used Lean 4.24.0 and the nine revisions in [lake-manifest.json](lake-manifest.json). After fetching the external dependency cache with `USE_FRO_CACHE=1 lake exe cache get`, the project contained no compiled modules.

Lake built 487 modules. Generating C for the largest integer tables dominated the build time, so the standard build stopped before finishing C generation. After checking Lake's completion records, options and output hashes, the remaining 2,343 modules were checked in dependency order with up to four concurrent processes. Each used the following command with the appropriate source root and output path.

```sh
lean -j1 -DautoImplicit=false -DwarningAsError=true --root="$root" -o "$output" "$source"
```

The build resumed four times after interruptions. Each restart checked the source tree, locked dependencies and the source and output hashes of completed modules. The audit ran against the assembled library with `lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean`. The elapsed time through acceptance was 26 hours 37 minutes 48 seconds, including interruptions. A final pass checked all 2,830 pairs of source and output hashes.

The [reproduction guide](README.md) provides a shorter way to run the check. Its [driver](verify_lean.py) uses the direct Lean command from the first module onward. The Linux run described here used a separate scheduler to resume the partial Lake build.

## Identifying the proof sources

The following commands, run from the repository root on Linux, verify the release files and recover the digest of the 2,836 entries used to compare the two source trees. These entries cover the Lean sources, Lake configuration and lock file, toolchain pin and PowerShell scripts.

```sh
sha256sum --check --quiet SHA256SUMS
grep -E '  lean/(.*\.(lean|toml|ps1)|lake-manifest\.json|lean-toolchain)$' SHA256SUMS | sha256sum
```

The input list uses bytewise path order, two spaces between each digest and path, and LF line endings. Its SHA-256 digest is

```text
92326eaa33e2b2149c574292d94c1255c8fabedfba50a84f145a6528aab0b1a8
```
