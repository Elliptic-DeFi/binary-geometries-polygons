# Binary geometries for every polygon with at least four sides

**Author:** Patrick S J Loughran

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000308.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000308)

## Abstract

For every n ≥ 4, we construct a binary geometry for the face complex of the
n-gon using symmetric integral exponents. The case n = 7 disproves the
necessity direction of Lam's Conjecture 2.14. A subset of n − 2 equations
generates the full ideal, which is geometrically prime. The resulting surface
is a smooth complete intersection. Its coordinate boundary consists of n lines
meeting transversely in a cycle, and its nonnegative real part is a closed
disk.

The conjecture is Conjecture 2.14 of Thomas Lam, *Moduli spaces in positive
geometry*, [arXiv:2405.17332v2](https://arxiv.org/abs/2405.17332v2).

## Contents

| Path | What it is |
|---|---|
| [paper/main.pdf](paper/main.pdf) | The manuscript (6 pages). Source in [paper/main.tex](paper/main.tex). |
| [lean/](lean/) | Lean 4 proofs of the algebraic construction. Start with [lean/Certificate.lean](lean/Certificate.lean), then [lean/README.md](lean/README.md). |
| [checks/](checks/) | Exact computations for small n in Python (SymPy) and Node.js. See [checks/README.txt](checks/README.txt) and [checks/optional.txt](checks/optional.txt). |
| [verification/](verification/) | Recorded output of the Lean and computational checks. |
| [SHA256SUMS.txt](SHA256SUMS.txt) | SHA-256 digests of every other file in the repository. |
| [lean/Challenge.lean](lean/Challenge.lean), [lean/Solution.lean](lean/Solution.lean) | The formal statement on its own, and its proof, in the layout checked by Lean's `lake comparator`. Metadata in [lean/formalization.yaml](lean/formalization.yaml). |
| [lean/AllChallenge.lean](lean/AllChallenge.lean), [lean/AllSolution.lean](lean/AllSolution.lean) | Lam's Definition 2.1 and the statement for every n ≥ 4 on their own, and the proof, in the same layout. |
| [CITATION.cff](CITATION.cff), [LICENSE](LICENSE), [LICENSE-CC-BY-4.0](LICENSE-CC-BY-4.0) | Citation metadata and licence texts. |

## Reproducing the checks

Use a clean clone. The repository disables Git line-ending conversion
(`.gitattributes`), so file digests match on every platform:

On Linux:

```sh
sha256sum -c SHA256SUMS.txt
```

On macOS:

```sh
shasum -a 256 -c SHA256SUMS.txt
```

**Lean.** Lean 4.36.0 is pinned in `lean/lean-toolchain`. Mathlib is pinned at
commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` in `lean/lakefile.toml`.
With elan installed, from `lean/`:

```sh
lake exe cache get
lake build
lake env python verify.py
```

`lean/lake-manifest.json` is committed and pinned; do not run `lake update`
before `verify.py`, which checks the manifest against `lean/SHA256SUMS.txt`.

`verify.py` checks the file digests, scans all proof and development modules
for forbidden proof escapes, compiles both proof modules from source, compares
the axiom report for 18 theorems with `axioms.txt`, confirms that the two false
statements in `Bad.lean.txt` are rejected, and replays both modules in the Lean
kernel with `leanchecker`. Expected last line:

```
PASS: 2 modules, 18 axiom reports, 2 negative controls, 2 kernel replays.
```

**Computational checks.** From `checks/`, with Python 3.10+ and SymPy 1.14.0
(recorded with Python 3.13), and Node.js 20+ (recorded with Node.js 24):

```sh
python chain.py
python direct7.py
node independent.cjs
```

The formal statement can be read without the proofs in `lean/Challenge.lean`. On Linux,
`bash lean/scripts/verify-comparator.sh` checks that `lean/Solution.lean` proves exactly that
statement from the three standard axioms. The same script with the argument
`lam-comparator.json` checks `lean/LamSolution.lean` against `lean/LamChallenge.lean`, and with
`all-comparator.json` checks `lean/AllSolution.lean` against `lean/AllChallenge.lean`.

Expected output is in `verification/chain.log`, `verification/direct7.log` and
`verification/independent.log`.

## What Lean verifies, and what it does not

The Lean development proves algebraic statements about the specified family of
equations, for every n ≥ 4, over any commutative domain. It also contains a
formalization of Lam's Definition 2.1 and Conjecture 2.14 over the complex numbers,
in [lean/LamDefinition.lean](lean/LamDefinition.lean), and a proof that the equations
satisfy it for every n ≥ 4. The remaining steps are proved by hand in the manuscript.

| Statement | Status |
|---|---|
| Exponent formula and compatibility | Lean verified |
| Equality of the full ideal and the ideal of the n − 2 middle equations | Lean verified |
| Coordinate maps and their inverses | Lean verified |
| Primeness of the ideal for arbitrary n | Lean verified |
| Two fraction-field parameters | Lean verified |
| Boundary lines and their intersections | Lean verified |
| Every n ≥ 4: the equations satisfy Definition 2.1 as formalized (dimension, incidence, irreducibility and codimension of every section) | Lean verified |
| The equivalence of Conjecture 2.14 as formalized fails at every n ≥ 4 outside {4, 5, 6, 8} | Lean verified |
| Complete intersection | Handwritten proof |
| Smoothness and transversality | Handwritten proof |
| Positive real locus and the closed disk | Handwritten proof |

The theorems reported in `lean/axioms.txt`, `lean/lam-axioms.txt` and `lean/all-axioms.txt` depend only
on the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The proof
and development modules contain no `sorry`; the three comparator challenge
modules (`Challenge.lean`, `LamChallenge.lean`, `AllChallenge.lean`) each contain
one deliberate `sorry` placeholder for the statement alone and are excluded from
the proof-module scan and axiom audit.

Limitations:

- The Lean check establishes the statements in the table and nothing beyond
  them. The conclusion about Conjecture 2.14 holds for the definition as
  written in `lean/LamDefinition.lean`; that this file renders Lam's text
  faithfully is a matter for a reader, and each declaration quotes the sentence
  it encodes.
- The computational checks are exact but finite. They cover the values of n
  stated in each script.
- The machine checks are not independent human review.
- As stated in the manuscript, priority is provisional as of 16 December 2026.

## AI provenance

During my graduate work in theoretical physics, I studied questions in quantum
field theory and string theory that build on the mathematics underlying this
problem. Its connections to scattering amplitudes led me to revisit that
mathematics with modern AI systems. The precise conjecture addressed here is
due to Thomas Lam (arXiv:2405.17332v2, Conjecture 2.14). Under my direction,
AI systems assisted with the construction, developed the proofs, wrote the
verification code and helped draft and check this note. I take responsibility
for its contents.

## Citation

Patrick S J Loughran, *Binary geometries for every polygon with at least four
sides*, manuscript version 1.1.0 (18 December 2026), repository release
1.1.1 (21 December 2026).
<https://github.com/PhatDot1/binary-geometries-polygons>

Machine-readable metadata is in [CITATION.cff](CITATION.cff).

## Licence

- Manuscript and exposition (`paper/`, the README files and the text files in
  `checks/`): [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- Lean proofs and verification code (`lean/`, the scripts in `checks/`, and the
  recorded outputs): [Apache License 2.0](https://www.apache.org/licenses/LICENSE-2.0).

The Apache License text is in [LICENSE](LICENSE) and the CC BY 4.0 text is in
[LICENSE-CC-BY-4.0](LICENSE-CC-BY-4.0).
