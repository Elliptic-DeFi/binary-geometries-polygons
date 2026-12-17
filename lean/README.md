# Binary geometries for polygons

Lean 4 verification supplement to Patrick S J Loughran, *Binary geometries for every polygon with at least four sides*.

During my graduate work in theoretical physics, I studied questions in quantum field theory and string theory that build on the mathematics underlying this problem. Its connections to scattering amplitudes led me to revisit that mathematics with modern AI systems. The precise conjecture is due to Thomas Lam, arXiv:2405.17332v2, Conjecture 2.14.

Under my direction, AI systems assisted with the construction by proposing the family of equations. They developed the proofs, wrote the verification code and helped draft and check the note. This includes the Lean code. I take responsibility for the contents.

## Start with Certificate.lean

Read the fields of `Polygon.Certificate` before interpreting the theorem names. The theorem `Polygon.allPolygons K m` proves these algebraic conditions over any commutative domain K in universe 0, with n = m + 4 vertices. `Polygon.heptagon K` specializes to m = 3. Both are theorems about a specified family. This supplement does not take a formalization of Lam’s definition or conjecture as an input.

## Statement and solution modules

`Challenge.lean` states the result on its own: it imports only Mathlib, repeats the definitions the statement needs, and leaves `Polygon.Palomar.all_polygons` unproved. `Solution.lean` proves the same statement from `Polygon.allPolygons`. `comparator.json` configures `lake comparator`, which checks that the two statements coincide and that the proof uses only the three standard axioms; run it on Linux with `bash scripts/verify-comparator.sh`. All Lean files use the module system. `formalization.yaml` records scope, sources and the role of AI.

## What Lean checks

- `Polygon.power`, `System` and `equations` use the cyclic labels and exponents of page 1. Coordinates indexed by natural numbers are used only from 0 through m+3. The ideal itself is in the polynomial ring on exactly Fin (m+4). `power_zero` checks the support. `system_iff` checks the conversion to nested products.
- `generators` proves equality of the full ideal and the ideal on rows 1 through m+2. `toChain`, `fromChain`, `recoverU`, `recoverL` and `recoverX` prove the polynomial substitutions and both inverses over arbitrary commutative rings. Cut i and chain variable i in Lean correspond to index i+1 in Section 2.
- `Tower.regular` and `Tower.nextDomain` use a separate proof of the algebra in Sections 3–4. For a relation (1−z)X−Lz, the induction invariant says that L dividing (1−z)a forces L to divide a. Evaluation at X = 1 propagates the invariant. Coefficients give cancellation of L in the new quotient. Clearing powers of 1−z then proves the domain property. This avoids assuming that the intermediate quotients are reduced.
- `equationsPrime` proves primeness of the ideal defined by the printed powers, without saturation. The proof factors the quotient map through a domain. `eqIdeal` identifies this ideal with the nested-product presentation.
- `rationalSurface` proves the explicit predicate `TwoParameters`. The quotient contains an injective copy of K[L,x] respecting constants. For each quotient element a there are p, q in this polynomial ring with q nonzero and q a = p inside the quotient. These are the algebraic inputs to the fraction-field calculation.
- `sectionLine`, `boundaryParam`, `crossing`, `edgeExists` and `onlyEdges` give the coordinate lines, a unique parameter for each line point, adjacent intersection equations, existence of crossings and exclusion of nonadjacent pairs. The crossing formula forces every other coordinate to one, ruling out triples over a nonzero ring.

## Where human review is needed

The Lean proof ends at the algebraic statements above. The dimension theorem for affine domains, height and complete intersection deductions, passage to complex varieties and codimensions, smoothness, transversality and interpretation of Lam’s definition are in the written proof. Section 5 and the literature and priority discussion are outside Lean. No independent human review is represented by these checks.

## Reproduce

Lean 4.36.0 is pinned in `lean-toolchain`. Mathlib is pinned at fc4f59e577feb1a4956671bc04ac18aaaf8cd842. With elan, Git and network access for dependency installation, run from this directory.

```sh
lake update
lake exe cache get Mathlib.RingTheory.AdjoinRoot Mathlib.Algebra.Polynomial.Div Mathlib.Algebra.MvPolynomial.Eval Mathlib.Tactic.Ring Mathlib.Algebra.BigOperators.Ring.Finset
lake build
lake env lean Audit.lean
lake env leanchecker -v Polygons
lake env leanchecker -v Certificate
```

For an automated check after installing dependencies, run `lake env python verify.py` with Python 3.10 or later. It checks the manifest and compiles both proof modules from source in a temporary directory, checks the axiom output, runs the negative controls and invokes the kernel replay commands. Use a clean copy of this supplement to avoid changing line endings or invalidating the manifest.

The first build may download a large cache. The local verification used the same pinned Lean and precompiled Mathlib with LEAN_PATH, compiling Polygons.lean and then Certificate.lean with `lean -o`. The clean network bootstrap was not tested. The local audit output is in `axioms.txt`. All 18 reports list only propext, Classical.choice and Quot.sound. The two leanchecker commands replay the local declarations in Lean's kernel using their imported environments. They do not independently rebuild Mathlib.

For a negative control, copy `Bad.lean.txt` to `Bad.lean` and run `lake env lean Bad.lean`. Expect a nonzero exit and both false statements to be rejected, as in `rejected.txt`. They change the exponent on (2,6) from 3 to 2 and the exponent on the cyclic edge (0,6) from 0 to 1. This file is intentionally excluded from the build.

The source, logs and configuration files have SHA-256 digests in SHA256SUMS.txt. No compiled objects are needed from the author.
