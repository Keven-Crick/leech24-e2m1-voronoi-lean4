# Leech24-E2M1-Voronoi-Lean4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25416222.svg)](https://doi.org/10.5281/zenodo.25416222)
![Contribution: Rediscovery + Extension](https://img.shields.io/badge/contribution-Rediscovery%20%2B%20Extension-blue)
![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20(Init%20only)-informational)
![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-green)

**Version 1.0.0** · Author: Keven Crick (Independent Researcher, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)) · License: Apache-2.0

**Contribution badge: `Rediscovery + Extension`.** Part of this package re-derives, in a new construction, facts that were already formalized in Lean or classical in the literature (Golay code properties, the Leech lattice predicate and its minimum norm, unimodularity in basis form, the norm-2 similarity, Voronoi codes `Λ/mΛ`, elementary mixture-of-experts error bounds). The extension is the set of basis-free and E2M1-specific statements listed under *What is new*. **Priority is unassessed**: dated literature searches (December 2026) do not establish global priority.

**Compounding leverage.** The four companion modules import the base package unmodified and build on each other (`Leech24SelfDual` → `Leech24Cosets` → `Leech24E2M1Classes` / `Leech24R0Cosets`). The E2M1 codebook theorem composes the coset bijection with the base package's every-coset exactness theorem, so one set of definitions carries the lattice, coset and E2M1 statements. The E2M1 alphabet itself is the one used in the author's earlier exact NVFP4 circuit formalization (doi:10.5281/zenodo.25392967).

A standalone, pure-`Init` Lean 4.37.0 development (zero Mathlib dependencies, zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `unsafe`).

## Contents

| Part | Location | What it proves |
|---|---|---|
| Base package | `Leech24AndMoETier/` (`Golay24`, `LeechLattice`, `E2M1Dichotomy`, `MoETier`) | Golay code `G_24`; Leech lattice predicate `L_24` (closure, evenness, minimum squared norm 32); five-quotient `E2M1` Voronoi table; fixed-route MoE error bounds |
| Companions | `companions/` (`Leech24SelfDual`, `Leech24Cosets`, `Leech24E2M1Classes`, `Leech24R0Cosets`) | Basis-free self-duality; the class bijections `L/2L ↔ (Fin 24 → Bool)` and `L/R_0 L ↔ (Fin 12 → Bool)`; an existential `E2M1`-exact codebook over all `L/2L` classes |
| LaTeX preprint | `latex/` | Source, bibliography and a claim-to-declaration traceability table |

The companion files are the files that passed the author's two dual-ISA (`x86_64` and `aarch64`) Lean 4.37.0 gates; their hashes are in `companions/SHA256SUMS`. They import the base package without modifying it. `lakefile.toml` builds them as a second library (`Leech24Companions`, `srcDir = "companions"`).

## What is proved in Lean

Base package (`Leech24AndMoETier/`):

- **`Golay24.lean`:** the extended binary Golay code `G_24` (`[24, 12, 8]_2`, systematic generator `[I_12 | B]` with `B` the bordered Paley-11 block): `B` symmetric and orthogonal over `F_2`, 4,096 distinct codewords, doubly-even weights, self-duality `G_24^⊥ = G_24`, weight enumerator `(1, 759, 2576, 759, 1)`, minimum nonzero weight 8.
- **`LeechLattice.lean`:** `L_24 = √8 · Λ_24 ⊂ Z^24` as a predicate: `Z`-lattice closure, norm divisibility `normSqInt24 v % 16 = 0`, and minimum nonzero squared norm 32 on the whole predicate (no norm-2 roots).
- **`E2M1Dichotomy.lean`:** five named quotients in two coordinate systems (unrotated and `rotHalf24 = R_0/2`). Every-coset exact OCP `E2M1^24` representability in `[-4, 4]^24` (zero `±5`, zero magnitude-nibble 7) for rotated `L_24/2L_24` and unrotated `L_24/R_0 L_24` (`leech24_voronoi_2L_rot_exact_e2m1`, `leech24_voronoi_R0_unrotated_exact_e2m1`), with explicit `±5` obstructions for unrotated `L_24/2L_24` (`leech24_unrotated_2L_five_obstruction`) and for `L_24/2R_0 L_24` and `L_24/4L_24` (`leech24_higher_rate_1p5bpw_and_2bpw_five_obstructions`).
- **`MoETier.lean`:** exact integer and signed-rational Frobenius, `L1` and squared-`L2` bounds for fixed-route expert mixtures split into hot and cold tiers (`moe_mixed_tier_error_bound`), hot-mass monotonicity, the `ρ ≥ 3/4` dominance bound and a 16-expert harmonic Zipf witness. These are elementary triangle-inequality and Cauchy–Schwarz bounds over fixed routing weights; they are not presented as a frontier result.

Companions (`companions/`):

- **`Leech24SelfDual.lean`:** `leech24_dot_div8`, `leech24_dual_subset`, `leech24_self_dual`: self-duality `Λ* = Λ`, proved directly on the predicate lattice without a basis.
- **`Leech24Cosets.lean`:** `leech24_twoL_iff_tests`, `leech24_mod2L_classes`: a bijection `L/2L ↔ (Fin 24 → Bool)` via 24 explicit test vectors.
- **`Leech24E2M1Classes.lean`:** `leech24_every_class_e2m1_rep`, `leech24_e2m1_rep_codes_injective`, `leech24_mod2L_e2m1_codebook`: every class `k : Fin 24 → Bool` has an `E2M1`-exact Voronoi representative of `2L` (`rotHalf24` in `[-4, 4]^24`, no nibble 7, decoding back through `pairR0_24`), and equal `E2M1` codes give equal representatives. The statements are existential.
- **`Leech24R0Cosets.lean`:** `leech24_R0L_iff_tests12`, `leech24_modR0L_classes`: a basis-free bijection `L/R_0 L ↔ (Fin 12 → Bool)`.

`Leech24E2M1Classes` and `Leech24R0Cosets` each import `Leech24Cosets` (and through it `Leech24SelfDual` and the unmodified base package) but not each other. The set is covered by two gate suites: `Leech24SelfDual + Leech24Cosets + Leech24E2M1Classes` and `Leech24SelfDual + Leech24Cosets + Leech24R0Cosets`, each with 0 errors, 0 warnings, standard axioms only and identical `pp.all` output of the headline statements on both instruction sets. No separate combined four-module gate was run; `lake build` of this repository builds all of them together.

## What is NOT proved in Lean

- The kissing number `196,560` and shell counts.
- Uniqueness of `G_24` or of `Λ_24`.
- `Fintype.card`, index or determinant statements. `Init` has no `Fintype`, so the coset results are stated as bijections with `Fin 24 → Bool` and `Fin 12 → Bool`, not as cardinalities. The bit-per-weight labels (`0.5`, `1.0`, `1.5`, `2.0`) are nominal rate labels.
- The bridge "self-dual ⇔ unimodular" (standard lattice theory, not formalized), and the determinant `det = 1`.
- A computable encoder. The codebook representatives are existential and not unique (Voronoi ties).
- Arbitrary rotations or arbitrary sublattice quotients: the `E2M1` table covers exactly five named quotients and two coordinate systems.
- Router-gate perturbations, multi-layer propagation, floating-point semantics, and any GPU or runtime speedup. All statements are over exact `Int`, `Nat` and signed-rational arithmetic.

## What is new, and what is credit

**Credit (prior work).**

- **King.** B. P. King's e8-epiplexity-atom16 (GitHub hitmedev-ctrl/e8-epiplexity-atom16, 28 Nov 2026; Lean 4.33.1) proves that the extended binary Golay code is a doubly even, self-dual [24, 12, 8] code with weight enumerator (1, 759, 2576, 759, 1).
- **Endres.** J. D. Endres's lattice-simd (Zenodo, doi:10.5281/zenodo.25025978, 9 Dec 2026; v1.1.0 doi:10.5281/zenodo.25322631; Lean 4.36.0) defines the Leech lattice as a decidable predicate via the MOG/hexacode construction, checks an explicit basis of determinant 2^36 whose Gram matrix is divisible by 8, and proves minimum squared norm 32 for the even and odd vector families, with analogous Barnes–Wall BW16 results. That work also checks, in basis form, the norm-2 pairwise similarity `S24` of the Leech lattice and a Hermite-normal-form index of 2^12 (`leech24_s24_similarity_and_hnf`). Our `pairR0_24_sq_and_normSq` / `pairR0_24_inLeech24` overlap with the `S24` norm-2 similarity statement, and the number 2^12 for `L_24/R_0 L_24` overlaps with Endres's index in basis form. Unimodularity (determinant 2^36 of the basis form) is likewise credited to Endres.
- **Forney (1988).** G. D. Forney Jr., "Coset codes II: Binary lattices and related codes", IEEE Trans. Inf. Theory 34(5):1152–1187, doi:10.1109/18.21246, is the classical source of the similarity `R^2 = 2I` used here as `R_0`.
- **Conway and Sloane (1983).** J. H. Conway and N. J. A. Sloane, "A fast encoding method for lattice codes and quantizers", IEEE Trans. Inf. Theory 29(6):820–824, doi:10.1109/TIT.1983.1056761, is the origin of Voronoi codes `Λ/mΛ`.
- **NestQuant.** S. Savkin, E. Porat, O. Ordentlich and Y. Polyanskiy, "NestQuant: Nested Lattice Quantization for Matrix Products and LLMs", arXiv:2502.09720v3 (ICML 2025), applies nested-lattice Voronoi quantization to language models.
- **Leech-lattice quantization** (versions cited: arXiv:2603.11021v2, arXiv:2609.02652v1, arXiv:2609.35465v2). The Leech lattice has recently been used for LLM weight quantization (van der Ouderaa et al., arXiv:2603.11021; Malandrino, arXiv:2609.02652 and arXiv:2609.35465); those works are algorithmic and systems contributions, whereas this package gives machine-checked statements about the lattice and its E2M1 quantization classes.
- **Mixture-of-experts tiers.** Hot/cold expert precision tiers appear in HOBBIT (Tang et al., arXiv:2411.01433v2) and EdgeMoE (Yi et al., arXiv:2308.14352v2); Yang et al., arXiv:2612.20436, give empirical context on fixed-route distortion in quantized expert mixtures. `MoETier.lean` formalizes elementary triangle-inequality and Cauchy–Schwarz bounds over fixed routing weights and makes no claim to a new MoE result.

**What is different here.**

- Our Golay code and Leech lattice are constructed independently (a bordered Paley-11 generator), and the minimum-norm theorem is stated for the lattice predicate itself.
- `leech24_self_dual` proves `Λ* = Λ` directly on the predicate lattice, with no basis (`Leech24SelfDual.lean`). Endres's unimodularity is in basis form.
- `leech24_modR0L_classes` proves the basis-free bijection `L/R_0 L ↔ (Fin 12 → Bool)` (`Leech24R0Cosets.lean`).
- `leech24_mod2L_classes` proves the bijection `L/2L ↔ (Fin 24 → Bool)` (`Leech24Cosets.lean`), and `leech24_mod2L_e2m1_codebook` gives an existential `E2M1`-exact codebook over all those classes (`Leech24E2M1Classes.lean`).
- The `E2M1` every-coset exactness and `±5` obstruction results (`E2M1Dichotomy.lean`) have no counterpart in the works above.

## Build and kernel check

Requires Lean `4.37.0` (`lean-toolchain`).

```bash
lake build
lake env leanchecker --fresh Leech24AndMoETier
lake env leanchecker --fresh Leech24SelfDual
lake env leanchecker --fresh Leech24Cosets
lake env leanchecker --fresh Leech24E2M1Classes
lake env leanchecker --fresh Leech24R0Cosets
lake env lean Audit.lean
```

`Audit.lean` prints the axiom set of every public theorem (base package and companions); the 28 headline declarations of the base package are listed at the top. Expected output for each is a subset of `propext`, `Classical.choice`, `Quot.sound`.

## Verification status

The base package was built and kernel-replayed (`leanchecker --fresh`) on both `x86_64` and `aarch64` with Lean 4.37.0, with standard axioms only and byte-identical `pp.all` statements of the 28 headline declarations on both. The four companion modules were gated as described above. The extended `Audit.lean` and the second library in `lakefile.toml` were added for this release and exercised with a single `lake build` on `x86_64`. The author's verification is machine-checked Lean, not an independent external review.

## Citation

See `CITATION.cff` and the Zenodo record, doi:10.5281/zenodo.25416222. The preprint source is in `latex/`.
