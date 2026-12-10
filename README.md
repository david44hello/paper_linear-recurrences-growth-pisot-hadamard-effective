# Coefficient Descent and Denominator Periods for Sparse Linear Recurrences — Lean 4 Formalization

**Author:** Dave Goel  
**Paper version:** v1.02 (December 10, 2026)  
**Paper:** *Effective Growth, Pisot d-th Root, and Sparse Hadamard Quotient Theorems for Linear Recurrence Sequences* (27 pp.)  
**Paper DOI:** https://doi.org/10.5281/zenodo.25066978 (v1.02: https://doi.org/10.5281/zenodo.25066979)  
**Hexagon:** https://hexagonmath.org/2612.01119

## Scope of the Lean 4 Formalization

This branch carries the pure Apache-2.0 Lean 4.35.0 formalization of the unconditional algebraic
coefficient-descent and finite-window integrality-period engines from *Effective Growth, Pisot
d-th Root, and Sparse Hadamard Quotient Theorems for Linear Recurrence Sequences* (`v1.02`):

- **Two standalone unconditional Palomar Comparator targets (`lean/RegistryChallenge.lean`, 65
  lines, pure Mathlib, zero external hypotheses, `"definition_names": []`, 2 deliberate
  statement-side `sorry` placeholders):**
  1. **`SparseRecurrence.pisot_coefficient_descent`** (**Theorem 1.2, Section 4 Step 4**): Galois
     coefficient descent over a finite Galois extension `L / K` for a nondegenerate power sum whose
     `d`-th powers all lie in `K` and at least one nonzero value lies in `K` (proved via van der
     Waerden's theorem and Vandermonde independence, unconditionally in arbitrary characteristic).
  2. **`SparseRecurrence.hadamard_period_test`** (**Theorem 1.4, Section 5 Case 2**): exact
     finite-window reduction of the divisibility test `(D : R) ∣ A n` for a polynomial-exponential
     numerator `A n` over a characteristic-zero Dedekind domain `R` with finite quotients to
     `n < m` and one period `T = period D (Ideal.span {(D : R)})` beyond `m = cutoff I`.
- **Supporting unconditional arithmetic library (`lean/SparseRecurrence/`):** proves
  `torsion_period_le`, `power_image_torsion_free`, `powers_ratio` (**Lemma 2.3(1)**),
  `clear_normalized`, `clear_projective` (**Lemma 2.3(2)**), `linear_log_threshold`
  (**Lemma 2.3(4)**), `two_term_zero_bound` (two-term vanishing base case with alternative explicit
  constants), and `single_root_class` (single-term progression test).
- **Isolated `UNREFEREED` companion (`lean/SparseRecurrence/Companion/EffectiveInput.lean`, NEVER
  imported by `SparseRecurrence.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):**
  states the announced effective Subspace Theorem as an explicit named `Prop` interface
  (`AnnouncedEffectiveSubspace`, zero Lean axioms) and proves
  `height_of_avoids_bounded_relations` conditionally.

All proof modules (`SparseRecurrence.lean`, `SparseRecurrence/*`, `RegistrySolution.lean`) build
with **zero `sorry`, zero custom Lean axioms, and zero `native_decide`**, depending strictly on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
`lean/RegistryChallenge.lean` is statement-side Comparator scaffolding containing two deliberate
`sorry` placeholders.

**Not formalized in Lean:** The general effective Loxton–van der Poorten growth bound (**Theorem
1.1**), effective sporadic-index thresholds and full decision algorithms (**Theorems 1.2 and 1.4**
beyond the proved algebraic engines), and uniform place-independent height bounds (**Remark 5.1**).

## What is in this repository

- `lean/` — Lean 4.35.0 library (`SparseRecurrence/`), isolated conditional companion
  (`SparseRecurrence/Companion/`), standalone Palomar challenge and solution
  (`RegistryChallenge.lean`, `RegistrySolution.lean`), `comparator.json`, `formalization.yaml`,
  `PrintAxioms.lean`, `SupportingAxioms.lean`, claim map (`CLAIM_MAP.tsv`), audit and proof notes
  (`AUDIT_NOTES.md`, `WHAT_TO_READ.md`), and verification script (`scripts/check.sh`).
- `.github/workflows/palomar-preflight.yml` — Palomar mechanical preflight workflow.
- `LICENSE`, `NOTICE` — Apache License, Version 2.0.

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0. See `LICENSE` and `NOTICE`.
