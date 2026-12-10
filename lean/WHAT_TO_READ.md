# What to Read — Proof Guide

This guide explains what `lean/` proves, how its Lean statements correspond to the frozen `v1.02`
manuscript (*Effective Growth, Pisot d-th Root, and Sparse Hadamard Quotient Theorems for Linear
Recurrence Sequences*, Dave Goel, December 10, 2026, 27 pp.), and how the release is verified.

## 1. Standalone Compared Theorems (`RegistryChallenge.lean` / `RegistrySolution.lean`)

Both declarations in `comparator.json` are **100% unconditional**, checked with exact definition
matching (`"definition_names": []`), and depend strictly on Mathlib and Lean's three standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`SparseRecurrence.pisot_coefficient_descent`** (**Theorem 1.2, Section 4 Step 4**, lines
   `997–999`, proved in `SparseRecurrence/Descent.lean`):
   - For a finite Galois extension `L / K`, `d > 0`, and nondegenerate bases `a : Fin s → Kˣ`
     (no ratio of distinct bases has finite multiplicative order), if every `d`-th power of
     `∑ i, c i * algebraMap K L (a i : K) ^ n` lies in `K` and at least one nonzero value lies in
     `K`, then every coefficient `c i` lies in `K`.
   - Uses Mathlib's van der Waerden theorem, Vandermonde determinant independence, and Galois
     fixed-field descent; holds in arbitrary characteristic without external analytic inputs.
2. **`SparseRecurrence.hadamard_period_test`** (**Theorem 1.4, Section 5 Case 2**, lines
   `1152–1167`, proved in `SparseRecurrence/Periods.lean`):
   - Over a characteristic-zero Dedekind domain `R` with finite quotients, for a polynomial-exponential
     numerator `A n = ∑ i, (P i).eval (n : R) * b i ^ n` and positive integer `D`, defines
     `m = cutoff (Ideal.span {(D : R)})` (largest prime exponent in `D·R`) and
     `T = period D (Ideal.span {(D : R)})` (lcm of `D` and the prime-power quotient unit-group
     cardinalities), and proves `0 < T` and
     `(D : R) ∣ A n ↔ (D : R) ∣ A (if n < m then n else m + (n - m) % T)` for all `n : ℕ`.
   - Uses Mathlib's Dedekind ideal factorization; covers the unit ideal case (`m = 0`) cleanly.
     Note: `T` uses the exact unit-group cardinalities directly; the numerical norm formula for each
     cardinality is not separately proved here.

## 2. Supporting Unconditional Modules & Isolated `UNREFEREED` Companion

- **Supporting unconditional declarations** (probed in `SupportingAxioms.lean`):
  - `SparseRecurrence/Torsion.lean` & `SparseRecurrence/Totient.lean`: `torsion_period_le`,
    `power_image_torsion_free`, `powers_ratio` (**Lemma 2.3(1)**);
  - `SparseRecurrence/Heights.lean`: `clear_normalized`, `clear_projective` (**Lemma 2.3(2)**),
    `linear_log_threshold` (**Lemma 2.3(4)**);
  - `SparseRecurrence/TwoTerms.lean`: `two_term_zero_bound` (two-term vanishing base case with
    alternative explicit constants) and `single_root_class` (single-term progression test).
- **Isolated `UNREFEREED` companion** (`SparseRecurrence/Companion/EffectiveInput.lean`, **NEVER
  imported** by `SparseRecurrence.lean`, `RegistryChallenge.lean`, or `RegistrySolution.lean`):
  - Declares zero Lean axioms; states the announced effective Subspace Theorem as an explicit named
    `Prop` interface (`AnnouncedEffectiveSubspace`) and proves
    `height_of_avoids_bounded_relations` conditionally.

## 3. Not Formalized

- **Theorem 1.1** (general effective Loxton–van der Poorten growth bound);
- Effective sporadic-index thresholds and complete decision algorithms in **Theorems 1.2 and 1.4**
  beyond the two compared algebraic engines;
- Uniform place-independent height bounds (**Remark 5.1**).

## 4. Verification

Independently verified from an empty `.lake/build` on commit `b3ed61d69d0b5cbcb09f8fd06e35d3e7dc115475`
(with all `12` `.lean` files, `comparator.json`, `CLAIM_MAP.tsv`, `AUDIT_NOTES.md`, `scripts/`,
and build manifests carried over byte-identically):

- **Cold `bash scripts/check.sh`:** `Build completed successfully (3680 jobs)`, `0` errors and `0`
  warnings across all `9` zero-sorry proof modules (`RegistryChallenge` `2610` jobs with `2`
  deliberate `sorry` placeholders).
- **Axiom reports:** `PrintAxioms.lean` (`2/2` compared targets), `SupportingAxioms.lean` (`9/9`
  supporting and companion declarations), and an independent full public probe (`14/14` public
  theorems) depend strictly on standard axioms (`[propext, Classical.choice, Quot.sound]`, or
  `[propext, Quot.sound]` for `single_root_class`; `0` custom axioms).
- **Independent `leanchecker` `.olean` replay:** `7/7` leaf modules accepted (`Descent`, `Periods`,
  `Heights`, `Torsion`, `Totient`, `TwoTerms`, `Companion.EffectiveInput`).
- **Sandboxed `bwrap` `lake comparator` (`4/4` PASS, `7/7` kernels, both targets):**
  - Standard (`2,618` jobs): `Your solution is okay!`;
  - External standalone `nanoda 0.4.32`: `Your solution is okay!`;
  - Paranoid (`--paranoid`, `6/6` bundled kernels: Lean paranoid, `lean4lean` `25,934`, `nanoda`,
    `con-leche --verified` `25,937`, `con-ron --verified` `25,937`, Lean default): `Your solution is okay!`;
  - Negative control (mutated `0 < T` to `1 < T` in `hadamard_period_test`): rejected with exit
    code `1` (`SparseRecurrence.hadamard_period_test` mismatch).
