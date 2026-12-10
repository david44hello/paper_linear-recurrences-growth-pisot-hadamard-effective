# Coefficient descent and denominator periods for sparse recurrences

Two unconditional Lean theorems formalize steps of *Effective Growth, Pisot d-th Root, and Sparse Hadamard Quotient Theorems for Linear Recurrence Sequences*.

**Galois descent in Theorem 1.2.** Consider a power sum with coefficients in a finite Galois extension L/K and bases in K. Each base is nonzero and no ratio of distinct indexed bases has finite multiplicative order. If the d-th power of every value lies in K, and at least one nonzero value already lies in K, then every coefficient lies in K. This holds for every positive d. The proof uses van der Waerden’s theorem and a Vandermonde determinant.

**The integrality test in Theorem 1.4.** Let A(n) be a polynomial-exponential sum over a characteristic-zero Dedekind domain R with finite quotients. For a positive integer D, the theorem reduces the test D divides A(n) to one finite interval. If m is the largest prime-ideal exponent in D·R, the test at n ≥ m equals the test at m + ((n−m) mod T). The period T is the least common multiple of D and the unit-group orders of the prime-power quotients. This concerns the numerator after denominators have been cleared.

The paper’s effective growth thresholds and its classification of sporadic solutions require further arguments. The isolated companion states the UNREFEREED effective Subspace Theorem as an explicit proposition. A theorem in that module specializes a supplied proof of the proposition. Both compared declarations stand on Mathlib alone.

The project pins Lean and Mathlib v4.35.0. Run `scripts/check.sh` for the local build and named axiom probes (`PrintAxioms.lean` and `SupportingAxioms.lean`). The standalone challenge (`RegistryChallenge.lean`, 65 lines) carries two deliberate statement-side `sorry` placeholders; all proof modules (`SparseRecurrence.lean`, `SparseRecurrence/*`, `RegistrySolution.lean`) have zero `sorry` and zero custom axioms. In a prepared sandbox, `lake comparator --config=comparator.json` checks both solution declarations against those statements. See [WHAT_TO_READ.md](WHAT_TO_READ.md), [CLAIM_MAP.tsv](CLAIM_MAP.tsv), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for coverage and proof details.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
