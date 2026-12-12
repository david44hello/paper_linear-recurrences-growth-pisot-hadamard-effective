/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.GCDMonoid.Finset

/-! # Coefficient descent for nondegenerate power sums

This compares the Galois descent step in the proof of Theorem 1.2.
The nonzero base-field value is a hypothesis. -/

@[expose] public section
noncomputable section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace SparseRecurrence

/-- Galois descent in the algebraic progression branch of the sparse Pisot theorem.
For nondegenerate bases in K, if all d-th powers of a simple power sum belong to K
and one nonzero value belongs to K, all its coefficients belong to K. -/
theorem pisot_coefficient_descent.{u,v} {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {s d : ℕ} (hd : 0 < d)
    (a : Fin s → Kˣ) (c : Fin s → L)
    (hsep : ∀ i j, i ≠ j → ¬ IsOfFinOrder (a i / a j))
    (hp : ∀ n : ℕ, (∑ i, c i * algebraMap K L (a i : K) ^ n) ^ d ∈ Set.range (algebraMap K L))
    (anchor : ∃ n : ℕ, ∃ x : K, x ≠ 0 ∧
      (∑ i, c i * algebraMap K L (a i : K) ^ n) = algebraMap K L x) :
    ∀ i, c i ∈ Set.range (algebraMap K L) := by
  sorry

end SparseRecurrence
