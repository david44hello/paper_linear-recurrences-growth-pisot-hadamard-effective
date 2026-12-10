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

/-! # Coefficient descent and denominator periods for sparse recurrences

The first theorem descends coefficients of an algebraic power-sum identity over a
finite Galois extension. The second reduces the integral-divisibility test for a
polynomial-exponential sequence to an explicit finite interval in a Dedekind domain
with finite quotients. The effective sporadic-index bounds in the paper require
a separate external input. -/
@[expose] public section
noncomputable section
open Polynomial UniqueFactorizationMonoid IsDedekindDomain
namespace SparseRecurrence
variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Largest prime exponent in the factorization of the principal denominator ideal. -/
def cutoff (I : Ideal R) : ℕ := by
  classical
  let f := normalizedFactors I
  exact f.toFinset.sup fun p => f.count p

/-- Common period for the polynomial coefficients and the prime-power unit groups. -/
def period (D : ℕ) (I : Ideal R) : ℕ := by
  classical
  let f := normalizedFactors I
  exact D.lcm (f.toFinset.lcm fun p => Nat.card (R ⧸ p ^ f.count p)ˣ)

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

/-- Exact integrality test for a polynomial-exponential numerator divided by a
positive integer in a Dedekind domain with finite quotients. Beyond the largest
prime multiplicity, the test reduces to one period of the indicated length. -/
theorem hadamard_period_test.{u,v} {R : Type u} [CommRing R] [IsDedekindDomain R]
    [CharZero R] [Ring.HasFiniteQuotients R]
    {ι : Type v} [Fintype ι] (P : ι → R[X]) (b : ι → R) (D : ℕ) (hD : 0 < D) :
    let I := Ideal.span ({(D : R)} : Set R)
    let m := cutoff I
    let T := period D I
    let A := fun n : ℕ => ∑ i, (P i).eval (n : R) * b i ^ n
    0 < T ∧ ∀ n : ℕ, (D : R) ∣ A n ↔ (D : R) ∣ A (if n < m then n else m + (n-m) % T) := by
  sorry
end SparseRecurrence
