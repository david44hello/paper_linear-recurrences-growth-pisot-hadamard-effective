/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Combinatorics.HalesJewett
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

@[expose] public section
namespace SparseRecurrence
open Polynomial

private theorem proportional_of_powers {L : Type*} [Field L] {s d : ℕ} (hd : 0 < d)
    (a c e : Fin s → L) (ha : ∀ i, a i ≠ 0)
    (hsep : ∀ t : ℕ, 0 < t → Function.Injective (fun i => a i ^ t))
    (hp : ∀ n : ℕ, (∑ i, e i * a i ^ n) ^ d = (∑ i, c i * a i ^ n) ^ d) :
    ∃ ζ : L, ζ ^ d = 1 ∧ ∀ i, e i = ζ * c i := by
  classical
  let C (n : ℕ) := ∑ i, c i * a i ^ n
  let E (n : ℕ) := ∑ i, e i * a i ^ n
  let colors := nthRootsFinset d (1 : L)
  have color (n : ℕ) : ∃ z : colors, E n = (z : L) * C n := by
    by_cases h : C n = 0
    · have he : E n ^ d = 0 := (hp n).trans (by change C n ^ d = 0; rw [h, zero_pow hd.ne'])
      exact ⟨⟨1, (mem_nthRootsFinset hd _).mpr (one_pow _)⟩, by
        rw [h, mul_zero]
        exact not_ne_iff.mp (fun hn => pow_ne_zero d hn he)⟩
    · refine ⟨⟨E n / C n, (mem_nthRootsFinset hd _).mpr ?_⟩, (div_mul_cancel₀ _ h).symm⟩
      rw [div_pow, show E n ^ d = C n ^ d from hp n, div_self (pow_ne_zero _ h)]
  choose col hcol using color
  obtain ⟨t,ht,b,z,hz⟩ := Combinatorics.exists_mono_homothetic_copy (Finset.range s) col
  have vanish (j : Fin s) :
      ∑ i, ((e i - (z : L)*c i) * a i ^ b) * (a i ^ t) ^ (j : ℕ) = 0 := by
    have eq := hcol (t • (j : ℕ) + b)
    rw [hz j (Finset.mem_range.mpr j.isLt)] at eq
    change E (t * (j : ℕ) + b) = (z : L) * C (t * (j : ℕ) + b) at eq
    simp only [E, C, pow_add, pow_mul, Finset.mul_sum] at eq
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at eq
    convert eq using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hsep t ht) vanish
  refine ⟨z, (mem_nthRootsFinset hd _).mp z.property, fun i => ?_⟩
  have hi := congrFun zero i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ (ha _)))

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
  let A (i : Fin s) := algebraMap K L (a i : K)
  have hn (i : Fin s) : A i ≠ 0 := (_root_.map_ne_zero _).mpr (a i).ne_zero
  have hinj (t : ℕ) (ht : 0 < t) : Function.Injective (fun i => A i ^ t) := by
    intro i j h
    by_contra hij
    apply hsep i j hij
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨t, ht, ?_⟩
    rw [div_pow, div_eq_one]
    apply Units.ext
    apply (algebraMap K L).injective
    simpa [A] using h
  intro i
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have hfix (n : ℕ) : (∑ j, σ (c j) * A j ^ n) ^ d = (∑ j, c j * A j ^ n) ^ d := by
    have h := (IsGalois.mem_range_algebraMap_iff_fixed _).mp (hp n) σ
    simpa [A, map_sum] using h
  obtain ⟨ζ, _, hζ⟩ := proportional_of_powers hd A c (fun j => σ (c j)) hn hinj hfix
  obtain ⟨n,x,hx,he⟩ := anchor
  have h := congrArg σ he
  simp only [map_sum, map_mul, map_pow, AlgEquiv.commutes, hζ] at h
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum, he] at h
  have hone : ζ = 1 := (mul_left_inj' ((_root_.map_ne_zero _).mpr hx : algebraMap K L x ≠ 0)).mp
    (show ζ * algebraMap K L x = 1 * algebraMap K L x by simpa using h)
  simpa [hone] using hζ i
end SparseRecurrence
