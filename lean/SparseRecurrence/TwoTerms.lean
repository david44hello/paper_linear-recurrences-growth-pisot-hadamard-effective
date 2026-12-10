/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import SparseRecurrence.Heights
public import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open NumberField Height Polynomial Real
namespace SparseRecurrence
variable {K : Type*} [Field K] [NumberField K]

/-- A scalar-height bound for all the coefficients, including the cost of addition. -/
def evalCost (P : K[X]) : ℝ :=
  Module.finrank ℚ K * log (P.natDegree + 1) +
    ∑ j ∈ Finset.range (P.natDegree+1), logHeight₁ (P.coeff j)

/-- Coefficient of log(n+1) in the polynomial evaluation bound. -/
def evalSlope (P : K[X]) : ℝ :=
  (∑ j ∈ Finset.range (P.natDegree+1), (j : ℝ)) * Module.finrank ℚ K

private theorem eval_estimate (P : K[X]) (n : ℕ) :
    logHeight₁ (P.eval (n : K)) ≤ evalCost P + evalSlope P * log ((n : ℝ)+1) := by
  have hlog : log (n : ℝ) ≤ log ((n : ℝ)+1) := by
    rcases n with _ | n
    · simp
    · exact log_le_log (by positivity) (by linarith)
  unfold evalCost evalSlope
  rw [eval_eq_sum_range]
  calc
    _ ≤ _ := logHeight₁_sum_le _ _
    _ ≤ _ := by
      simp only [totalWeight_eq_finrank, Finset.card_range, Nat.cast_add, Nat.cast_one]
      have hh (i : ℕ) : logHeight₁ (P.coeff i * (n : K)^i) ≤ logHeight₁ (P.coeff i) +
          (i : ℝ) * (Module.finrank ℚ K * log ((n : ℝ)+1)) := by
        apply (logHeight₁_mul_le ..).trans
        rw [logHeight₁_pow, height_nat]
        gcongr
      have hs := Finset.sum_le_sum (s := Finset.range (P.natDegree+1)) (fun i _ => hh i)
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul] at hs
      linarith only [hs, mul_assoc (∑ j ∈ Finset.range (P.natDegree+1), (j : ℝ))
        (Module.finrank ℚ K) (log ((n : ℝ)+1))]

/-- Effective two-term vanishing, the base case of Lemma 2.5, with an alternative
explicit coefficient-height bound. This uses the supplied complex embedding only
for the Cauchy bound on common polynomial zeros. -/
theorem two_term_zero_bound (φ : K →+* ℂ) (P Q : K[X]) (hP : P ≠ 0)
    (a b : Kˣ) (hsep : ¬IsOfFinOrder (a / b)) (n : ℕ)
    (zeroAt : P.eval (n : K) * (a : K)^n + Q.eval (n : K) * (b : K)^n = 0) :
    let κ := logHeight₁ ((a / b : Kˣ) : K)
    let A := evalCost P + evalCost Q
    let B := evalSlope P + evalSlope Q
    0 < κ ∧ (n : ℝ) ≤ max ((P.map φ).cauchyBound : ℝ)
      (2*A/κ + (2*B/κ)*log (1+2*B/κ)+1) := by
  classical
  let base : Kˣ := a / b
  let κ := logHeight₁ (base : K)
  have hk : 0 < κ := by
    by_contra! h
    have inj : Function.Injective (fun j : ℕ => ((base : K)^j)) := by
      intro i j he
      exact (injective_pow_iff_not_isOfFinOrder.mpr hsep) (Units.ext he)
    have bounded := NumberField.finite_setOfPred_logHeight₁_le (K := K) 0
    apply (Set.infinite_range_of_injective inj)
    apply bounded.subset
    rintro _ ⟨j,rfl⟩
    change logHeight₁ ((base : K)^j) ≤ 0
    rw [logHeight₁_pow]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
  refine ⟨hk, ?_⟩
  by_cases hy : P.eval (n : K) = 0
  · apply le_max_of_le_left
    have root : (P.map φ).IsRoot (φ (n : K)) := by simp [Polynomial.IsRoot, hy]
    have h := root.norm_lt_cauchyBound ((Polynomial.map_ne_zero_iff φ.injective).mpr hP)
    exact le_of_lt (by simpa using (show (‖φ (n : K)‖₊ : ℝ) < _ from h))
  · apply le_max_of_le_right
    have eq : ((base : K)^n) = -(Q.eval (n : K)) / P.eval (n : K) := by
      simp only [base, Units.val_div_eq_div_val]
      rw [div_pow]
      apply (div_eq_div_iff (pow_ne_zero _ b.ne_zero) hy).mpr
      linear_combination zeroAt
    have h := congrArg logHeight₁ eq
    rw [logHeight₁_pow, div_eq_mul_inv] at h
    have hside := logHeight₁_mul_le (-(Q.eval (n : K))) ((P.eval (n : K))⁻¹)
    rw [logHeight₁_neg, logHeight₁_inv] at hside
    refine linear_log_threshold _ _ κ ?_ ?_ hk n ?_
    · have nonneg (S : K[X]) : 0 ≤ evalCost S :=
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by
          linarith [Nat.cast_nonneg S.natDegree (α := ℝ)]))) (Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _)
      exact add_nonneg (nonneg _) (nonneg _)
    · unfold evalSlope
      positivity
    · dsimp only [κ]
      nlinarith only [h, hside, eval_estimate P n, eval_estimate Q n]
end SparseRecurrence
