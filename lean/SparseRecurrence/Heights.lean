/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
namespace SparseRecurrence
open NumberField Height Real
variable {K : Type*} [Field K] [NumberField K]

lemma height_nat (K : Type*) [Field K] [NumberField K] (M : ℕ) :
    logHeight₁ (M : K) = Module.finrank ℚ K * log M := by
  have fin (w : FinitePlace K) : log⁺ (w (M : K)) = 0 := by
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := w.val) (n := M) (by simp) (map_one _) w.add_le
  rw [NumberField.logHeight₁_eq, finsum_congr fin, finsum_zero, add_zero]
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, log_of_nat_eq_posLog]

private lemma coordinate {ι : ℕ} (x : Fin ι → K) (j i : Fin ι) (hj : x j = 1) :
    logHeight₁ (x i) ≤ logHeight x := by
  rw [logHeight₁_eq_logHeight]
  have eq : ![x i, (1 : K)] = x ∘ ![i,j] := by ext a; fin_cases a <;> simp [hj]
  exact eq ▸ logHeight_comp_le ![i,j] x

/-- Simultaneous integral denominator clearing, with the integer and affine
height bounds of Lemma 2.3(2). Heights in this signature are the relative
logarithmic heights over K, equal to the absolute heights times [K:ℚ]. -/
theorem clear_normalized {r : ℕ} (y : Fin r → K) (j : Fin r) (hj : y j = 1) :
    ∃ M : ℕ, 0 < M ∧ (∀ i, IsIntegral ℤ ((M : K) * y i)) ∧
      log M ≤ (r - 1 : ℕ) * logHeight y ∧
      logHeight (Fin.cons 1 (fun i => (M : K) * y i)) ≤
        Module.finrank ℚ K * log M + logHeight y := by
  classical
  let s := (Finset.univ : Finset (Fin r)).erase j
  let m (i : Fin r) := Algebra.natDenominator (y i)
  let M := ∏ i ∈ s, m i
  have hm (i : Fin r) : 0 < m i := Nat.pos_of_ne_zero
    (((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ (y i))).natDenominator_ne_zero)
  have hM : 0 < M := Finset.prod_pos (fun i _ => hm i)
  refine ⟨M, hM, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · simp [hi, hj, isIntegral_natCast]
    · rw [← nsmul_eq_mul]
      exact Algebra.natDenominator_dvd_iff.mp (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hi, by simp⟩))
  · have h (i : Fin r) : log (m i : ℝ) ≤ logHeight y := by
      apply le_trans _ (coordinate y j i hj)
      rw [logHeight₁_eq_log_mulHeight₁]
      exact log_le_log (Nat.cast_pos.mpr (hm i)) (natDenominator_le_mulHeight₁ _)
    calc log (M : ℝ) = ∑ i ∈ s, log (m i : ℝ) := by
           unfold M
           rw [Nat.cast_prod, Real.log_prod]
           exact fun i _ => (Nat.cast_pos.mpr (hm i)).ne'
         _ ≤ ∑ _i ∈ s, logHeight y := Finset.sum_le_sum (fun i _ => h i)
         _ = _ := by simp [s, Finset.card_erase_of_mem, nsmul_eq_mul]
  · let x : Fin (r+1) → K := Fin.cons (1 : K) y
    let a : Fin (r+1) → K := Fin.cons (1 : K) (fun _ : Fin r => (M : K))
    have hxy : x = y ∘ Fin.cases j id := by ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [x,hj]
    have ha : a = (![M,1] : Fin 2 → K) ∘ Fin.cases 1 (fun _ => 0) := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [a]
    have ha' : logHeight a ≤ Module.finrank ℚ K * log M := by
      rw [ha, ← height_nat K M, logHeight₁_eq_logHeight]
      exact logHeight_comp_le _ _
    have hx : logHeight x ≤ logHeight y := hxy ▸ logHeight_comp_le _ _
    have prod : Fin.cons 1 (fun i => (M : K) * y i) = a * x := by
      ext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [a,x]
    rw [prod]
    exact (logHeight_mul_le a x).trans (add_le_add ha' hx)

/-- General projective coordinates are normalized at any nonzero entry before clearing. -/
theorem clear_projective {r : ℕ} (y : Fin r → K) (hy : y ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ (∀ i, IsIntegral ℤ (s * y i)) ∧
      logHeight (Fin.cons 1 (fun i => s * y i)) ≤
        ((Module.finrank ℚ K : ℝ) * (r - 1 : ℕ) + 1) * logHeight y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  let z := (y j)⁻¹ • y
  have hz : z j = 1 := by simp [z, hj]
  obtain ⟨M,hM,hi,hlog,hheight⟩ := clear_normalized z j hz
  have hscale : logHeight z = logHeight y := logHeight_smul_eq_logHeight y (inv_ne_zero hj)
  refine ⟨(M : K) * (y j)⁻¹, mul_ne_zero (Nat.cast_ne_zero.mpr hM.ne') (inv_ne_zero hj), ?_, ?_⟩
  · simpa [z,mul_assoc] using hi
  · simp only [hscale] at hheight hlog
    have h := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Module.finrank ℚ K) : (0 : ℝ) ≤ _)
    simp only [z, Pi.smul_apply, smul_eq_mul, ← mul_assoc] at hheight
    linarith only [hheight,h]

/-- Explicit inversion of a linear inequality with a logarithmic correction. -/
theorem linear_log_threshold (A B κ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hκ : 0 < κ)
    (n : ℕ) (hn : κ * n ≤ A+B*log (n+1)) :
    (n : ℝ) ≤ 2*A/κ + (2*B/κ)*log (1+2*B/κ) + 1 := by
  rcases hB.eq_or_lt with h | h
  · subst B
    simp only [zero_mul, add_zero] at hn
    have hbound : (n:ℝ) ≤ A/κ := (le_div_iff₀ hκ).mpr (by linarith)
    have hp : 0 ≤ A/κ := div_nonneg hA hκ.le
    simp
    rw [mul_div_assoc]
    linarith
  · let t := 2*B/κ
    have ht : 0 < t := by dsimp [t]; positivity
    have hn1 : (0:ℝ) < n+1 := by positivity
    have hg := log_le_sub_one_of_pos (div_pos hn1 ht)
    rw [log_div hn1.ne' ht.ne'] at hg
    have hlog := log_le_log ht (show t ≤ 1+t by linarith)
    have h' := mul_le_mul_of_nonneg_left (by linarith : log (n+1) ≤ (n+1)/t - 1 + log (1+t)) hB
    have hprod : B * (((n:ℝ)+1)/t) = κ*((n:ℝ)+1)/2 := by dsimp [t]; field_simp
    change (n:ℝ) ≤ 2*A/κ + t*log (1+t) + 1
    have hrel : κ*t = 2*B := by dsimp [t]; field_simp
    apply (le_of_mul_le_mul_left _ hκ)
    have ha : κ*(2*A/κ) = 2*A := by field_simp
    rw [mul_add, mul_add, ha, ← mul_assoc κ t, hrel, mul_one]
    nlinarith only [hn, h', hprod, hB]
end SparseRecurrence
