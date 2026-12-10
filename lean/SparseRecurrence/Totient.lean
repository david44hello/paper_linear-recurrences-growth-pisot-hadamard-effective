/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section
namespace SparseRecurrence
private def twoFactor (n : ℕ) : ℕ :=
  if 2 ∣ n then 2 else 1

private lemma twoFactor_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    twoFactor a * twoFactor b = twoFactor (a * b) := by
  unfold twoFactor
  by_cases ha : 2 ∣ a <;> by_cases hb : 2 ∣ b
  · exfalso
    have h2 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha hb
    rw [show Nat.gcd a b = 1 from h] at h2
    have hle : 2 ≤ 1 := Nat.le_of_dvd (by omega) h2
    omega
  · have hab : 2 ∣ a * b := Nat.dvd_trans ha (Nat.dvd_mul_right a b)
    simp [ha, hb, hab]
  · have hab : 2 ∣ a * b := Nat.dvd_trans hb (Nat.dvd_mul_left b a)
    simp [ha, hb, hab]
  · have hab : ¬ 2 ∣ a * b := by
      intro hmul
      cases Nat.prime_two.dvd_mul.mp hmul with
      | inl h1 => exact ha h1
      | inr h2 => exact hb h2
    simp [ha, hb, hab]

private lemma prime_pow_bound {p : ℕ} (hp : p.Prime) (m : ℕ) :
    p ^ (m + 1) ≤ twoFactor (p ^ (m + 1)) * (p ^ (m + 1)).totient ^ 2 := by
  have hpow : 1 ≤ p ^ m := by
    induction m with
    | zero => exact Nat.le_refl 1
    | succ k ih =>
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul ih hp.pos
  rw [Nat.totient_prime_pow_succ hp m]
  by_cases hp2 : p = 2
  · subst hp2
    have hdvd : 2 ∣ 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      exact Nat.dvd_mul_left 2 (2 ^ m)
    unfold twoFactor
    simp only [hdvd, ↓reduceIte, show 2 - 1 = 1 from rfl, Nat.mul_one]
    calc
      2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      _ = 2 * (2 ^ m * 1) := by rw [Nat.mul_one, Nat.mul_comm]
      _ ≤ 2 * (2 ^ m * 2 ^ m) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2 ^ m) hpow)
      _ = 2 * (2 ^ m) ^ 2 := by rw [Nat.pow_two]
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have h1 : p ≤ 2 * (p - 1) := by omega
    have h2 : 2 * (p - 1) ≤ (p - 1) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) (by omega)
    have hsq : p ≤ (p - 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_trans h1 h2
    have htf : 1 ≤ twoFactor (p ^ (m + 1)) := by
      by_cases h : 2 ∣ p ^ (m + 1) <;> simp [twoFactor, h]
    calc
      p ^ (m + 1) = p ^ m * p := Nat.pow_succ p m
      _ ≤ p ^ m * (p - 1) ^ 2 := Nat.mul_le_mul_left (p ^ m) hsq
      _ = (p ^ m * 1) * (p - 1) ^ 2 := by rw [Nat.mul_one]
      _ ≤ (p ^ m * p ^ m) * (p - 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)
      _ = (p ^ m) ^ 2 * (p - 1) ^ 2 := by simp only [pow_two]
      _ = (p ^ m * (p - 1)) ^ 2 := (Nat.mul_pow (p ^ m) (p - 1) 2).symm
      _ = 1 * (p ^ m * (p - 1)) ^ 2 := (Nat.one_mul _).symm
      _ ≤ twoFactor (p ^ (m + 1)) * (p ^ m * (p - 1)) ^ 2 :=
        Nat.mul_le_mul_right _ htf

private lemma torsion_period_totient_aux (n : ℕ) (_hn : 0 < n) :
    n ≤ twoFactor n * n.totient ^ 2 := by
  refine Nat.recOnPosPrimePosCoprime (motive := fun k => k ≤ twoFactor k * k.totient ^ 2) ?_ ?_ ?_ ?_ n
  · intro p k hp hk
    cases k with
    | zero => omega
    | succ k => exact prime_pow_bound hp k
  · exact Nat.zero_le _
  · decide
  · intro a b _ _ hab ha hb
    calc
      a * b ≤ (twoFactor a * a.totient ^ 2) * (twoFactor b * b.totient ^ 2) :=
        Nat.mul_le_mul ha hb
      _ = (twoFactor a * twoFactor b) * (a.totient ^ 2 * b.totient ^ 2) := by ac_rfl
      _ = twoFactor (a * b) * (a * b).totient ^ 2 := by
        rw [twoFactor_mul_of_coprime hab, Nat.totient_mul hab, Nat.mul_pow]

theorem torsion_period_totient (n : ℕ) (hn : 0 < n) : n ≤ 2 * n.totient ^ 2 := by
  have htf : twoFactor n ≤ 2 := by
    by_cases h : 2 ∣ n <;> simp [twoFactor, h]
  exact Nat.le_trans (torsion_period_totient_aux n hn) (Nat.mul_le_mul_right _ htf)

end SparseRecurrence
