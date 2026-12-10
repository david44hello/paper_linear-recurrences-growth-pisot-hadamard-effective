/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.GroupTheory.Coset.Card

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

private lemma sum_period {ι : Type*} [Fintype ι] (P : ι → R[X]) (b : ι → R)
    (D : ℕ) (I : Ideal R) (hI : I = Ideal.span {(D : R)}) (hne : I ≠ 0)
    (n : ℕ) (hn : cutoff I ≤ n) :
    ((D : R) ∣ ∑ i, (P i).eval ((n + period D I : ℕ) : R) * b i ^ (n + period D I)) ↔
    ((D : R) ∣ ∑ i, (P i).eval (n : R) * b i ^ n) := by
  classical
  let f := normalizedFactors I
  let T := period D I
  have hDT : D ∣ T := Nat.dvd_lcm_left .. 
  have hdmem : (D : R) ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton _)
  have eqAt (p : HeightOneSpectrum R) :
      let J := p.asIdeal ^ f.count p.asIdeal
      Ideal.Quotient.mk J (∑ i, (P i).eval ((n+T : ℕ) : R) * b i ^ (n+T)) =
      Ideal.Quotient.mk J (∑ i, (P i).eval (n : R) * b i ^ n) := by
    dsimp only
    let e := f.count p.asIdeal
    let J := p.asIdeal ^ e
    let π := Ideal.Quotient.mk J
    change π _ = π _
    by_cases he : e = 0
    · have hj : J = ⊤ := by simp [J, he, Ideal.one_eq_top]
      have : Subsingleton (R ⧸ J) := Ideal.Quotient.subsingleton_iff.mpr hj
      exact Subsingleton.elim _ _
    have hp : p.asIdeal ∈ f.toFinset := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero he))
    have hpow : p.maxPowDividing I = J := p.maxPowDividing_eq_pow_multiset_count hne
    have hIJ : I ≤ J := by
      calc I = ⨅ v : HeightOneSpectrum R, v.maxPowDividing I := (Ideal.iInf_maxPowDividing_eq hne).symm
           _ ≤ p.maxPowDividing I := iInf_le _ p
           _ = J := hpow
    have hcast : π (T : R) = 0 := by
      obtain ⟨t,ht⟩ := hDT
      rw [ht, Nat.cast_mul, map_mul, show π (D : R) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hIJ hdmem), zero_mul]
    have hpoly (i : ι) : π ((P i).eval ((n+T : ℕ) : R)) = π ((P i).eval (n : R)) := by
      rw [← Polynomial.eval_map_apply, ← Polynomial.eval_map_apply]
      rw [Nat.cast_add, map_add, hcast, add_zero]
    have hbase (i : ι) : π (b i) ^ (n + T) = π (b i) ^ n := by
      by_cases hb : b i ∈ p.asIdeal
      · have hen : e ≤ n := (Finset.le_sup (f := fun q => f.count q) hp).trans hn
        have nil : π (b i) ^ n = 0 := by
          rw [← map_pow]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_pow_right hen (Ideal.pow_mem_pow hb n))
        rw [pow_add, nil, zero_mul]
      · obtain ⟨u, hu⟩ := Ideal.Quotient.isUnit_mk_pow_of_notMem (n := e) p.asIdeal hb
        have hper : Nat.card (R ⧸ J)ˣ ∣ T :=
          (Finset.dvd_lcm hp).trans (Nat.dvd_lcm_right ..)
        have hunit : u ^ T = 1 := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_natCard u).trans hper)
        have huT : (π (b i)) ^ T = 1 := by
          rw [show π (b i) = (u : R ⧸ J) from hu.symm]
          simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hunit
        rw [pow_add, huT, mul_one]
    simp only [map_sum, map_mul, map_pow, hpoly, hbase]
  have member (x : R) : (D : R) ∣ x ↔ ∀ p : HeightOneSpectrum R,
      Ideal.Quotient.mk (p.asIdeal ^ f.count p.asIdeal) x = 0 := by
    rw [← Ideal.mem_span_singleton, ← hI]
    nth_rw 1 [← Ideal.iInf_maxPowDividing_eq hne]
    simp only [Submodule.mem_iInf, Ideal.Quotient.eq_zero_iff_mem,
      HeightOneSpectrum.maxPowDividing_eq_pow_multiset_count _ hne, f]
  rw [member, member]
  exact forall_congr' fun p => (eqAt p) ▸ Iff.rfl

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
  classical
  dsimp only
  let I := Ideal.span ({(D : R)} : Set R)
  let m := cutoff I
  let T := period D I
  let A := fun n : ℕ => ∑ i, (P i).eval (n : R) * b i ^ n
  have hI : I ≠ 0 := by
    simpa [I, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot] using (Nat.cast_ne_zero.mpr hD.ne' : (D : R) ≠ 0)
  have pos : 0 < T := by
    apply Nat.pos_of_ne_zero
    apply Nat.lcm_ne_zero hD.ne'
    apply Finset.lcm_ne_zero_iff.mpr
    intro p hp
    have hprime := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
    have : Finite (R ⧸ p ^ (normalizedFactors I).count p) :=
      Ring.HasFiniteQuotients.finiteQuotient (pow_ne_zero _ hprime.ne_zero)
    exact Nat.card_pos.ne'
  refine ⟨pos, fun n => ?_⟩
  change (D : R) ∣ A n ↔ (D : R) ∣ A (if n < m then n else m + (n-m) % T)
  split_ifs with hn
  · rfl
  let test := fun j : ℕ => (D : R) ∣ A (m + j)
  have per : Function.Periodic test T := by
    intro j
    apply propext
    simpa only [test, A, ← Nat.add_assoc] using sum_period P b D I rfl hI (m+j) (by dsimp [m]; omega)
  have h := per.map_mod_nat (n-m)
  change test ((n-m) % T) = test (n-m) at h
  dsimp only [test] at h
  rwa [Nat.add_sub_of_le (Nat.le_of_not_gt hn), eq_comm, eq_iff_iff] at h
end SparseRecurrence
