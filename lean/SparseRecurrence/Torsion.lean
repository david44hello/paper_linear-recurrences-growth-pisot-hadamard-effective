/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import SparseRecurrence.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

@[expose] public section
open NumberField
namespace SparseRecurrence
variable {K : Type*} [Field K] [NumberField K]

/-- The period from the roots of unity has totient at most the field degree. -/
theorem totient_torsion_le_degree (K : Type*) [Field K] [NumberField K] :
    (Units.torsionOrder K).totient ≤ Module.finrank ℚ K := by
  obtain ⟨z,hz⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Units.torsion K)).mp inferInstance
  let f : Units.torsion K →* K := (algebraMap (𝓞 K) K).toMonoidHom.comp
    ((_root_.Units.coeHom _).comp (Units.torsion K).subtype)
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (_root_.Units.val_injective.comp Subtype.val_injective)
  have hroot := (IsPrimitiveRoot.orderOf z).map_of_injective (f := f) hf
  change orderOf z = Units.torsionOrder K at hz
  rw [hz] at hroot
  have irr := Polynomial.cyclotomic.irreducible_rat (n := Units.torsionOrder K) (Units.torsionOrder_pos K)
  simpa only [Nat.lcm_self] using hroot.lcm_totient_le_finrank hroot (by simpa only [Nat.lcm_self] using irr)

/-- Any multiple of the roots-of-unity period produces a torsion-free power subgroup. -/
theorem power_image_torsion_free {K : Type*} [Field K] [NumberField K] (w : ℕ) (hw : Units.torsionOrder K ∣ w) :
    IsMulTorsionFree ((powMonoidHom w : Kˣ →* Kˣ).range) := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro g hne htor
  obtain ⟨u, hu⟩ := g.property
  change u ^ w = g.val at hu
  by_cases hw0 : w = 0
  · apply hne
    apply Subtype.ext
    simpa [hw0] using hu.symm
  obtain ⟨k,hk,hk1⟩ := htor.exists_pow_eq_one
  have hup : IsOfFinOrder u := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨w*k, Nat.mul_pos (Nat.pos_of_ne_zero hw0) hk, ?_⟩
    rw [pow_mul, hu]
    exact congrArg Subtype.val hk1
  have hfu : IsOfFinOrder (u : K) := (_root_.Units.coeHom K).isOfFinOrder hup
  have : NeZero (orderOf (u : K)) := ⟨hfu.orderOf_pos.ne'⟩
  have hdiv := Units.dvd_torsionOrder_of_isPrimitiveRoot (IsPrimitiveRoot.orderOf (u : K))
  have hpow := orderOf_dvd_iff_pow_eq_one.mp (hdiv.trans hw)
  apply hne
  apply Subtype.ext
  rw [← hu]
  exact _root_.Units.ext hpow

/-- Distinct powers in the same field have no torsion ratio. -/
theorem powers_ratio (w : ℕ) (hw : Units.torsionOrder K ∣ w) (a b : Kˣ)
    (h : IsOfFinOrder (a^w / b^w)) : a^w = b^w := by
  let H := (powMonoidHom w : Kˣ →* Kˣ).range
  let z : H := ⟨a^w / b^w, ⟨a/b, div_pow ..⟩⟩
  let : IsMulTorsionFree H := power_image_torsion_free w hw
  have hz : IsOfFinOrder z := by
    obtain ⟨k,hk,hk1⟩ := h.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,Subtype.ext hk1⟩
  exact div_eq_one.mp (congrArg Subtype.val hz.eq_one')
/-- The numerical period bound from Lemma 2.3(1). -/
theorem torsion_period_le (K : Type*) [Field K] [NumberField K] :
    Units.torsionOrder K ≤ 2 * (Module.finrank ℚ K)^2 :=
  (torsion_period_totient _ (Units.torsionOrder_pos K)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (totient_torsion_le_degree K) _))

/-- On a residue class whose recurrence has only one term, one test of the
coefficient decides the d-th-power condition at every index in the class. -/
theorem single_root_class {K : Type*} [Field K] {d w : ℕ} (hd : d ∣ w) (c a : Kˣ) (r n : ℕ) :
    (∃ y : Kˣ, y ^ d = c * a ^ (w*n+r)) ↔ ∃ z : Kˣ, z ^ d = c * a ^ r := by
  obtain ⟨q, rfl⟩ := hd
  have h : c * a ^ (d*q*n+r) = (c * a ^ r) * (a ^ (q*n)) ^ d := by
    rw [pow_add, ← pow_mul, show d*q*n = q*n*d by ac_rfl]
    ac_rfl
  rw [h]
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y/a^(q*n), by rw [div_pow, hy, mul_div_cancel_right ..]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z*a^(q*n), by rw [mul_pow,hz]⟩
end SparseRecurrence
