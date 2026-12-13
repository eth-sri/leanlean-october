/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber

/-! Two-torsion ideal classes and their integral square generators. -/

@[expose] public section
namespace CCDN
noncomputable section
open scoped NumberField nonZeroDivisors Real

lemma ideal_class_eq_of_square_generators_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    (I J : (Ideal R)⁰) {β γ : R}
    (hI : (I : Ideal R) ^ 2 = Ideal.span {β})
    (hJ : (J : Ideal R) ^ 2 = Ideal.span {γ}) (hβγ : β = γ) :
    ClassGroup.mk0 I = ClassGroup.mk0 J := by
  have hpow : (I : Ideal R) ^ 2 = (J : Ideal R) ^ 2 := by rw [hI, hJ, hβγ]
  have hIJ : I = J := Subtype.ext <| le_antisymm
    (Ideal.le_of_dvd ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)).mp (by rw [hpow])))
    (Ideal.le_of_dvd ((UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by norm_num : (2 : ℕ) ≠ 0)).mp (by rw [hpow])))
  rw [hIJ]

variable (K : Type*) [Field K] [NumberField K]

def classGroupTwoTorsion : Subgroup (ClassGroup (𝓞 K)) := (powMonoidHom 2).ker

omit [NumberField K] in
@[simp] lemma mem_classGroupTwoTorsion (c : ClassGroup (𝓞 K)) :
    c ∈ classGroupTwoTorsion K ↔ c ^ 2 = 1 := Iff.rfl

def classGroupTwoTorsionCard : ℕ := Nat.card (classGroupTwoTorsion K)

lemma classGroupTwoTorsionCard_le_classNumber :
    classGroupTwoTorsionCard K ≤ NumberField.classNumber K := by
  classical
  simpa [classGroupTwoTorsionCard, NumberField.classNumber, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_injective (fun c : classGroupTwoTorsion K => (c : ClassGroup (𝓞 K))) Subtype.val_injective

lemma generator_absolute_norm_of_ideal_square (I : Ideal (𝓞 K)) {β : 𝓞 K}
    (hI : I ^ 2 = Ideal.span {β}) : (Algebra.norm ℤ β).natAbs = Ideal.absNorm I ^ 2 := by
  rw [← Ideal.absNorm_span_singleton, ← hI, map_pow]

theorem exists_two_torsion_integral_square_representative (c : classGroupTwoTorsion K) :
    ∃ I : (Ideal (𝓞 K))⁰, ∃ β : 𝓞 K,
      ClassGroup.mk0 I = c ∧ β ≠ 0 ∧ (I : Ideal (𝓞 K)) ^ 2 = Ideal.span {β} ∧
      (Algebra.norm ℤ β).natAbs = Ideal.absNorm (I : Ideal (𝓞 K)) ^ 2 ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤
        (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
          ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K *
            Real.sqrt |NumberField.discr K|) := by
  obtain ⟨I, hIc, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le c.1
  obtain ⟨β, hβ, hIβ⟩ := show ∃ β : 𝓞 K, β ≠ 0 ∧ (I : Ideal (𝓞 K)) ^ 2 = Ideal.span {β} by
    simpa only [pow_two] using ClassGroup.mk0_eq_mk0_inv_iff.mp
      (eq_inv_iff_mul_eq_one.mpr (by simpa only [mem_classGroupTwoTorsion, pow_two, hIc] using c.2))
  exact ⟨I, β, hIc, hβ, hIβ, generator_absolute_norm_of_ideal_square K _ hIβ, hInorm⟩

end
end CCDN
