/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ClassGroup.TwoTorsion
import CCDN.ClassGroup.SubfieldDescent
import CCDN.ClassGroup.DiscriminantPrimeIdealCover
import CCDN.ClassGroup.Ordinary
import CCDN.ClassGroup.PrimeFactorSubpower
import CCDN.ForMathlib.FieldTheory

/-! # Two-torsion in number fields (CCDN Theorem 6)

Only classes with a square generator in a proper subfield can escape
the signed norm curve bound. For these classes, descent and the *crude*
box count downstairs already suffice, with room to spare in the exponent. -/

@[expose] public section
namespace CCDN
noncomputable section
open NumberField Module IntermediateField
open scoped NumberField IntermediateField nonZeroDivisors
universe u

private lemma crude_class_bound (F : Type*) [Field F] [NumberField F] :
    (classGroupTwoTorsionCard F : ℝ) ≤ latticeCost (finrank ℚ F) * Real.sqrt |(discr F : ℝ)| := by
  classical
  obtain ⟨β, hi, hb⟩ := exists_injective_balanced_two_torsion_generators F
  rw [classGroupTwoTorsionCard, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ hi]
  apply balanced_box_card
  intro x hx w
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  apply ((hb i).2.1 w).le.trans
  gcongr; norm_num

private lemma exceptional_count (K : Type*) [Field K] [NumberField K]
    {I : Type*} (s : Finset I) (f : I → IntermediateField ℚ K)
    (J : I → (Ideal (𝓞 K))⁰) (hi : Function.Injective fun i => ClassGroup.mk0 (J i))
    (h : ∀ i ∈ s, ¬Odd (finrank (f i) K))
    (hj : ∀ i, ∃ x : 𝓞 K, (x : K) ∈ f i ∧ (J i : Ideal (𝓞 K))^2 = Ideal.span {x})
    {n : ℕ} (hd : finrank ℚ K = n) (hn : 3 ≤ n) {M C : ℝ} (hM : 0 < M) (hC : 0 < C)
    (hm : ∀ m ∈ Finset.Icc 1 n, latticeCost m ≤ M)
    (hc : ∀ d : ℕ, 1 ≤ d → (2 : ℝ)^(n * d.primeFactors.card) ≤ C * (d:ℝ)^(1 / 12 : ℝ)) :
    (s.card : ℝ) ≤ (2^n * M * C) * |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n:ℝ))) *
      (Real.log |(discr K : ℝ)|)^(1 - n%2) := by
  classical
  let D := |(discr K : ℝ)|
  have hD : 1 ≤ D := one_le_abs_discr K
  have hlog : 1 ≤ Real.log D := one_le_log_abs_discr K (by omega)
  have : Finite (IntermediateField ℚ K) := Field.finite_intermediateField_of_exists_primitive_element ℚ K (Field.exists_primitive_element ℚ K)
  have hsub : ((s.image f).card : ℝ) ≤ 2^n := by
    rw [← hd]
    exact_mod_cast ((s.image f).card_le_natCard.trans (card_le_two_pow_finrank ℚ K))
  apply le_trans (b := 2^n * (M * D^(1/4:ℝ) * (C * D^(1/12:ℝ))))
  · apply count_by_fibers s f hsub (by positivity)
    intro F hF
    have ht : 2 ≤ finrank F K := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hF
      have := Nat.not_odd_iff.mp (h i hi)
      have : 0 < finrank (f i) K := finrank_pos
      omega
    let U := s.filter fun i => f i = F
    have hu (i : U) : ∃ x : 𝓞 F, (J i : Ideal (𝓞 K))^2 = Ideal.span {algebraMap (𝓞 F) (𝓞 K) x} := by
      obtain ⟨x, hx, he⟩ := hj i
      rw [(Finset.mem_filter.mp i.property).2] at hx
      let y : F := ⟨x, hx⟩
      have hy : IsIntegral ℤ y := (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := K)).mp
        x.isIntegral_coe
      exact ⟨⟨y, hy⟩, he⟩
    have hcard := subfield_square_classes_card K F (fun i : U => J i)
      (fun _ _ e => Subtype.ext (hi e)) hu
    rw [hd, Fintype.card_coe] at hcard
    apply (Nat.cast_le (α := ℝ) |>.mpr hcard).trans
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hc' := hc _ (numberField_discriminant_natAbs_pos K)
    rw [numberField_discriminant_natAbs_cast] at hc'
    apply mul_le_mul _ hc' (by positivity) (by positivity)
    apply (crude_class_bound F).trans
    apply mul_le_mul (hm _ (Finset.mem_Icc.mpr ⟨finrank_pos,
      hd ▸ Nat.le_of_dvd finrank_pos (finrank_dvd_finrank_right ℚ F K)⟩)) _
      (by positivity) hM.le
    have he : |(discr F : ℝ)|^2 ≤ D := by
      unfold D
      rw [← numberField_discriminant_natAbs_cast, ← numberField_discriminant_natAbs_cast]
      exact_mod_cast ((Nat.pow_le_pow_right (numberField_discriminant_natAbs_pos F) ht).trans
        (absolute_discriminant_power_le K F))
    have h' := Real.rpow_le_rpow (by positivity) he (by norm_num : (0:ℝ) ≤ 1/4)
    rwa [← Real.rpow_natCast_mul (abs_nonneg _), show (↑(2:ℕ):ℝ)*(1/4)=1/2 by norm_num,
      ← Real.sqrt_eq_rpow] at h'
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog))
  have ht : (1/4:ℝ)+1/12 ≤ 1/2 - 1/(2*(n:ℝ)) := by
    have : (3:ℝ) ≤ n := by exact_mod_cast hn
    field_simp; linarith
  have he := Real.rpow_le_rpow_of_exponent_le hD ht
  rw [Real.rpow_add (by positivity)] at he
  convert mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2^n * M * C by positivity) using 1
  ring

/-- The full class-group application, including the logarithmic exponent
specified by the parity of the field degree. -/
theorem classGroup_two_torsion_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type u) [Field K] [NumberField K], Module.finrank ℚ K = n →
        (classGroupTwoTorsionCard K : ℝ) ≤
          C * |(discr K : ℝ)| ^ (1 / 2 - 1 / (2 * (n : ℝ))) *
            (Real.log |(discr K : ℝ)|) ^ (1 - n % 2) := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc 1 n) latticeCost
    ⟨n, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
  obtain ⟨C, hC, hc⟩ := two_pow_primeFactors_subpower n (by norm_num : (0:ℝ) < 1/12)
  have hM := latticeCost_pos m (Finset.mem_Icc.mp hm).1
  have := latticeCost_pos n (by omega)
  have := planeCurveConstant_pos
  refine ⟨latticeCost n * (8 * planeCurveConstant * n^4) / 3 + 2^n * latticeCost m * C,
    by positivity, ?_⟩
  intro K _ _ hd
  obtain ⟨β, hb, hβ⟩ := exists_injective_balanced_two_torsion_generators K
  choose J hJ hs hnorm using fun i => (hβ i).2.2
  let f i := ℚ⟮(β i : K)⟯
  let p i := Odd (finrank (f i) K)
  rw [classGroupTwoTorsionCard, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_filter_add_card_filter_not p, Nat.cast_add, add_mul, add_mul]
  apply add_le_add
  · exact ordinary_count K _ β hb _ hnorm hd hn (fun i w => hd ▸ (hβ i).2.1 w)
      (fun _ h => (Finset.mem_filter.mp h).2)
  apply exceptional_count K _ f J _ (fun _ h => (Finset.mem_filter.mp h).2)
    (fun i => ⟨β i, mem_adjoin_simple_self ℚ _, hs i⟩) hd hn hM hC hmax hc
  intro i j e
  exact Subtype.ext ((hJ i).symm.trans (e.trans (hJ j)))

end
end CCDN
