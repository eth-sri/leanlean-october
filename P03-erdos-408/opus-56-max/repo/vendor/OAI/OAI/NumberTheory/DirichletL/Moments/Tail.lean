module

public import OAI.NumberTheory.DirichletL.Moments.Smooth

public section

namespace OAI

open scoped Classical

local notation "O" => ActualEisensteinCubic.O

namespace SevenEighths.CenteredMomentTail

open ConcreteTraceCRT CenteredMomentCommonSupport CenteredMomentCorrelation CenteredMomentSupportedCorrelation

theorem actualCorrelation_norm_le (u v : O)
    (hu : CanonicalQuadraticSieve.Supported (Ideal.span {u}))
    (hv : CanonicalQuadraticSieve.Supported (Ideal.span {v})) (j) :
    ‖actualCorrelation u v hu hv j‖ ≤
      Ideal.absNorm (Ideal.span {u}) * Ideal.absNorm (Ideal.span {v}) := by
  let := finite_quotient_span (supported_element_ne_zero u hu)
  let := finite_quotient_span (supported_element_ne_zero v hv)
  let : Fintype (Residue u) := Fintype.ofFinite _
  let : Fintype (Residue v) := Fintype.ofFinite _
  unfold actualCorrelation
  exact show ‖fullModulusCorrelation u v (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supportedModulusCharacter u hu) (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supportedModulusCharacter v hv) j‖ ≤ (Ideal.absNorm (Ideal.span {u}) : ℝ) * (Ideal.absNorm (Ideal.span {v}) : ℝ) by
      unfold fullModulusCorrelation fullCorrelation
      calc
        _ ≤ _ := norm_sum_le _ _
        _ ≤ ∑ _x : Residue u, ∑ _y : Residue v, 1 := by
          apply Finset.sum_le_sum
          intro x hx
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro y hy
          split_ifs
          · rw [norm_mul, norm_star]
            exact (mul_le_of_le_one_left (norm_nonneg _)
              (QuadraticInitialBound.norm_finite_character_le_one (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supportedModulusCharacter u hu) x)).trans
              (QuadraticInitialBound.norm_finite_character_le_one (OAI.SevenEighths.CenteredMomentSupportedCorrelation.supportedModulusCharacter v hv) y)
          · simp
        _ = _ := by
          simp [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
