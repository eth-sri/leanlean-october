module

public import OAI.NumberTheory.DirichletL.Moments.FirstMixedChild
public import OAI.NumberTheory.DirichletL.Moments.FirstMixedNormalizationActual

public section

namespace OAI.SevenEighths.CenteredMomentFirstMixedExceptionalCap

open CompletedGauss CenteredMomentFirstMixedAllowance CenteredMomentFirstPhysicalSource CenteredMomentFirstExceptionalPrefactor CenteredMomentSecondHeightFamily

local notation "O"=>HeckeFamily.O

lemma fixed_presentation_log_nonneg (Z)(hZ:1<Z):0≤Real.logb Z fixedPresentationCost :=by
  have h₁:1≤((Ideal.span {fixedBadMask}).absNorm:ℝ):=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr fixedBadMask_ne_zero))
  have h₂:(1:ℝ)≤ (Ideal.span {(72:O)}).absNorm :=by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Ideal.absNorm_eq_zero_iff.not.mpr (Ideal.span_singleton_eq_bot.not.mpr (by norm_num)))
  apply Real.logb_nonneg hZ
  unfold fixedPresentationCost
  nlinarith

lemma extracted_allowance_eq (C D:Ideal O)(hC:C≠0)(hD:D≠0)
    (hCD:primeSupport C=primeSupport D)(Z):extractedAllowance C D Z=allowance C D Z :=by
  simp only [extractedAllowance,allowance,commonPart_of_equal_support C D hC hCD,
    commonPart_of_equal_support D C hD hCD.symm]
