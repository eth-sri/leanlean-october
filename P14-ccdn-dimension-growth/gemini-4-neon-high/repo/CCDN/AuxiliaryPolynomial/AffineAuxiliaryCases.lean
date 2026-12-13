/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.PrimeScaledAffineMinimum
import CCDN.AuxiliaryPolynomial.AffineHeightCutoff
import CCDN.AuxiliaryPolynomial.HypersurfaceAuxiliaryTheorem
import CCDN.AuxiliaryPolynomial.UnscaledAffineMinimum
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceAuxiliary
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceBadPrimes
import CCDN.Height.ScaledHypersurfaceHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def affineAuxiliaryBoxScale : ℝ := 4 * scalingPrimeRatio ^ 2
def affineAuxiliaryBoxExponent (n : ℕ) : ℕ := 4 * (n + 2) + 2

def affineAuxiliaryComparisonConstant (n : ℕ) : ℝ :=
  max scalingPrimeRatio
    (Real.exp (Real.log affineAuxiliaryBoxScale + (affineAuxiliaryBoxExponent n : ℝ) * (n + 2 : ℝ)))

lemma affineAuxiliaryComparisonConstant_one_le (n : ℕ) : 1 ≤ affineAuxiliaryComparisonConstant n :=
  scalingPrimeRatio_one_le.trans (le_max_left _ _)

theorem affine_auxiliary_minimum_nonzero_constant {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree) (hc : f.coeff 0 ≠ 0)
    {B : ℝ} (hB : 1 ≤ B) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ affineMinimumAuxiliaryBound n f.totalDegree
        (affineAuxiliaryComparisonConstant n) B
        (integerCoefficientHeight (homogeneousComponent f.totalDegree f) : ℝ)
        (hypersurfaceBadPrimeFactor f) := by
  let d := f.totalDegree
  let L := (integerCoefficientHeight (homogeneousComponent d f) : ℝ)
  let b := hypersurfaceBadPrimeFactor (scaledHomogenize d 1 f)
  have hL : 1 ≤ L := leading_height_one_le f hir.ne_zero
  have hb : 0 ≤ b := hypersurfaceBadPrimeFactor_nonneg _
  have hb' : b ≤ hypersurfaceBadPrimeFactor f := hypersurfaceBadPrimeFactor_unscaledHomogenize_le f hir.ne_zero
  have hA : 1 ≤ affineAuxiliaryComparisonConstant n := affineAuxiliaryComparisonConstant_one_le n
  have hK : 0 ≤ max (affineHeightTransferConstant n) (Real.exp 1) := (Real.exp_pos 1).le.trans (le_max_right _ _)
  have hC := (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le
  have hlogL := Real.log_nonneg hL; have hlogB := Real.log_nonneg hB
  have hmono {A₁ A₂ b₁ b₂ : ℝ} (h1 : A₁ ≤ A₂) (h2 : 0 ≤ A₂) (h3 : 0 ≤ b₁) (h4 : b₁ ≤ b₂) :
      affineMinimumAuxiliaryBound n d A₁ B L b₁ ≤ affineMinimumAuxiliaryBound n d A₂ B L b₂ := by
    unfold affineMinimumAuxiliaryBound
    have : 0 ≤ min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b₁) := by positivity
    gcongr
  by_cases hsmall : B ≤ affineAuxiliaryBoxScale * ((d : ℝ) + 1) ^ affineAuxiliaryBoxExponent n
  · obtain ⟨g, hg, hgdeg⟩ := unscaled_affine_auxiliary_minimum f hprim hir hd
      (by have := scalingPrimeRatio_one_le; unfold affineAuxiliaryBoxScale; nlinarith) hB hsmall
    exact ⟨g, hg, hgdeg.trans (hmono (le_max_right _ _) (by linarith) hb hb')⟩
  · have hBA : scalingPrimeRatio ≤ B := by
      have := scalingPrimeRatio_one_le
      have hS : scalingPrimeRatio ≤ affineAuxiliaryBoxScale := by unfold affineAuxiliaryBoxScale; nlinarith
      have hpow : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ affineAuxiliaryBoxExponent n := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
      exact (hS.trans (le_mul_of_one_le_right (by linarith) hpow)).trans (le_of_not_ge hsmall)
    by_cases hheight : Real.log |(f.coeff 0 : ℝ)| < B / scalingPrimeRatio
    · obtain ⟨g, hg, hgdeg⟩ := affine_auxiliary_minimum_of_small_constant_coefficient f hprim hir hd hc hBA hheight
      exact ⟨g, hg, hgdeg.trans (hmono (le_max_left _ _) (by linarith) hb hb')⟩
    · rcases affine_coefficient_height_dichotomy f hir.ne_zero hprim hB with hh | ⟨g, hg, hgdeg⟩
      · have hcoef := Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hc)) (coefficient_abs_le_integerCoefficientHeight f 0)
        exact (hsmall (affine_coefficient_height_cutoff (n + 2) d scalingPrimeRatio_one_le hB
          ((le_of_not_gt hheight).trans (hcoef.trans hh)))).elim
      · refine ⟨g, hg, (by exact_mod_cast hgdeg : (g.totalDegree : ℝ) ≤ d).trans ?_⟩
        unfold affineMinimumAuxiliaryBound
        have : 0 ≤ hypersurfaceBadPrimeFactor f := hypersurfaceBadPrimeFactor_nonneg f
        have hmin : 0 ≤ min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * hypersurfaceBadPrimeFactor f) := by positivity
        exact ((le_rpow_four_sub_inv hd).trans (le_add_of_nonneg_left (by positivity))).trans
          (le_mul_of_one_le_left (by positivity) (hypersurfaceAbsoluteAuxiliaryConstant_one_le n))

end
end CCDN
