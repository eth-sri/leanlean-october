/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.AffineAuxiliaryCases
import CCDN.AuxiliaryPolynomial.AffineAuxiliaryTranslationBound
import CCDN.AuxiliaryPolynomial.AffineBadPrimeTranslation
import CCDN.AuxiliaryPolynomial.AffineLeadingTranslation
import CCDN.AuxiliaryPolynomial.AffineTranslationCount
import CCDN.Height.ScaledHypersurfaceHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def affineAuxiliaryDegreeExpression (n d : ℕ) (B L b : ℝ) : ℝ :=
  (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
      min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) *
      B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) /
        L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) +
    (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B +
      (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))

def affineHypersurfaceAuxiliaryConstant (n : ℕ) : ℝ :=
  (2 * Real.exp ((n : ℝ) + 2)) * hypersurfaceAbsoluteAuxiliaryConstant n *
    (max (affineHeightTransferConstant n) (Real.exp 1) *
      affineAuxiliaryComparisonConstant n + 1)

lemma affineHypersurfaceAuxiliaryConstant_pos (n : ℕ) :
    0 < affineHypersurfaceAuxiliaryConstant n := by
  have : 0 ≤ max (affineHeightTransferConstant n) (Real.exp 1) := (Real.exp_pos 1).le.trans (le_max_right _ _)
  have := zero_le_one.trans (affineAuxiliaryComparisonConstant_one_le n)
  have := hypersurfaceAbsoluteAuxiliaryConstant_pos n
  unfold affineHypersurfaceAuxiliaryConstant; positivity

theorem affine_hypersurface_auxiliary {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree) {B : ℝ} (hB : 1 ≤ B) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ affineHypersurfaceAuxiliaryConstant n *
        affineAuxiliaryDegreeExpression n f.totalDegree B
          (integerCoefficientHeight (homogeneousComponent f.totalDegree f) : ℝ)
          (hypersurfaceBadPrimeFactor f) := by
  let d := f.totalDegree
  let L := (integerCoefficientHeight (homogeneousComponent d f) : ℝ)
  let b := hypersurfaceBadPrimeFactor f
  let A := affineAuxiliaryComparisonConstant n
  have hA : 0 ≤ A := zero_le_one.trans (affineAuxiliaryComparisonConstant_one_le n)
  have hL : 1 ≤ L := leading_height_one_le f hir.ne_zero
  have hb : 0 ≤ b := hypersurfaceBadPrimeFactor_nonneg f
  obtain ⟨a, ha, hc⟩ := exists_bounded_affine_translation_nonzero_constant f hir.ne_zero
  let t := affineTranslation ℤ a f
  have htd : t.totalDegree = d := affineTranslation_totalDegree a f
  obtain ⟨g, hg, hgdeg⟩ := affine_auxiliary_minimum_nonzero_constant t (hprim.translate_affine a)
    ((affineTranslation_irreducible_iff a f).mpr hir) (htd ▸ hd) hc (B := B + d) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨G, hG, hGdeg⟩ := affine_auxiliary_translation_transport f g a (B := B) (D := d) hg fun j => by
    rw [abs_of_nonneg (by exact_mod_cast (ha j).1)]; exact_mod_cast (ha j).2
  refine ⟨G, hG, ?_⟩
  rw [affineTranslation_leading_homogeneousComponent, htd] at hgdeg
  have htle : (g.totalDegree : ℝ) ≤ affineMinimumAuxiliaryBound n d A (B + d) L b := by
    simpa only [t, hypersurfaceBadPrimeFactor_affineTranslation] using hgdeg
  rw [hGdeg]
  refine (htle.trans (affineMinimumAuxiliaryBound_translation hd hA hB hL hb)).trans ?_
  have hK : 0 ≤ max (affineHeightTransferConstant n) (Real.exp 1) * A :=
    mul_nonneg ((Real.exp_pos 1).le.trans (le_max_right _ _)) hA
  have hlogL := Real.log_nonneg hL; have hlogB := Real.log_nonneg hB
  let M := (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) *
      B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) / L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ))))
  let E := (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B + (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ))
  have hmin : 0 ≤ min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) := by positivity
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show max (affineHeightTransferConstant n) (Real.exp 1) * A * M + E ≤
      (max (affineHeightTransferConstant n) (Real.exp 1) * A + 1) * (M + E) by nlinarith [mul_nonneg hK hE])
      (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le) (show 0 ≤ 2 * Real.exp ((n : ℝ) + 2) by positivity)
  unfold affineMinimumAuxiliaryBound affineHypersurfaceAuxiliaryConstant affineAuxiliaryDegreeExpression
  dsimp only [M, E, A] at hh ⊢; convert hh using 1 <;> ring

end
end CCDN
