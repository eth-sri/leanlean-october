/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.PrimeScaledAffineMinimum
import CCDN.AuxiliaryPolynomial.AffineHeightCutoff
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightTransfer
import CCDN.AuxiliaryPolynomial.UnscaledHypersurfaceAuxiliary
import CCDN.Height.ScaledHypersurfaceHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem unscaled_affine_auxiliary_minimum {n k : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree)
    {S B : ℝ} (hS : 1 ≤ S) (hB : 1 ≤ B)
    (hbound : B ≤ S * ((f.totalDegree : ℝ) + 1) ^ k) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ affineMinimumAuxiliaryBound n f.totalDegree
        (Real.exp (Real.log S + (k : ℝ) * (n + 2 : ℝ))) B
        (integerCoefficientHeight (homogeneousComponent f.totalDegree f) : ℝ)
        (hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree 1 f)) := by
  obtain ⟨g, hg, hgdeg⟩ := unscaled_affine_auxiliary f hprim hir hd hB
  refine ⟨g, hg, hgdeg.trans ?_⟩
  let d := f.totalDegree
  let F := scaledHomogenize d 1 f
  let H := (integerCoefficientHeight f : ℝ)
  let L := (integerCoefficientHeight (homogeneousComponent d f) : ℝ)
  let b := hypersurfaceBadPrimeFactor F
  let K := max (affineHeightTransferConstant n) (Real.exp 1)
  let E := Real.exp (Real.log S + (k : ℝ) * (n + 2 : ℝ))
  let T := Real.log L + d * Real.log B + (d : ℝ) ^ 2
  let α := (n + 2 : ℝ) / ((n + 1 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  let β := 1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))
  let q := 1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
  have hd0 : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast hd
  have hL : 1 ≤ L := leading_height_one_le f hir.ne_zero
  have hLH : L ≤ H := by
    simpa only [Int.cast_one, one_pow, one_mul, integerCoefficientHeight_scaledHomogenize_one] using
      scaledHomogenize_leading_height_lower f (h := 1) le_rfl
  have hb : 0 ≤ b := hypersurfaceBadPrimeFactor_nonneg F
  have hF0 : F ≠ 0 := scaledHomogenize_ne_zero d one_ne_zero hir.ne_zero
  have hcoef : (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b / H ^ q ≤
      K * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * min T ((d : ℝ) ^ 2 * b) / L ^ q := by
    rcases le_total T ((d : ℝ) ^ 2 * b) with h | h
    · rw [min_eq_left h]
      have htr := hypersurface_badPrime_height_transfer F hF0
        ((scaledHomogenize_homogeneous (1 : ℤ) f le_rfl).totalDegree hF0) hd hL
        (by simpa only [F, integerCoefficientHeight_scaledHomogenize_one] using hLH)
      have hK0 : 0 ≤ affineHeightTransferConstant n :=
        mul_nonneg (by positivity) (zero_le_one.trans (hypersurfaceHeightConstant_one_le _))
      have hlogL := Real.log_nonneg hL; have hlogB := Real.log_nonneg hB
      calc _ ≤ affineHeightTransferConstant n * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * (Real.log L + (d : ℝ) ^ 2) / L ^ q := by
            simpa only [F, b, H, q, affineHeightTransferConstant, integerCoefficientHeight_scaledHomogenize_one] using htr
        _ ≤ K * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * T / L ^ q := by
            gcongr; exact le_max_left _ _; dsimp [T]; nlinarith
    · rw [min_eq_right h]
      have hK1 : 1 ≤ K := (Real.one_le_exp (by norm_num)).trans (le_max_right _ _)
      calc _ ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b / L ^ q :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow (by linarith) hLH (by dsimp [q]; positivity))
        _ = 1 * ((d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * ((d : ℝ) ^ 2 * b) / L ^ q) := by rw [rpow_four_sub_eq_mul_sq hd0 n]; ring
        _ ≤ K * ((d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * ((d : ℝ) ^ 2 * b) / L ^ q) := by gcongr
        _ = _ := by ring
  have hpow : B ^ α ≤ E * B ^ β := by
    simpa only [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using
      polynomial_box_projective_power_bound (r := n + 1) (by omega) hd hS hB hbound
  have hmain : (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b * B ^ α / H ^ q ≤
      K * E * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * min T ((d : ℝ) ^ 2 * b) * B ^ β / L ^ q := by
    convert mul_le_mul hcoef hpow (Real.rpow_nonneg (by linarith) α)
      ((by have : (0 : ℝ) ≤ H := (by linarith); positivity : (0 : ℝ) ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b / H ^ q).trans hcoef) using 1 <;> ring
  unfold hypersurfaceAuxiliaryDegreeBound auxDegreeBound auxMainTerm affineMinimumAuxiliaryBound
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmain le_rfl) le_rfl) (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le

end
end CCDN
