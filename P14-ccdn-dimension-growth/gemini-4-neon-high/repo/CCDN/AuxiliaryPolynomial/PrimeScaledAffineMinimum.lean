/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.PrimeScaledAffineHeight
public import CCDN.AuxiliaryPolynomial.ScalingPrime
import CCDN.AuxiliaryPolynomial.HypersurfaceHeightTransfer
import CCDN.AuxiliaryPolynomial.PrimeScaledAffineAuxiliary
import CCDN.AuxiliaryPolynomial.ScaledHypersurfaceBadPrimes
import CCDN.Height.ScaledHypersurfaceHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def affineMinimumAuxiliaryBound (n d : ℕ) (A B L b : ℝ) : ℝ :=
  hypersurfaceAbsoluteAuxiliaryConstant n *
    (max (affineHeightTransferConstant n) (Real.exp 1) * A *
        (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) *
        min (Real.log L + d * Real.log B + (d : ℝ) ^ 2) ((d : ℝ) ^ 2 * b) *
        B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) /
          L ^ (1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))) +
      (d : ℝ) ^ (1 - 1 / (n + 1 : ℝ)) * Real.log B +
        (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)))

theorem affine_auxiliary_minimum_of_small_constant_coefficient {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree) (hc : f.coeff 0 ≠ 0)
    {B : ℝ} (hB : scalingPrimeRatio ≤ B)
    (hheight : Real.log |(f.coeff 0 : ℝ)| < B / scalingPrimeRatio) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ affineMinimumAuxiliaryBound n f.totalDegree scalingPrimeRatio B
        (integerCoefficientHeight (homogeneousComponent f.totalDegree f) : ℝ)
        (hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree 1 f)) := by
  have hA := scalingPrimeRatio_one_le
  have hB1 : 1 ≤ B := hA.trans hB
  obtain ⟨p, hp, hlo, hhi, hnd⟩ := exists_scaling_prime hB hc hheight
  obtain ⟨g, hg, hgdeg⟩ := prime_scaled_affine_auxiliary f hprim hir hd hp hnd hB1 hhi
  refine ⟨g, hg, hgdeg.trans ?_⟩
  let d := f.totalDegree
  let L := (integerCoefficientHeight (homogeneousComponent d f) : ℝ)
  let b := hypersurfaceBadPrimeFactor (scaledHomogenize d 1 f)
  let T := Real.log L + d * Real.log B + (d : ℝ) ^ 2
  have hL : 1 ≤ L := leading_height_one_le f hir.ne_zero
  have hT : 0 ≤ T := by have := Real.log_nonneg hL; have := Real.log_nonneg hB1; dsimp [T]; positivity
  have hb : 0 ≤ b := hypersurfaceBadPrimeFactor_nonneg _
  have hC := (hypersurfaceAbsoluteAuxiliaryConstant_pos n).le
  by_cases hmin : T ≤ (d : ℝ) ^ 2 * b
  · refine (scaled_hypersurface_auxiliary_bound f hir.ne_zero hd
      (by exact_mod_cast hp.one_lt.le : (1 : ℤ) ≤ p) hA hB1
      (by simpa only [Int.cast_natCast] using hhi) (by simpa only [Int.cast_natCast] using hlo.le)).trans ?_
    unfold affineLogarithmicAuxiliaryBound affineMinimumAuxiliaryBound
    rw [min_eq_left hmin]
    have := le_max_left (affineHeightTransferConstant n) (Real.exp 1)
    gcongr
  · let F := scaledHomogenize d (p : ℤ) f
    let H := (integerCoefficientHeight F : ℝ)
    let Y := (p : ℝ) ^ d * L
    let α := (n + 2 : ℝ) / ((n + 1 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
    let β := 1 / ((n + 1 : ℝ) * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
    let q := 1 / ((n + 1 : ℝ) * d * (d : ℝ) ^ (1 / (n + 1 : ℝ)))
    have hd0 : (0 : ℝ) < d := by dsimp [d]; exact_mod_cast hd
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hYH : Y ≤ H := by simpa only [Int.cast_natCast] using scaledHomogenize_leading_height_lower f (by exact_mod_cast hp.one_lt.le : (1 : ℤ) ≤ p)
    have hYpow : Y ^ q = (p : ℝ) ^ β * L ^ q := by
      simpa only [Nat.cast_add, Nat.cast_one] using scaled_height_rpow (r := n + 1) (by omega) hd hp0 (by linarith)
    have hpow : B ^ α / (p : ℝ) ^ β ≤ scalingPrimeRatio * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) := by
      simpa only [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = n + 2 by ring] using
        affine_scaling_box_power (r := n + 1) (by omega) hd hB1 hA hp0 hlo.le
    have hbad := hypersurfaceBadPrimeFactor_scaledHomogenize_le f hir.ne_zero hp
    have hFbad : 0 ≤ hypersurfaceBadPrimeFactor F := hypersurfaceBadPrimeFactor_nonneg _
    have hmain : (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * hypersurfaceBadPrimeFactor F * B ^ α / H ^ q ≤
        Real.exp 1 * scalingPrimeRatio * (d : ℝ) ^ (2 - 1 / (n + 1 : ℝ)) * ((d : ℝ) ^ 2 * b) *
          B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ))) / L ^ q := calc
      _ ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * hypersurfaceBadPrimeFactor F * B ^ α / Y ^ q :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.rpow_le_rpow (by positivity) hYH (by dsimp [q]; positivity))
      _ ≤ (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * (Real.exp 1 * b) * B ^ α / Y ^ q := by gcongr
      _ = (Real.exp 1 * (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b / L ^ q) * (B ^ α / (p : ℝ) ^ β) := by rw [hYpow]; ring
      _ ≤ (Real.exp 1 * (d : ℝ) ^ (4 - 1 / (n + 1 : ℝ)) * b / L ^ q) *
          (scalingPrimeRatio * B ^ (1 / (d : ℝ) ^ (1 / (n + 1 : ℝ)))) := by gcongr
      _ = _ := by rw [rpow_four_sub_eq_mul_sq hd0 n]; ring
    unfold hypersurfaceAuxiliaryDegreeBound auxDegreeBound auxMainTerm affineMinimumAuxiliaryBound
    rw [min_eq_right (le_of_not_ge hmin)]
    have := le_max_right (affineHeightTransferConstant n) (Real.exp 1)
    refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hmain.trans ?_) le_rfl) le_rfl) hC
    gcongr

end
end CCDN
