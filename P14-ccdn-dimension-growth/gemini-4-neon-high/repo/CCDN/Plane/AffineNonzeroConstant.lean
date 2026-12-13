/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.AuxiliaryPolynomial.ScalingPrime
public import CCDN.Determinant.HeightDeterminant
public import CCDN.Height.CountingHypotheses
public import CCDN.Height.PrimitiveIntegerPolynomial
public import CCDN.Statements
import CCDN.Plane.AffineBoxRanges
import CCDN.Plane.ScaledBoxExponent
import CCDN.Plane.UnscaledModelCount

/-! Combining the scaling-prime, large-coefficient and small-box branches for nonzero constant term. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Real

abbrev affineSmallBoxScale : ℝ := (12 * scalingPrimeRatio) ^ 2

private lemma affineSmallBoxScale_one_le : 1 ≤ affineSmallBoxScale := by
  have := scalingPrimeRatio_one_le; nlinarith

def affineNonzeroConstantBound (C : ℝ) : ℝ :=
  (38 + 8 * Real.exp (heightDeterminantError C + 20) +
    2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 * Real.exp 2 * scalingPrimeRatio) +
  (Real.log affineSmallBoxScale + 6 + 2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 *
    Real.exp (2 * Real.log affineSmallBoxScale + 6))

lemma affineNonzeroConstantBound_pos (C : ℝ) : 0 < affineNonzeroConstantBound C := by
  have hA : 0 < scalingPrimeRatio := zero_lt_one.trans_le scalingPrimeRatio_one_le
  have hS := Real.log_nonneg affineSmallBoxScale_one_le
  unfold affineNonzeroConstantBound; positivity

lemma degree_four_le_curveBound {d : ℕ} (hd : 0 < d) {B : ℝ} (hB : 1 ≤ B) :
    (d : ℝ) ^ 4 ≤ curveBound d B := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_nonneg hB
  have hp : 1 ≤ B ^ (1 / (d : ℝ)) := Real.one_le_rpow hB (by positivity)
  unfold curveBound
  nlinarith only [mul_le_mul_of_nonneg_left (show (d : ℝ) ≤ B ^ (1 / (d : ℝ)) * (Real.log B + d) by nlinarith) (pow_nonneg hd0.le 3)]

theorem plane_finite_count_nonzero_constant
    {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] {t : ℕ}
    (f : MvPolynomial (Fin 2) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible (MvPolynomial.map (Int.castRingHom F) f))
    (hd : 0 < f.totalDegree) (hf0 : f.coeff 0 ≠ 0)
    (z : Fin t → Fin 2 → ℤ) (hinj : Function.Injective z) {B C : ℝ} (hzB : IsBoxZeroFamily f B z)
    (hC : 0 ≤ C) (hcount : PlaneResidueCountBound C f.totalDegree f) :
    (t : ℝ) ≤ affineNonzeroConstantBound C * curveBound f.totalDegree B := by
  obtain ⟨hB, hz, hbox⟩ := hzB
  let d := f.totalDegree
  let K₁ := 38 + 8 * Real.exp (heightDeterminantError C + 20) +
    2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 * Real.exp 2 * scalingPrimeRatio
  let K₂ := Real.log affineSmallBoxScale + 6 +
    2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 * Real.exp (2 * Real.log affineSmallBoxScale + 6)
  let K₃ := 34 + 8 * Real.exp (heightDeterminantError C + 20)
  have hA := scalingPrimeRatio_one_le
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 ≤ K₂ := by have := Real.log_nonneg affineSmallBoxScale_one_le; dsimp [K₂]; positivity
  have hK₃ : 0 ≤ K₃ := by dsimp [K₃]; positivity
  have h31 : K₃ ≤ K₁ := by
    have : 0 ≤ 2 * Real.exp (heightDeterminantError C + 23) * Real.exp 14 * Real.exp 2 * scalingPrimeRatio := by positivity
    dsimp [K₃, K₁]; linarith
  have hpow := degree_four_le_curveBound hd hB
  have hG : 0 ≤ curveBound d B := (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 4).trans hpow
  change (t : ℝ) ≤ (K₁ + K₂) * curveBound d B
  by_cases hsmallB : B ≤ affineSmallBoxScale * (d : ℝ) ^ 2
  · refine (unscaled_plane_finite_count f hprim hir hd z hinj ⟨hB, hz, hbox⟩ hC hcount).trans (max_le ?_ ?_)
    · exact (small_box_unscaled_degree_bound hd affineSmallBoxScale_one_le hB hsmallB (C := C)).trans
        ((mul_le_mul_of_nonneg_left hpow hK₂).trans (mul_le_mul_of_nonneg_right (by linarith) hG))
    · exact (mul_le_mul_of_nonneg_left hpow hK₃).trans (mul_le_mul_of_nonneg_right (by linarith) hG)
  · have hlargeB : (12 * scalingPrimeRatio) ^ 2 * (d : ℝ) ^ 2 ≤ B := (lt_of_not_ge hsmallB).le
    by_cases hsmallH : Real.log |(f.coeff 0 : ℝ)| < B / scalingPrimeRatio
    · have hBA : scalingPrimeRatio ≤ B := by
        nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ (d : ℝ) ^ 2 by nlinarith) (sq_nonneg (12 * scalingPrimeRatio))]
      obtain ⟨p, hp, hlo, hhi, hnd⟩ := exists_scaling_prime hBA hf0 hsmallH
      have hBp : B ≤ scalingPrimeRatio * p := by nlinarith [(div_lt_iff₀ (by linarith)).mp hlo]
      have hh := scaled_plane_finite_count_one_over_degree f hprim hir hd hp hnd z hinj ⟨hB, hz, hbox⟩ hA hhi hBp hC hcount
      exact (show (t : ℝ) ≤ K₁ * curveBound d B from hh.trans_eq (by simp only [K₁, curveBound, d]; ring)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hG)
    · exact (unscaled_plane_finite_count_large_coefficient f hprim hir hd z hinj ⟨hB, hz, hbox⟩ hC 0 hf0
        ((large_box_height_threshold hd hA hlargeB).trans (le_of_not_gt hsmallH)) hcount).trans
        ((mul_le_mul_of_nonneg_left hpow hK₃).trans (mul_le_mul_of_nonneg_right (by linarith) hG))

end
end CCDN
