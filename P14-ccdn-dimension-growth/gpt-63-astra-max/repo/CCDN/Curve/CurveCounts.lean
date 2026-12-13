/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.Counts
public import CCDN.Projection.ScaleAbsorption
import CCDN.Projection.Curves

/-! The curve bounds, with interpolation error absorbed in the constants. -/

@[expose] public section
namespace CCDN
open MvPolynomial

private lemma transfer_estimate {m n d : ℕ} {C K V W : ℝ}
    (h : m ≤ n + d^2) (hp : (n:ℝ) ≤ C * V) (hC : 0 < C)
    (hV : V ≤ K * W) (he : (d:ℝ)^2 ≤ W) : (m:ℝ) ≤ (C*K+1)*W := by
  rw [add_mul,one_mul,mul_assoc]
  exact (show (m:ℝ) ≤ n + (d:ℝ)^2 by exact_mod_cast h).trans
    (add_le_add (hp.trans (mul_le_mul_of_nonneg_left hV hC.le)) he)

theorem affine_curve_count : AffineCurveBound := by
  obtain ⟨C, hC, hplane⟩ := planeCurveBound
  intro n _
  have := projectionLogConstant_nonneg n
  refine ⟨C * (Real.exp (projectionLogConstant n) * (projectionLogConstant n + 1)) + 1,
    by positivity, ?_⟩
  intro I hi d hd hdegree B hB
  obtain ⟨f,hf,hfd,hred⟩ := exists_plane_count_reduction I d hd hdegree
  have hp := hplane f hf (hfd.symm ▸ hd) _
    (one_le_mul_of_one_le_of_one_le (projectionBoxFactor_one_le n d) hB)
  rw [hfd] at hp
  exact transfer_estimate (hred B hB) hp hC (projection_curveBound_scale n hd hB)
    ((pow_le_pow_right₀ (by exact_mod_cast hd : 1 ≤ (d:ℝ)) (by decide : 2 ≤ 4)).trans
      (degree_four_le_curveBound hd hB))

theorem projective_curve_count (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : Ideal (CoordinatePolynomial (n+1)), I.IsPrime →
      ∀ d : ℕ, 0 < d → HasProjectiveCurveDegree I d → ∀ B : ℝ, 1 ≤ B →
        (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤ C * projectiveCurveEstimate d B := by
  have hc := projectivePlaneAbsoluteConstant_pos
  refine ⟨projectivePlaneAbsoluteConstant * Real.exp (2 * projectionLogConstant (n+1)) + 1,
    by positivity, ?_⟩
  intro I hi d hd hdegree B hB
  obtain ⟨f,hf,hir,hred⟩ := exists_projective_plane_count_reduction I hd hdegree
  have hA := projectionBoxFactor_one_le (n+1) d
  have hp := projective_plane_equation_bound f hf hd hir (one_le_mul_of_one_le_of_one_le hA hB)
  rw [mul_assoc] at hp
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply transfer_estimate (hred B hB) hp hc
  · have hpow : (projectionBoxFactor (n+1) d) ^ (2 / (d:ℝ)) ≤
        Real.exp (2 * projectionLogConstant (n+1)) := by
      rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp, ← mul_div_assoc,
        div_le_iff₀ (by positivity)]
      linarith [projectionBoxFactor_log_le (n+1) hd]
    rw [Real.mul_rpow (by linarith) (by linarith),projectiveCurveEstimate,mul_left_comm]
    gcongr
  · exact (pow_le_pow_right₀ hd1 (by decide : 2 ≤ 4)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB (by positivity)))

end CCDN
