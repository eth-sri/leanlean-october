/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Plane.ProjectivePlaneAbsoluteCount
public import CCDN.Projection.ScaleAbsorption
import CCDN.Algebra.ProjectivePermutation
import CCDN.Plane.ProjectivePlaneLinearCount
import CCDN.Projection.ProjectiveProjectionCount

/-! The projective curve count of Theorem 2 with an explicit constant. In a chart where the
curve is not contained in the hyperplane at infinity, a bounded projection to the plane and the
projective plane count give the bound (`projective_curve_count_of_proper_chart`); a coordinate
permutation, which costs no height, chooses such a chart (`projective_curve_count`). -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The explicit constant `projectivePlaneAbsoluteConstant * exp (2 * projectionLogConstant n) + 1`
of the projective curve count in `ℙⁿ`: the plane-curve constant, enlarged by the height loss of a
bounded projection to the plane, plus one to absorb the `d²` error term of the projection. -/
def projectiveCurveConstant (n : ℕ) : ℝ :=
  projectivePlaneAbsoluteConstant * Real.exp (2 * projectionLogConstant n) + 1

lemma projectiveCurveConstant_pos (n : ℕ) : 0 < projectiveCurveConstant n := by
  have := projectivePlaneAbsoluteConstant_pos; unfold projectiveCurveConstant; positivity

theorem projective_curve_count_of_proper_chart {n d : ℕ}
    (I : Ideal (CoordinatePolynomial (n + 1))) [I.IsPrime] (hX : X 0 ∉ I)
    (hd : 0 < d) (hdegree : HasProjectiveCurveDegree I d) {B : ℝ} (hB : 1 ≤ B) :
    (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
      projectiveCurveConstant n * projectiveCurveEstimate d B := by
  obtain ⟨f, hf, hir, hreduce⟩ := exists_projective_plane_count_reduction I hX hd hdegree
  have hA : 0 < projectionBoxFactor n d := lt_of_lt_of_le (by norm_num) (projectionBoxFactor_one_le n d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (projectionBoxFactor n d) ^ (2 / (d : ℝ)) ≤ Real.exp (2 * projectionLogConstant n) := by
    rw [Real.rpow_def_of_pos hA, Real.exp_le_exp, ← mul_div_assoc]
    exact (div_le_iff₀ hd0).mpr (by linarith [projectionBoxFactor_log_le n hd])
  have hplane := projective_plane_equation_bound f hf hd hir
    (one_le_mul_of_one_le_of_one_le (projectionBoxFactor_one_le n d) hB)
  rw [Real.mul_rpow hA.le (by linarith)] at hplane
  have hR : (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
      projectiveCount (projectiveZeroLocus f) (projectionBoxFactor n d * B) + (d : ℝ) ^ 2 := by
    exact_mod_cast hreduce B hB
  have herr : (d : ℝ) ^ 2 ≤ projectiveCurveEstimate d B :=
    (pow_le_pow_right₀ (by exact_mod_cast hd) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB (by positivity)))
  have hscale : projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 *
      (projectionBoxFactor n d ^ (2 / (d : ℝ)) * B ^ (2 / (d : ℝ))) ≤
      projectivePlaneAbsoluteConstant * Real.exp (2 * projectionLogConstant n) *
      projectiveCurveEstimate d B := by
    have := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ projectivePlaneAbsoluteConstant * projectiveCurveEstimate d B from
        mul_nonneg projectivePlaneAbsoluteConstant_pos.le (by unfold projectiveCurveEstimate; positivity))
    unfold projectiveCurveEstimate at this ⊢; linarith
  unfold projectiveCurveConstant; linarith

theorem projective_curve_count {n d : ℕ}
    (I : Ideal (CoordinatePolynomial (n + 1))) [I.IsPrime]
    (hd : 0 < d) (hdegree : HasProjectiveCurveDegree I d) {B : ℝ} (hB : 1 ≤ B) :
    (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
      projectiveCurveConstant n * projectiveCurveEstimate d B := by
  classical
  by_cases hS : (projectivePoints (projectiveIdealZeroLocus I) B).Nonempty
  · obtain ⟨x, hx⟩ := hS
    obtain ⟨j, hj⟩ := Function.ne_iff.mp x.rep_nonzero
    let e := Equiv.swap (0 : Fin (n + 1)) j
    have hX : X 0 ∉ projectivePermutedIdeal I e := fun h => hj <| by
      simpa using projectiveIdealZeroLocus_rep (mem_projectivePoints.mp hx).2 (X j)
        (by simpa [e] using (mem_projectivePermutedIdeal I e (X 0)).mp h)
    exact (show (projectiveCount (projectiveIdealZeroLocus I) B : ℝ) ≤
        projectiveCount (projectiveIdealZeroLocus (projectivePermutedIdeal I e)) B by
      exact_mod_cast projectiveCount_le_permuted I e B).trans
      (projective_curve_count_of_proper_chart _ hX hd (projectiveCurveDegree_permuted I e hdegree) hB)
  · rw [projectiveCount, Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (projectiveCurveConstant_pos n).le (by unfold projectiveCurveEstimate; positivity)

end
end CCDN
