/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Statements
import CCDN.Plane.CurveCount
import CCDN.Projection.AffineProjectionCount
import CCDN.Projection.ScaleAbsorption

/-! The coefficient-uniform affine curve count of CCDN Theorem 3. A bounded integral projection
reduces a curve in `𝔸ⁿ` to an irreducible plane equation of the same degree, whose points the
plane bound `PlaneCurveBound` counts; exceptional fibres contribute at most `d(d − 1)` points and
the enlarged box costs a constant depending only on `n`. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- The affine curve counting bound `AffineCurveBound` of CCDN Theorem 3: the plane bound, after
a degree-preserving bounded projection to the plane. -/
theorem affine_curve_count : AffineCurveBound := by
  obtain ⟨C, hC, hplane⟩ := planeCurveBound
  intro n _
  let K := Real.exp (projectionLogConstant n) * (projectionLogConstant n + 1)
  have hK : 0 < K := by have := projectionLogConstant_nonneg n; dsimp [K]; positivity
  refine ⟨C * K + 1, by positivity, fun I hI d hd hdegree B hB => ?_⟩
  have : I.IsPrime := hI
  obtain ⟨f, hf, hfd, hred⟩ := exists_plane_count_reduction I d hd hdegree
  have hp := hplane f hf (hfd.symm ▸ hd) _ (one_le_mul_of_one_le_of_one_le (projectionBoxFactor_one_le n d) hB)
  rw [hfd] at hp
  have hredR : (count (idealZeroLocus I) B : ℝ) ≤
      count (zeroLocus f) (projectionBoxFactor n d * B) + (d * (d - 1) : ℕ) := by
    exact_mod_cast hred B hB
  have h2 : ((d * (d - 1) : ℕ) : ℝ) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast (show d * (d - 1) ≤ d ^ 2 by simpa only [pow_two] using Nat.mul_le_mul_left d (Nat.sub_le d 1))
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have herr : ((d * (d - 1) : ℕ) : ℝ) ≤ curveBound d B :=
    (h2.trans (by nlinarith [one_le_pow₀ hd1 (n := 2), sq_nonneg ((d : ℝ) ^ 2 - 1)])).trans
      (degree_four_le_curveBound hd hB)
  have hscale := mul_le_mul_of_nonneg_left (projection_curveBound_scale n hd hB) hC.le
  linarith


end
end CCDN
