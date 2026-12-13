/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Plane.ProjectivePlaneAbsoluteCount
import CCDN.Algebra.HomogeneousChartIrreducible
import CCDN.Algebra.ProjectiveAffineChart
import CCDN.ForMathlib.MvPolynomial
import CCDN.Plane.NonabsolutePlaneCount
import CCDN.Plane.ProjectivePlaneBezout

/-! Uniform plane bound for every rational irreducible homogeneous equation of degree ≥ 2. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem projective_plane_rational_count {d : ℕ}
    (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsHomogeneous d) (hd : 2 ≤ d)
    (hir : Irreducible f) {B : ℝ} (hB : 1 ≤ B) :
    (projectiveCount (projectiveZeroLocus f) B : ℝ) ≤
      projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 * B ^ (2 / (d : ℝ)) := by
  classical
  by_cases habs : AbsolutelyIrreducibleRat f
  · exact projective_plane_rational_absolute_count f hf hd habs hB
  · have hX := variable_not_dvd_irreducible_homogeneous f hf hir hd 0
    have hdeg := affineChart_degree_of_not_variable_dvd f hf hX
    have hchart := affineChart_irreducible_of_not_variable_dvd f hf hir hX
    have hchartred : ¬ Irreducible (map (algebraMap ℚ (AlgebraicClosure ℚ)) (affineChart 2 f)) := fun hi =>
      habs <| irreducible_of_affineChart_irreducible _
        (by rw [affineChart_map, totalDegree_map_of_injective (algebraMap ℚ _).injective,
              totalDegree_map_of_injective (algebraMap ℚ _).injective, hdeg, hf.totalDegree hir.ne_zero])
        (by rwa [affineChart_map])
    let P := projectivePoints (projectiveZeroLocus f) B
    let S := P.filter fun x => x.rep 0 ≠ 0
    let T := P.filter fun x => ¬ x.rep 0 ≠ 0
    have hs := nonabsolute_plane_points_card_le (affineChart 2 f) hchart (by omega) hchartred
      (fun x : S => projectiveAffineCoordinates x.1)
      (fun x y he => Subtype.ext (projectiveAffineCoordinates_injective (Finset.mem_filter.mp x.2).2 (Finset.mem_filter.mp y.2).2 he))
      (fun x => projectiveAffineCoordinates_zero f hf x.1 (Finset.mem_filter.mp x.2).2 (mem_projectivePoints.mp (Finset.mem_filter.mp x.2).1).2)
    have ht := projective_plane_common_zeros_card_le f (X 0) hf hir (isHomogeneous_X _ _)
      (irreducible_homogeneous_not_dvd_variable f hf hir hd 0) (fun x : T => x.1) Subtype.val_injective
      (fun x => (mem_projectivePoints.mp (Finset.mem_filter.mp x.2).1).2)
      (fun x => by change eval x.1.rep (X 0) = 0; simpa using (Finset.mem_filter.mp x.2).2)
    simp only [Fintype.card_coe, hdeg, mul_one] at hs ht
    have hsum : S.card + T.card = P.card := Finset.card_filter_add_card_filter_not _
    have hR : (projectiveCount (projectiveZeroLocus f) B : ℝ) ≤ (d : ℝ) ^ 2 + d := by
      exact_mod_cast (show P.card ≤ d ^ 2 + d by omega)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hC : 2 ≤ projectivePlaneAbsoluteConstant := by
      unfold projectivePlaneAbsoluteConstant
      have : 0 < Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 20) := Real.exp_pos _
      have : 0 ≤ 2 * Real.exp (heightDeterminantError projectivePlaneDeterminantConstant + 23) * Real.exp 14 * Real.exp 2 := by positivity
      linarith
    calc _ ≤ (d : ℝ) ^ 2 + d := hR
      _ ≤ 2 * (d : ℝ) ^ 4 := by nlinarith [sq_nonneg ((d : ℝ) ^ 2 - 1)]
      _ ≤ projectivePlaneAbsoluteConstant * (d : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hC (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg projectivePlaneAbsoluteConstant_pos.le (by positivity))
          (Real.one_le_rpow hB (by positivity))

end
end CCDN
