/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.AffineCurveDegree
public import CCDN.Projection.DegreePreservingProjectionBox
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Determinant.PolynomialMapDeterminant
import CCDN.Projection.BoundedDegreePreservingProjection

/-! Reduce the integral-point count of a prime affine curve to a plane curve of the same degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_plane_count_reduction {n : ℕ}
    (I : Ideal (CoordinatePolynomial n)) [I.IsPrime]
    (d : ℕ) (hd : 0 < d) (hdegree : HasAffineCurveDegree I d) :
    ∃ f : MvPolynomial (Fin 2) ℚ, Irreducible f ∧ f.totalDegree = d ∧
      ∀ B : ℝ, 1 ≤ B → count (idealZeroLocus I) B ≤
        count (zeroLocus f) (projectionBoxFactor n d * B) + d * (d - 1) := by
  classical
  obtain ⟨k₀, k₁, f, hk₀, hk₁, hf, hfd, hker, hcount⟩ :=
    exists_bounded_projection_card_le I d hd hdegree
  refine ⟨f, hf, hfd, fun B hB => ?_⟩
  let S := integralPoints (idealZeroLocus I) B
  let R := S.image rationalPoint
  let π : RatPoint n → RatPoint 2 := fun z =>
    ![eval z (momentCoordinate ℚ n k₀), eval z (momentCoordinate ℚ n k₁)]
  let P := S.image (degreeProjection n k₀ k₁)
  have hrat {m : ℕ} : Function.Injective (@rationalPoint m) :=
    fun _ _ h => funext fun j => Int.cast_injective (congrFun h j)
  have hc := hcount R fun w hw => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw; exact (mem_integralPoints.mp hz).2
  have himg : R.image π = P.image rationalPoint := by
    simp only [R, P, Finset.image_image]; congr 1; funext z; exact (rationalPoint_degreeProjection z).symm
  rw [Finset.card_image_of_injective S hrat, himg, Finset.card_image_of_injective P hrat] at hc
  refine hc.trans (Nat.add_le_add_right (Finset.card_le_card fun _ hy => ?_) _)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
  refine mem_integralPoints.mpr ⟨mem_integerBox.mp (degreeProjection_box hk₀ hk₁ (by linarith)
    (mem_integerBox.mpr (mem_integralPoints.mp hz).1)), ?_⟩
  change eval (rationalPoint (degreeProjection n k₀ k₁ z)) f = 0
  rw [rationalPoint_degreeProjection]
  have hh := (mem_integralPoints.mp hz).2 _ ((hker f).mpr dvd_rfl)
  rw [eval_polynomial_coordinate_map] at hh
  convert hh using 1; congr 2; funext j; fin_cases j <;> rfl

end
end CCDN
