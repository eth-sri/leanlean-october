/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ProjectiveChartIdeal
public import CCDN.Projection.DegreePreservingProjectionBox
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.Projection.BoundedDegreePreservingProjection
import CCDN.Projection.ProjectivePlaneProjection

/-! Reduction of projective curve counting to a projective plane curve of the same degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_projective_plane_count_reduction {n d : ℕ}
    (I : Ideal (CoordinatePolynomial (n + 1))) [I.IsPrime] (hX : X 0 ∉ I)
    (hd : 0 < d) (hdegree : HasProjectiveCurveDegree I d) :
    ∃ f : MvPolynomial (Fin 3) ℚ, f.IsHomogeneous d ∧ Irreducible f ∧
      ∀ B : ℝ, 1 ≤ B →
        projectiveCount (projectiveIdealZeroLocus I) B ≤
          projectiveCount (projectiveZeroLocus f) (projectionBoxFactor n d * B) + d ^ 2 := by
  classical
  let J := projectiveChartIdeal I
  obtain ⟨k₀, k₁, f, hk₀, hk₁, hfir, hfd, hker, hcount⟩ :=
    exists_bounded_projection_card_le J d hd (projectiveChartIdeal_degree I hX hdegree)
  have hfI : aeval ![momentCoordinate ℚ n k₀, momentCoordinate ℚ n k₁] f ∈ J := (hker f).mpr dvd_rfl
  refine ⟨scaledHomogenize d 1 f, scaledHomogenize_homogeneous 1 f hfd.le,
    by simpa only [hfd] using scaledHomogenize_irreducible f hfir one_ne_zero, fun B hB => ?_⟩
  let S := projectivePoints (projectiveIdealZeroLocus I) B
  let T := S.filter fun x => x.rep 0 ≠ 0
  let U := S.filter fun x => ¬ x.rep 0 ≠ 0
  let R := T.image projectiveAffineCoordinates
  let π : RatPoint n → RatPoint 2 := fun z =>
    ![eval z (momentCoordinate ℚ n k₀), eval z (momentCoordinate ℚ n k₁)]
  have hc := hcount R fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    exact projectiveChartIdeal_point I hX x (mem_projectivePoints.mp hxS).2 hx0
  have hRT : R.card = T.card := Finset.card_image_of_injOn fun _ hx _ hy he =>
    projectiveAffineCoordinates_injective (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 he
  rw [hRT] at hc
  have himage : (R.image π).card ≤
      projectiveCount (projectiveZeroLocus (scaledHomogenize d 1 f)) (projectionBoxFactor n d * B) := by
    rw [← Finset.card_image_of_injective (R.image π) (affineProjectivePoint_injective 2)]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨_, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hv, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hxS, hx0⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxB, hxI⟩ := mem_projectivePoints.mp hxS
    exact mem_projectivePoints.mpr
      ⟨projectivePlaneChartProjection_height hk₀ hk₁ x hx0 hB hxB,
        projectivePlaneChartProjection_zero I hX f hfd hfI x hxI hx0⟩
  have hU : U.card ≤ d := by
    simpa only [Fintype.card_coe, mul_one] using
      projective_section_card_le_degree I hdegree (X 0) (isHomogeneous_X _ _) hX
        (fun x : U => x.1) Subtype.val_injective
        (fun x => (mem_projectivePoints.mp (Finset.mem_filter.mp x.2).1).2)
        (fun x => by simpa using (Finset.mem_filter.mp x.2).2)
  have hsum : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not _
  have hdcalc : d * (d - 1) + d = d ^ 2 := by nlinarith [Nat.sub_add_cancel hd]
  have hT : T.card ≤ projectiveCount (projectiveZeroLocus (scaledHomogenize d 1 f))
      (projectionBoxFactor n d * B) + d * (d - 1) :=
    hc.trans (Nat.add_le_add_right (by convert himage) _)
  change S.card ≤ _; omega

end
end CCDN
