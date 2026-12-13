/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IntegerLinearForms
public import CCDN.Algebra.ProjectiveSection
public import CCDN.Height.ProjectiveZeroLocus
import CCDN.Algebra.ProjectiveFiniteFibers
import CCDN.Determinant.PolynomialMapDeterminant
import CCDN.Projection.BoundedLinearProjection

/-! Height and cardinality transport through an integer linear projection with bounded fibers. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial Matrix

theorem projective_integer_linear_count_transfer
    {m n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ))
    (P : Matrix (Fin (m + 1)) (Fin (n + 1)) ℤ)
    (f : MvPolynomial (Fin (m + 1)) ℚ) (hf : f.IsHomogeneous f.totalDegree)
    (hrelation : aeval (fun i => integerLinearForm (P i)) f ∈ I) (M : ℕ)
    (hfinite : ∀ z : Fin (m + 1) → ℚ, ∀ s : Finset (Fin (n + 1) → ℚ),
      (∀ x ∈ s, x ∈ idealZeroLocus I) →
      (∀ x ∈ s, ∀ i, eval x (integerLinearForm (P i)) = z i) → s.card ≤ M)
    (H B : ℝ) (hH : 0 ≤ H) (hP : ∀ i j, |(P i j : ℝ)| ≤ H) :
    projectiveCount (projectiveIdealZeroLocus I) B ≤
      M * projectiveCount (projectiveZeroLocus f) ((n + 1 : ℕ) * H * B) := by
  classical
  let L := (P.map (Int.castRingHom ℚ)).mulVecLin
  let π : ProjectivePoint n → ProjectivePoint m := fun x =>
    if h : L x.rep ≠ 0 then Projectivization.mk ℚ (L x.rep) h
    else Projectivization.mk ℚ (fun _ => 1) fun hz => one_ne_zero (congrFun hz 0)
  let s := projectivePoints (projectiveIdealZeroLocus I) B
  let t := projectivePoints (projectiveZeroLocus f) ((n + 1 : ℕ) * H * B)
  have hLapply (x : Fin (n + 1) → ℚ) (i) : L x i = eval x (integerLinearForm (P i)) := by
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, eval_linearForm]
  have hfiniteL (z : Fin (m + 1) → ℚ) (u : Finset (Fin (n + 1) → ℚ))
      (hu : ∀ x ∈ u, x ∈ idealZeroLocus I) (huz : ∀ x ∈ u, L x = z) : u.card ≤ M :=
    hfinite z u hu fun x hx i => by rw [← hLapply, huz x hx]
  have hnon (x : ProjectivePoint n) (hx : x ∈ projectiveIdealZeroLocus I) : L x.rep ≠ 0 :=
    projective_linear_image_ne_zero_of_finite_zero_fiber I L M (hfiniteL 0) x hx
  have hπ (x : ProjectivePoint n) (hx : x ∈ projectiveIdealZeroLocus I) :
      π x = Projectivization.mk ℚ (L x.rep) (hnon x hx) := dite_eq_left (hnon x hx)
  have himage : s.image π ⊆ t := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxB, hxI⟩ := mem_projectivePoints.mp hx
    rw [hπ x hxI]
    refine mem_projectivePoints.mpr
      ⟨(projective_linear_map_height P hH hP x (hnon x hxI)).trans (mul_le_mul_of_nonneg_left hxB (by positivity)),
        (mem_projectiveZeroLocus_mk hf _ _).mpr ?_⟩
    have hz := projectiveIdealZeroLocus_rep hxI _ hrelation
    rw [eval_polynomial_coordinate_map] at hz
    rwa [show L x.rep = fun i => eval x.rep (integerLinearForm (P i)) from funext (hLapply x.rep)]
  change s.card ≤ M * t.card
  rw [Finset.card_eq_sum_card_image π s]
  refine (Finset.sum_le_sum (g := fun _ => M) fun y _ => ?_).trans <|
    (by simp [Nat.mul_comm] : ∑ _y ∈ s.image π, M = M * (s.image π).card).trans_le
      (Nat.mul_le_mul_left M (Finset.card_le_card himage))
  let u := s.filter fun x => π x = y
  have hu (x) (hx : x ∈ u) : x ∈ projectiveIdealZeroLocus I := (mem_projectivePoints.mp (Finset.mem_filter.mp hx).1).2
  apply projective_linear_fiber_card_le I L u hu (fun x hx => hnon x (hu x hx)) y _ M (hfiniteL y.rep)
  intro x hx; exact (hπ x (hu x hx)).symm.trans (Finset.mem_filter.mp hx).2

end
end CCDN
