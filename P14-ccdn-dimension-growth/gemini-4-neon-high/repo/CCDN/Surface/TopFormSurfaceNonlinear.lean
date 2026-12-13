/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Surface.CurveComponents
public import CCDN.Surface.TopFormAuxiliary
import CCDN.Surface.NonlinearCount
import CCDN.Surface.TopFormSurfaceComponents

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem top_form_surface_nonlinear_count :
    ∃ A : ℝ, 0 < A ∧
      ∀ f : MvPolynomial (Fin 3) ℤ,
      HasAbsIrreducibleTopForm f →
      16 ≤ f.totalDegree → ∀ B : ℝ, 1 ≤ B →
      ∃ S : Finset (Ideal (CoordinatePolynomial 3)),
        ∃ δ : Ideal (CoordinatePolynomial 3) → ℕ,
          (∀ P ∈ S, IsSurfaceCurve (map (Int.castRingHom ℚ) f) P (δ P) ∧ 0 < δ P) ∧
          (∀ x : IntPoint 3, InBox x B → eval x f = 0 →
            ∃ P ∈ S, rationalPoint x ∈ idealZeroLocus P) ∧
          ((∑ P ∈ S, δ P : ℕ) : ℝ) ≤ topFormAuxiliaryConstant 1 *
            (f.totalDegree : ℝ) ^ (9 / 2 : ℝ) * B ^ (1 / (f.totalDegree : ℝ) ^ (1 / 2 : ℝ)) ∧
          (count (⋃ P ∈ S.filter (fun P => 2 ≤ δ P), idealZeroLocus P) B : ℝ) ≤
            A * (f.totalDegree : ℝ) ^ 18 * B ∧
          (count (zeroLocus (map (Int.castRingHom ℚ) f) \
            (⋃ P ∈ S.filter (fun P => δ P = 1), idealZeroLocus P)) B : ℝ) ≤
              A * (f.totalDegree : ℝ) ^ 18 * B := by
  classical
  obtain ⟨K, hK, hcount⟩ := nonlinear_curve_union_bound
  let C := topFormAuxiliaryConstant 1
  have hC : 0 < C := topFormAuxiliaryConstant_pos 1
  refine ⟨K * Real.exp 1 * (480 * C + 2 * C ^ 4), by positivity, fun f hir hd B hB => ?_⟩
  obtain ⟨g, _, _, _, _, S, δ, hcomp, _, hsum, _, hcover⟩ := top_form_surface_curve_components f hir hB
  let T := S.filter fun P => 2 ≤ δ P
  let L := ⋃ P ∈ S.filter (fun P => δ P = 1), idealZeroLocus P
  have hTsum : (∑ P ∈ T, (δ P : ℝ)) ≤ C * (f.totalDegree : ℝ) ^ (9 / 2 : ℝ) * B ^ (1 / Real.sqrt f.totalDegree) := by
    have hc : ((∑ P ∈ T, δ P : ℕ) : ℝ) ≤ ((∑ P ∈ S, δ P : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
    simpa only [Nat.cast_sum, ← Real.sqrt_eq_rpow] using hc.trans hsum
  have hnl := hcount T δ f.totalDegree hd C B hC.le hB
    (fun P hP => ⟨(hcomp P (Finset.mem_filter.mp hP).1).isPrime, (Finset.mem_filter.mp hP).2,
      (hcomp P (Finset.mem_filter.mp hP).1).degree⟩) hTsum
  have hout : count (zeroLocus (map (Int.castRingHom ℚ) f) \ L) B ≤ count (⋃ P ∈ T, idealZeroLocus P) B := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨hbox, hxf, hxL⟩ := mem_integralPoints.mp hx
    have hzero : eval x f = 0 := Int.cast_injective (α := ℚ) (by
      change (Int.castRingHom ℚ) (eval x f) = (Int.castRingHom ℚ) 0; rwa [map_eval, map_zero])
    obtain ⟨P, hPS, hxP⟩ := hcover x hbox hzero
    have hne1 : δ P ≠ 1 := fun hone => hxL (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hPS, hone⟩, hxP⟩⟩)
    exact mem_integralPoints.mpr ⟨hbox, Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hPS, by have := (hcomp P hPS).pos; omega⟩, hxP⟩⟩⟩
  exact ⟨S, δ, fun P hPS => ⟨(hcomp P hPS).toIsSurfaceCurve, (hcomp P hPS).pos⟩, hcover, hsum, hnl,
    (by exact_mod_cast hout : (count (zeroLocus (map (Int.castRingHom ℚ) f) \ L) B : ℝ) ≤ _).trans hnl⟩

end
end CCDN
