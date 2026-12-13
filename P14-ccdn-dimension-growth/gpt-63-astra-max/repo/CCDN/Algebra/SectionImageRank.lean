/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredIntersection
import CCDN.Algebra.CoordinatePowerGeneration
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-! A proper section bounds independent classes in any algebra-valued image,
not only distinct point evaluations. This is the multiplicity-ready form of
the Hilbert-function argument. -/

@[expose] public section
namespace CCDN
open MvPolynomial

/-- Independent polynomial images in a proper section number at most d*m.
This applies to truncated local expansions as well as to point values. -/
theorem section_image_rank_le {K B σ ι : Type*} [Field K]
    [CommRing B] [Algebra K B] [Fintype σ] [Fintype ι] [DecidableEq ι]
    (p : Ideal (MvPolynomial σ K)) [p.IsPrime]
    (d : ℕ) (hdegree : HasFilteredCurveDegree p d)
    (φ : (MvPolynomial σ K ⧸ p) →ₐ[K] B) (h : ι → MvPolynomial σ K)
    (hlin : LinearIndependent K (fun i => φ ((Ideal.Quotient.mk p) (h i))))
    (l : MvPolynomial σ K) (hl : l ∉ p) (m : ℕ) (hld : l.totalDegree ≤ m)
    (hzero : φ ((Ideal.Quotient.mk p) l) = 0) : Fintype.card ι ≤ d * m := by
  obtain ⟨N, c, hN⟩ := hdegree
  let D := N + Finset.univ.sup fun i => (h i).totalDegree
  have hD : N ≤ D := Nat.le_add_right ..
  let V := filteredCoordinateSpace p (D + m)
  let W := (filteredCoordinateSpace p D).map (LinearMap.mulRight K (Ideal.Quotient.mk p l))
  have hW : Module.finrank K (filteredCoordinateSpace p D) = Module.finrank K W :=
    (Submodule.equivMapOfInjective _ (fun _ _ e => mul_right_cancel₀
      (mt Ideal.Quotient.eq_zero_iff_mem.mp hl) e) _).finrank_eq
  have hWV : W ≤ V := by
    rintro _ ⟨x, hx, rfl⟩
    exact filteredCoordinateSpace_mul_mem p hx
      (Submodule.mem_map.mpr ⟨l, (mem_restrictTotalDegree ..).mpr hld, rfl⟩)
  have hker : W ≤ φ.toLinearMap.ker := by
    rintro _ ⟨x, _, rfl⟩
    simp_all
  have hle := finrank_map_add_kernel_subspace_le _ _ _ hWV hker
  let v : ι → V.map φ.toLinearMap := fun i => ⟨φ (Ideal.Quotient.mk p (h i)),
    Submodule.mem_map.mpr ⟨_, Submodule.mem_map.mpr ⟨h i, (mem_restrictTotalDegree ..).mpr
      ((Finset.le_sup (f := fun j => (h j).totalDegree) (Finset.mem_univ i)).trans
        (by omega)), rfl⟩, rfl⟩⟩
  have hv : LinearIndependent K v := LinearIndependent.of_comp (V.map φ.toLinearMap).subtype hlin
  rw [← hW] at hle
  have e := hN (D + m) (by omega)
  rw [Nat.cast_add, mul_add] at e
  have := hN D hD
  have := add_le_add_left hv.fintype_card_le_finrank _ |>.trans hle
  unfold V at this
  omega

end CCDN
