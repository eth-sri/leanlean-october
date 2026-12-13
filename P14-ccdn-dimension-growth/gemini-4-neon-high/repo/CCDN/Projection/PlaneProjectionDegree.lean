/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.Algebraic.Defs
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.AffineCurveDegree
import CCDN.Hilbert.PlaneHilbert
import CCDN.Plane.NonabsolutePlaneCount
import CCDN.Projection.PlaneProjectionKernel

/-! The irreducible image equation has degree at most the original affine Hilbert degree. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem plane_projection_equation_degree_le {K τ : Type*} [Field K] [Fintype τ]
    (I : Ideal (MvPolynomial τ K)) (a : Fin 2 → MvPolynomial τ K)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (d : ℕ) (hdegree : HasFilteredCurveDegree I d)
    (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0)
    (hker : RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f}) :
    f.totalDegree ≤ d :=
  eventual_linear_slope_le
    (fun M => Module.finrank K (filteredCoordinateSpace (Ideal.span {f}) M))
    (fun M => Module.finrank K (filteredCoordinateSpace I M)) f.totalDegree d
    ⟨f.totalDegree, (f.totalDegree : ℤ) - f.totalDegree.choose 2, fun _ hM => principal_plane_hilbert_function f hf hM⟩
    hdegree fun M => hker ▸ linear_projection_filtered_finrank_le I a ha M

theorem exists_plane_projection_equation_degree_le {K τ : Type*} [Field K] [Fintype τ]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (a : Fin 2 → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (d : ℕ) (hdegree : HasFilteredCurveDegree I d)
    (j : Fin 2) (hj : Transcendental K ((Ideal.Quotient.mk I) (a j))) :
    ∃ f : MvPolynomial (Fin 2) K, Irreducible f ∧ 0 < f.totalDegree ∧ f.totalDegree ≤ d ∧
      ∀ g, aeval a g ∈ I ↔ f ∣ g := by
  obtain ⟨f, hf, hker⟩ := exists_plane_projection_equation I a ha d hdegree j hj
  refine ⟨f, hf, totalDegree_pos_of_ne_zero_of_not_isUnit hf.ne_zero hf.not_isUnit,
    plane_projection_equation_degree_le I a ha d hdegree f hf.ne_zero hker, fun g => ?_⟩
  rw [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  exact Ideal.Quotient.eq_zero_iff_mem.symm

end
end CCDN
