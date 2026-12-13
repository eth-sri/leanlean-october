/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.ScaledHomogenization
public import CCDN.AuxiliaryPolynomial.AbsoluteAuxiliary
public import CCDN.AuxiliaryPolynomial.HypersurfaceBadPrimeFactor
import CCDN.Algebra.ScaledHypersurfaceModel
import CCDN.AuxiliaryPolynomial.HypersurfaceAuxiliaryTheorem
import CCDN.AuxiliaryPolynomial.ScaledAuxiliaryCount
import CCDN.Height.ProjectiveIntegerHeight

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem prime_scaled_affine_auxiliary {n : ℕ}
    (f : MvPolynomial (Fin (n + 2)) ℤ) (hprim : PrimitiveIntegerPolynomial f)
    (hir : Irreducible f) (hd : 0 < f.totalDegree)
    {p : ℕ} (hp : p.Prime) (hp0 : ¬ (p : ℤ) ∣ f.coeff 0)
    {B : ℝ} (hB : 1 ≤ B) (hpB : (p : ℝ) ≤ B) :
    ∃ g, IsBoxAuxiliary f g B ∧
      (g.totalDegree : ℝ) ≤ hypersurfaceAuxiliaryDegreeBound n f.totalDegree B
        (hypersurfaceBadPrimeFactor (scaledHomogenize f.totalDegree (p : ℤ) f))
        (integerCoefficientHeight (scaledHomogenize f.totalDegree (p : ℤ) f) : ℝ) := by
  let F := scaledHomogenize f.totalDegree (p : ℤ) f
  have hFhom : F.IsHomogeneous f.totalDegree := scaledHomogenize_homogeneous _ _ le_rfl
  obtain ⟨M, hM, G, _, hGhom, hGzero, hGnd⟩ := hypersurface_projective_auxiliary F hFhom hd
    (scaledHomogenize_integer_irreducible f hprim hir hd hp hp0) hB
  let g := homogeneousSlice (n + 2) (p : ℤ) G
  have hgnd : ¬ f ∣ g := fun h =>
    scaled_auxiliary_rational_not_dvd f hir.ne_zero hprim hp hp0 G hGhom hGnd (map_dvd (map (Int.castRingHom ℚ)) h)
  refine ⟨g, ⟨fun h => hgnd (by rw [h]; exact dvd_zero _), hgnd, fun x hx hxf => ?_⟩,
    (by exact_mod_cast homogeneousSlice_degree_le (p : ℤ) hGhom : (g.totalDegree : ℝ) ≤ M).trans hM⟩
  let v : IntPoint (n + 3) := Fin.cons (p : ℤ) x
  have hv0 : v ≠ 0 := fun hz => (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) (congrFun hz 0)
  have hPG := hGzero (Projectivization.mk ℚ (rationalPoint v) (rationalPoint_ne_zero hv0))
    (projective_integer_height_le v hv0 fun j => Fin.cases (by simpa [v] using hpB) hx j)
    ((mem_projectiveZeroLocus_mk (hFhom.map _) _ _).mpr (by
      have h := congrArg (Int.castRingHom ℚ) (by rw [scaledHomogenize_eval _ _ le_rfl, hxf, mul_zero] : eval v F = 0)
      rwa [map_eval, map_zero] at h))
  rw [homogeneousSlice_eval]
  refine Int.cast_injective (α := ℚ) ?_
  change (Int.castRingHom ℚ) (eval v G) = (Int.castRingHom ℚ) 0
  rw [map_eval, map_zero]
  exact (mem_projectiveZeroLocus_mk (hGhom.map _) _ _).mp hPG

end
end CCDN
