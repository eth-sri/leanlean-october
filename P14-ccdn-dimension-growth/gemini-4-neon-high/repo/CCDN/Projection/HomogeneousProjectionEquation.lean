/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.PolynomialPredicates
public import CCDN.Hilbert.LinearProjectionFiltration
import CCDN.ForMathlib.MvPolynomial
import CCDN.Projection.HomogeneousFilteredProjection
import CCDN.Projection.PlaneRelationSpace

/-! The principal equation of the image of a homogeneous linear projection is homogeneous. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem principal_generator_isHomogeneous
    {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) (hI : IsHomogeneousIdeal I)
    (f : MvPolynomial σ K) (hf : f ≠ 0) (hgen : I = Ideal.span {f}) :
    f.IsHomogeneous f.totalDegree := by
  have ht := hI f (hgen ▸ Ideal.subset_span rfl) f.totalDegree
  rw [hgen, Ideal.mem_span_singleton] at ht
  obtain ⟨c, hc⟩ := eq_scalar_mul_of_dvd_of_totalDegree_le f (homogeneousComponent f.totalDegree f)
    hf ht (homogeneousComponent_isHomogeneous f.totalDegree f).totalDegree_le
  have hcne : c ≠ 0 := fun hz => homogeneousComponent_totalDegree_ne_zero hf (by rw [hc, hz, zero_smul])
  have hh := (homogeneousComponent_isHomogeneous f.totalDegree f).C_mul c⁻¹
  rw [hc, ← smul_eq_C_mul] at hh
  simpa only [smul_smul, inv_mul_cancel₀ hcne, one_smul] using hh

theorem homogeneous_projection_equation
    {K σ τ : Type*} [Field K] (I : Ideal (MvPolynomial τ K)) (hI : IsHomogeneousIdeal I)
    (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).IsHomogeneous 1)
    (f : MvPolynomial σ K) (hf : f ≠ 0)
    (hgen : RingHom.ker (projectionCoordinateMap I a) = Ideal.span {f}) :
    f.IsHomogeneous f.totalDegree :=
  principal_generator_isHomogeneous _
    (fun p hp N => by
      change (Ideal.Quotient.mk I) (aeval a (homogeneousComponent N p)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, ← homogeneousComponent_aeval_linear a ha]
      exact hI _ (Ideal.Quotient.eq_zero_iff_mem.mp hp) N)
    f hf hgen

end
end CCDN
