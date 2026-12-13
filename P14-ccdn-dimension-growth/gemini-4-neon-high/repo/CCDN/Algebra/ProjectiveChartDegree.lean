/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.HomogeneousChart
public import CCDN.Algebra.ProjectiveSection
public import CCDN.Hilbert.AffineCurveDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CCDN.Height.ProjectiveZeroLocus

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma homogeneous_aeval_smul {K F σ : Type*} [Field K] [Field F] [Algebra K F]
    {f : MvPolynomial σ K} {d : ℕ} (hf : f.IsHomogeneous d) (a : F) (v : σ → F) :
    aeval (a • v) f = a ^ d * aeval v f := by
  change eval₂ (algebraMap K F) (a • v) f = a ^ d * eval₂ (algebraMap K F) v f
  rw [← eval_map, ← eval_map]; exact homogeneous_eval_smul (hf.map _) a v

def projectiveChartCoordinateMap {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) K)) (q : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₐ[K] F) :
    MvPolynomial (Fin n) K →ₐ[K] F :=
  aeval (fun j => q ((Ideal.Quotient.mk I) (X j.succ)) / q ((Ideal.Quotient.mk I) (X 0)))

lemma projectiveChartCoordinateMap_chart {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n M : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (q : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₐ[K] F)
    (h0 : q ((Ideal.Quotient.mk I) (X 0)) ≠ 0) (f : MvPolynomial (Fin (n + 1)) K) (hf : f.IsHomogeneous M) :
    projectiveChartCoordinateMap I q (affineChart n f) =
      (q ((Ideal.Quotient.mk I) (X 0)))⁻¹ ^ M * q ((Ideal.Quotient.mk I) f) := by
  let v : Fin (n + 1) → F := fun j => q ((Ideal.Quotient.mk I) (X j))
  have he : aeval v = q.comp (Ideal.Quotient.mkₐ K I) := MvPolynomial.algHom_ext fun j => by simp [v]
  have hnorm : Fin.cons 1 (fun j => v j.succ / v 0) = (v 0)⁻¹ • v :=
    funext (Fin.cases (by simp [v, h0]) fun _ => by simp [div_eq_mul_inv, mul_comm])
  change eval₂ (algebraMap K F) (fun j => v j.succ / v 0) (affineChart n f) = _
  rw [← eval_map, ← affineChart_map, affineChart_eval, eval_map]
  change aeval (Fin.cons 1 (fun j => v j.succ / v 0)) f = _
  rw [hnorm, homogeneous_aeval_smul hf, he]; rfl

theorem projective_chart_filtered_finrank {K F : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (q : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₐ[K] F) (hq : Function.Injective q)
    (h0 : q ((Ideal.Quotient.mk I) (X 0)) ≠ 0) (M : ℕ) :
    Module.finrank K (filteredCoordinateSpace (RingHom.ker (projectiveChartCoordinateMap I q)) M) =
      projectiveHilbertFunction I M := by
  let ψ := projectiveChartCoordinateMap I q
  let η := Ideal.kerLiftAlg ψ
  let V := homogeneousCoordinateSpace I M
  let W := filteredCoordinateSpace (RingHom.ker ψ) M
  let φ : (MvPolynomial (Fin (n + 1)) K ⧸ I) →ₗ[K] F :=
    (LinearMap.mulLeft K ((q ((Ideal.Quotient.mk I) (X 0)))⁻¹ ^ M)).comp q.toLinearMap
  have hφ : Function.Injective φ := fun _ _ h => hq (mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero h0)) h)
  have himage : V.map φ = W.map η.toLinearMap := by
    ext x; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨(Ideal.Quotient.mk (RingHom.ker ψ)) (affineChart n f),
        ⟨affineChart n f, (mem_restrictTotalDegree _ _ _).mpr ((affineChart_totalDegree_le f).trans hf.totalDegree_le), rfl⟩,
        projectiveChartCoordinateMap_chart I q h0 f hf⟩
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      have hfd := (mem_restrictTotalDegree _ _ _).mp hf
      exact ⟨(Ideal.Quotient.mk I) (scaledHomogenize M 1 f),
        ⟨scaledHomogenize M 1 f, scaledHomogenize_homogeneous 1 f hfd, rfl⟩,
        by have h := projectiveChartCoordinateMap_chart I q h0 (scaledHomogenize M 1 f) (scaledHomogenize_homogeneous 1 f hfd)
           rw [affineChart_scaledHomogenize_one] at h; exact h.symm⟩
  have hV := (Submodule.equivMapOfInjective φ hφ V).finrank_eq
  rw [himage] at hV
  exact (Submodule.equivMapOfInjective η.toLinearMap (Ideal.kerLiftAlg_injective ψ) W).finrank_eq.trans hV.symm

theorem projective_chart_degree {F : Type*} [Field F] [Algebra ℚ F] {n d : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℚ))
    (q : (MvPolynomial (Fin (n + 1)) ℚ ⧸ I) →ₐ[ℚ] F) (hq : Function.Injective q)
    (h0 : q ((Ideal.Quotient.mk I) (X 0)) ≠ 0) (hdegree : HasProjectiveCurveDegree I d) :
    HasAffineCurveDegree (RingHom.ker (projectiveChartCoordinateMap I q)) d := by
  obtain ⟨N, c, hN⟩ := hdegree
  exact ⟨N, c, fun M hM => by
    change (Module.finrank ℚ (filteredCoordinateSpace _ M) : ℤ) = _
    rw [projective_chart_filtered_finrank I q hq h0 M]; exact hN M hM⟩

end
end CCDN
