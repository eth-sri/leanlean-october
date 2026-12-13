/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.LinearProjectionFiltration

/-! Rational-point fibers of an integral polynomial projection via specialization homomorphisms. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_projection_fiber_specialization {K σ τ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (l : τ → MvPolynomial σ K)
    [Algebra (MvPolynomial τ K) (MvPolynomial σ K ⧸ I)]
    (hmap : algebraMap (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) =
      (projectionCoordinateMap I l).toRingHom)
    (z : τ → K) (x : σ → K) (hzero : x ∈ idealZeroLocus I) (hproj : ∀ i, eval x (l i) = z i) :
    letI : Algebra (MvPolynomial τ K) K := (aeval z).toRingHom.toAlgebra
    ∃ ψ : (MvPolynomial σ K ⧸ I) →ₐ[MvPolynomial τ K] K,
      ∀ i, ψ (Ideal.Quotient.mk I (X i)) = x i := by
  let : Algebra (MvPolynomial τ K) K := (aeval z).toRingHom.toAlgebra
  let φ : (MvPolynomial σ K ⧸ I) →ₐ[K] K := Ideal.Quotient.liftₐ I (aeval x) fun f hf => hzero f hf
  have hφ (f : MvPolynomial σ K) : φ (Ideal.Quotient.mk I f) = eval x f := rfl
  have hcomp : φ.comp (projectionCoordinateMap I l) = aeval z := by
    ext i; simpa only [projectionCoordinateMap, AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk, hφ] using hproj i
  exact ⟨{ φ.toRingHom with
    commutes' := fun r => by
      change φ (algebraMap (MvPolynomial τ K) (MvPolynomial σ K ⧸ I) r) = aeval z r
      rw [hmap]; exact congrArg (fun f : MvPolynomial τ K →ₐ[K] K => f r) hcomp },
    fun i => by change eval x (X i) = x i; exact eval_X i⟩

end
end CCDN
