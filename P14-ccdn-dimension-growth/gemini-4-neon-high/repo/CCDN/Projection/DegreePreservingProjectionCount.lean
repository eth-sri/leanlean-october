/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.FilteredIntersection
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Algebraic.Defs
import CCDN.Determinant.PlaneSingularities
import CCDN.Projection.CurveDerivativeReconstruction
import CCDN.Projection.ExceptionalCount
import CCDN.Projection.PlaneProjectionDerivative

/-! A degree-preserving linear plane projection loses at most d(d-1) points from any finite set. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem degree_preserving_projection_card_le {K τ : Type*}
    [Field K] [CharZero K] [Fintype τ] [DecidableEq (Fin 2 → K)]
    (I : Ideal (MvPolynomial τ K)) [I.IsPrime]
    (a : Fin 2 → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (d : ℕ) (hdegree : HasFilteredCurveDegree I d)
    (hu : Transcendental K ((Ideal.Quotient.mk I) (a 0)))
    (f : MvPolynomial (Fin 2) K) (hf : f ≠ 0) (hfd : f.totalDegree = d)
    (hker : ∀ g, aeval a g ∈ I ↔ f ∣ g)
    (S : Finset (τ → K)) (hS : ∀ z ∈ S, z ∈ idealZeroLocus I) :
    S.card ≤ (S.image fun z j => eval z (a j)).card + d * (d - 1) := by
  have hp := projection_derivative_proper I a ha f hf hker 0 1 (by decide) hu
  choose P hP using fun i : τ => exists_derivative_reconstruction I a ha d hdegree hu f hf hfd hker (X i) (by simp)
  exact (projection_card_le_image_add I d hdegree a ha (pderiv 1 f) P hp.1 (fun i => (hP i).2) S hS).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left d (hfd ▸ pderiv_totalDegree_le f 1)) _)

end
end CCDN
