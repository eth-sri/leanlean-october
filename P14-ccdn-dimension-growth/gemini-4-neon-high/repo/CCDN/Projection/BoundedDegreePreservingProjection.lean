/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Projection.CurvePrimitivePair
public import CCDN.Projection.InfinityParameterReduction
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CCDN.Hilbert.RecurrenceParameterTranscendence
import CCDN.Projection.BoundedInfinityAvoidance
import CCDN.Projection.BoundedInfinityParameter
import CCDN.Projection.DegreePreservingProjectionCount
import CCDN.Projection.FullDegreePrimitiveProjection

/-! Bounded integral linear plane projection preserving degree of a prime affine curve in char 0. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_bounded_projection_card_le {K : Type*} [Field K] [CharZero K]
    [DecidableEq (Fin 2 → K)] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (d : ℕ) (hd : 0 < d) (hdegree : HasFilteredCurveDegree I d) :
    ∃ (k₀ k₁ : ℕ) (f : MvPolynomial (Fin 2) K),
      k₀ ≤ n ^ 2 * d ∧ k₁ ≤ n * d ^ 2 ∧ Irreducible f ∧ f.totalDegree = d ∧
      (∀ g, aeval (![momentCoordinate K n k₀, momentCoordinate K n k₁]) g ∈ I ↔ f ∣ g) ∧
      ∀ S : Finset (Fin n → K), (∀ z ∈ S, z ∈ idealZeroLocus I) →
        S.card ≤ (S.image fun z =>
          ![eval z (momentCoordinate K n k₀), eval z (momentCoordinate K n k₁)]).card + d * (d - 1) := by
  obtain ⟨k₀, hk₀, havoid⟩ := exists_bounded_infinity_parameter (L := AlgebraicClosure K) I d hdegree
  let l := momentCoordinate K n k₀
  have hl := momentCoordinate_homogeneous K n k₀
  obtain ⟨N, hrec⟩ := filtration_recurrence_of_infinity_avoidance I l hl havoid
  have htrans := recurrence_parameter_transcendental I d hd hdegree l N hrec
  let F := FractionRing (MvPolynomial (Fin n) K ⧸ I)
  let u := algebraMap (MvPolynomial (Fin n) K ⧸ I) F ((Ideal.Quotient.mk I) l)
  have huF : Transcendental K u := fun h => htrans <|
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K ⧸ I) F)
      (IsFractionRing.injective _ _)).mp h
  let φ : RatFunc K →ₐ[K] F := RatFunc.liftAlgHom (Polynomial.aeval u)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp huF))
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  let : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algHom φ
  have hφX : u = algebraMap (RatFunc K) F RatFunc.X :=
    ((RatFunc.liftRingHom_X (Polynomial.aeval u).toRingHom _).trans (Polynomial.aeval_X u)).symm
  obtain ⟨k₁, f, hk₁, hf, hfd, hker⟩ := exists_full_degree_primitive_projection (F := F) I d hdegree l
    hl.totalDegree_le hφX N hrec
  refine ⟨k₀, k₁, f, hk₀, hk₁, hf, hfd, hker, fun S hS => ?_⟩
  let a := ![l, momentCoordinate K n k₁]
  have hc := degree_preserving_projection_card_le I a (fun j => by fin_cases j <;> exact momentCoordinate_degree _ _ _)
    d hdegree htrans f hf.ne_zero hfd hker S hS
  convert hc using 1; congr 3; funext z j; fin_cases j <;> rfl

end
end CCDN
