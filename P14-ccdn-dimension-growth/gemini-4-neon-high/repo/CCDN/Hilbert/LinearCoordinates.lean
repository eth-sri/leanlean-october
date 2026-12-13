/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.PolynomialComparison
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Tactic.Positivity

/-! Algebraically independent linear coordinates have cardinality at most Hilbert dimension. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

lemma projectionCoordinateMap_eq_aeval {K σ τ : Type*} [Field K]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) :
    projectionCoordinateMap I a = aeval (fun i => (Ideal.Quotient.mk I) (a i)) := by
  ext; simp [projectionCoordinateMap]

lemma injective_projectionCoordinateMap_iff {K σ τ : Type*} [Field K]
    {I : Ideal (MvPolynomial τ K)} {a : σ → MvPolynomial τ K} :
    Function.Injective (projectionCoordinateMap I a) ↔
      AlgebraicIndependent K (fun i => (Ideal.Quotient.mk I) (a i)) := by
  rw [projectionCoordinateMap_eq_aeval]; rfl

theorem independent_linear_card_le_hilbert_dimension
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder τ]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hi : AlgebraicIndependent K (fun i => (Ideal.Quotient.mk I) (a i))) :
    Fintype.card σ ≤ (filteredHilbertPolynomial I).natDegree := by
  have hh := polynomial_natDegree_le_of_eventual_nat_eval_le
    (Polynomial.preHilbertPoly ℚ (Fintype.card σ) 0) (filteredHilbertPolynomial I)
    (by rw [Polynomial.leadingCoeff_preHilbertPoly]; positivity)
  rw [Polynomial.natDegree_preHilbertPoly] at hh
  obtain ⟨M, hM⟩ := filteredHilbertPolynomial_spec I
  refine hh ⟨M, fun N hN => ?_⟩
  let V := restrictTotalDegree σ K N
  let T : V →ₗ[K] filteredCoordinateSpace I N :=
    ((projectionCoordinateMap I a).toLinearMap.comp V.subtype).codRestrict _ fun v =>
      projectionCoordinateMap_filtered I a ha v.1 ((mem_restrictTotalDegree _ _ _).mp v.2)
  have hle := LinearMap.finrank_le_finrank_of_injective (f := T) fun _ _ h =>
    Subtype.ext (injective_projectionCoordinateMap_iff.mpr hi (congrArg Subtype.val h))
  change Module.finrank K (restrictTotalDegree σ K N) ≤ _ at hle
  rw [finrank_restrictTotalDegree, ← Nat.choose_symm_add] at hle
  rw [hM N hN, Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (Fintype.card σ) (by omega : 0 ≤ N + Fintype.card σ)]
  simpa only [Nat.sub_zero, Nat.add_comm] using (Nat.cast_le.mpr hle : ((Fintype.card σ + N).choose (Fintype.card σ) : ℚ) ≤ _)

theorem linear_projection_not_injective_of_hilbert_dimension_lt
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder τ]
    (I : Ideal (MvPolynomial τ K)) (a : σ → MvPolynomial τ K) (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hd : (filteredHilbertPolynomial I).natDegree < Fintype.card σ) :
    ¬ Function.Injective (projectionCoordinateMap I a) := fun hinj =>
  not_le_of_gt hd (independent_linear_card_le_hilbert_dimension I a ha (injective_projectionCoordinateMap_iff.mp hinj))

end
end CCDN
