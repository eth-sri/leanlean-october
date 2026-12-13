/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Algebra.IdealZeroLocus
public import CCDN.Hilbert.FilteredHilbertPolynomial
public import CCDN.Hilbert.LinearProjectionFiltration
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import CCDN.Hilbert.BoundedDegreeFunctionFieldRank
import CCDN.Hilbert.LinearCoordinates
import CCDN.Projection.IntegralFiberRank
import CCDN.Projection.PrimitiveCoordinateField
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Sharp fiber bound for linear Noether normalization from the Hilbert multiplicity. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

private theorem linear_normalization_fiber_card_le_aux
    {K E : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
    {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    [Algebra (MvPolynomial (Fin n) K ⧸ I) E] [IsScalarTower K (MvPolynomial (Fin n) K ⧸ I) E]
    [IsFractionRing (MvPolynomial (Fin n) K ⧸ I) E]
    (l : Fin (m + 1) → MvPolynomial (Fin n) K) (hl : ∀ i, (l i).totalDegree ≤ 1)
    (hi : Function.Injective (projectionCoordinateMap I l))
    (hint : (projectionCoordinateMap I l).IsIntegral)
    (d : ℕ) (hdimdeg : HasProjectiveDimensionDegree I m d)
    (z : Fin (m + 1) → K) (s : Finset (Fin n → K))
    (hzero : ∀ x ∈ s, x ∈ idealZeroLocus I)
    (hproj : ∀ x ∈ s, ∀ i, eval x (l i) = z i) :
    s.card ≤ d := by
  classical
  let A := MvPolynomial (Fin n) K ⧸ I
  let η : A →ₐ[K] E := IsScalarTower.toAlgHom K A E
  let v : Fin (m + 1) → E := fun i => η ((Ideal.Quotient.mk I) (l i))
  let R := IntermediateField.adjoin K (Set.range v)
  let u : Fin (m + 1) → R := fun i => ⟨v i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have hiA : AlgebraicIndependent K (fun i => (Ideal.Quotient.mk I) (l i)) :=
    injective_projectionCoordinateMap_iff.mp hi
  have hiE : AlgebraicIndependent K v := hiA.map' (IsFractionRing.injective A E)
  have hiR : AlgebraicIndependent K u := AlgebraicIndependent.of_comp (x := u) R.val hiE
  obtain ⟨hfinite, hrank⟩ := hilbert_functionField_finite_rank_le (R := R) (F := E) I d
    (by simpa only [Fintype.card_fin] using hdimdeg) l hl u hiR fun _ => rfl
  let : Module.Finite R E := hfinite
  let P := MvPolynomial (Fin (m + 1)) K
  let ψ : P →ₐ[K] A := projectionCoordinateMap I l
  let ρ : P →ₐ[K] R := aeval u
  have hcomp : R.val.comp ρ = η.comp ψ := by
    ext i; simp only [AlgHom.comp_apply, ρ, ψ, projectionCoordinateMap, aeval_X, Ideal.Quotient.mkₐ_eq_mk]; rfl
  let : Algebra P A := ψ.toRingHom.toAlgebra
  let : Algebra P R := ρ.toRingHom.toAlgebra
  let : Algebra P E := (η.comp ψ).toRingHom.toAlgebra
  let : IsScalarTower P A E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsScalarTower P R E := IsScalarTower.of_algebraMap_eq fun p => congrArg (fun f : P →ₐ[K] E => f p) hcomp.symm
  have hgen : IntermediateField.adjoin K (Set.range u) = ⊤ :=
    IntermediateField.lift_injective R (by rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]; rfl)
  let : IsFractionRing P R := isFractionRing_of_generating_tuple ρ hiR (fun i => X i)
    (by convert hgen using 2; congr 1; funext i; exact aeval_X u i)
  exact (integral_projection_fiber_card_le_finrank I l rfl R E hint z s hzero hproj).trans hrank

theorem linear_normalization_fiber_card_le
    {K : Type*} [Field K] [CharZero K] {n m : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime]
    (l : Fin (m + 1) → MvPolynomial (Fin n) K) (hl : ∀ i, (l i).totalDegree ≤ 1)
    (hi : Function.Injective (projectionCoordinateMap I l))
    (hint : (projectionCoordinateMap I l).IsIntegral)
    (d : ℕ) (hdimdeg : HasProjectiveDimensionDegree I m d)
    (z : Fin (m + 1) → K) (s : Finset (Fin n → K))
    (hzero : ∀ x ∈ s, x ∈ idealZeroLocus I)
    (hproj : ∀ x ∈ s, ∀ i, eval x (l i) = z i) :
    s.card ≤ d :=
  linear_normalization_fiber_card_le_aux (E := FractionRing (MvPolynomial (Fin n) K ⧸ I))
    I l hl hi hint d hdimdeg z s hzero hproj

end
end CCDN
