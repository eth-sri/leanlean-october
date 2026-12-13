/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import CCDN.Hilbert.BoundedDegreeFunctionFieldRank
import CCDN.Hilbert.CoordinateIndependence
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Hilbert dimension equals transcendence-basis cardinality, preserved by integral embeddings. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem exists_hilbert_coordinate_transcendence_basis
    {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] :
    ∃ U : Set σ, Nat.card U = (filteredHilbertPolynomial I).natDegree ∧
      IsTranscendenceBasis K (fun i : U => (Ideal.Quotient.mk I) (X i.1)) := by
  classical
  let A := MvPolynomial σ K ⧸ I
  let F := FractionRing A
  let φ := IsScalarTower.toAlgHom K A F
  obtain ⟨d, _, _, hd⟩ := filteredHilbertPolynomial_positive_multiplicity I (Ideal.IsPrime.ne_top ‹I.IsPrime›)
  obtain ⟨U, hU, hAI⟩ := exists_hilbert_dimension_independent_coordinates I (Ideal.IsPrime.ne_top ‹I.IsPrime›)
  let R := IntermediateField.adjoin K (Set.range fun i : U => φ ((Ideal.Quotient.mk I) (X i.1)))
  let u : U → R := fun i => ⟨φ ((Ideal.Quotient.mk I) (X i.1)), IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  have huF : AlgebraicIndependent K (fun i : U => φ ((Ideal.Quotient.mk I) (X i.1))) :=
    hAI.map' (IsFractionRing.injective A F)
  have hdim : (filteredHilbertPolynomial I).natDegree = Fintype.card U := by
    simpa only [Nat.card_eq_fintype_card] using hU.symm
  have ⟨hfin, _⟩ := hilbert_functionField_finite_rank_le (F := F) I d
    ⟨hdim, by simpa only [← hdim] using hd⟩ (fun i : U => X i.1) (fun _ => by simp)
    u (AlgebraicIndependent.of_comp R.val huF) (fun _ => rfl)
  let : Module.Finite R F := hfin
  have hBF : IsTranscendenceBasis K (fun i : U => φ ((Ideal.Quotient.mk I) (X i.1))) :=
    huF.isTranscendenceBasis_iff_isAlgebraic.mpr
      (IntermediateField.isAlgebraic_adjoin_iff_top.mp ⟨fun x => (IsIntegral.of_finite R x).isAlgebraic⟩)
  exact ⟨U, hU, IsTranscendenceBasis.of_comp φ (IsFractionRing.injective A F) hBF⟩

theorem hilbert_dimension_eq_transcendence_basis_card
    {K σ ι : Type*} [Field K] [Fintype σ] [LinearOrder σ] [Fintype ι]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (x : ι → MvPolynomial σ K ⧸ I) (hx : IsTranscendenceBasis K x) :
    (filteredHilbertPolynomial I).natDegree = Fintype.card ι := by
  classical
  obtain ⟨U, hU, hBU⟩ := exists_hilbert_coordinate_transcendence_basis I
  have hcard : Fintype.card U = Fintype.card ι := by
    simpa only [Cardinal.mk_fintype, Cardinal.lift_natCast, Nat.cast_inj] using hBU.lift_cardinalMk_eq hx
  rw [Nat.card_eq_fintype_card] at hU; omega

theorem integral_embedding_hilbert_dimension_eq
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [LinearOrder σ] [LinearOrder τ]
    (I : Ideal (MvPolynomial σ K)) [I.IsPrime] (J : Ideal (MvPolynomial τ K)) [J.IsPrime]
    (ψ : (MvPolynomial σ K ⧸ I) →ₐ[K] (MvPolynomial τ K ⧸ J))
    (hψ : Function.Injective ψ) (hint : ψ.IsIntegral) :
    (filteredHilbertPolynomial I).natDegree = (filteredHilbertPolynomial J).natDegree := by
  classical
  let : Algebra (MvPolynomial σ K ⧸ I) (MvPolynomial τ K ⧸ J) := ψ.toRingHom.toAlgebra
  let : IsScalarTower K (MvPolynomial σ K ⧸ I) (MvPolynomial τ K ⧸ J) := IsScalarTower.of_algHom ψ
  let : FaithfulSMul (MvPolynomial σ K ⧸ I) (MvPolynomial τ K ⧸ J) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hψ
  let : Algebra.IsAlgebraic (MvPolynomial σ K ⧸ I) (MvPolynomial τ K ⧸ J) :=
    ⟨fun x => (show IsIntegral _ x from hint x).isAlgebraic⟩
  obtain ⟨U, hU, hBU⟩ := exists_hilbert_coordinate_transcendence_basis I
  have hJ := hilbert_dimension_eq_transcendence_basis_card J _ (hBU.algebraMap_comp (A := MvPolynomial τ K ⧸ J))
  rw [Nat.card_eq_fintype_card] at hU; exact hU.symm.trans hJ.symm

end
end CCDN
