/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.ForMathlib.StandardExponents
public import CCDN.Hilbert.FilteredIntersection
import CCDN.Hilbert.OrthantMultiplicity
import CCDN.Hilbert.StandardMonomials
import Mathlib.Order.Interval.Set.Infinite

/-! Existence, uniqueness and positive integral multiplicity of the filtered Hilbert polynomial. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

def standardExponentVectors {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (m : MonomialOrder σ) : Set (σ → ℕ) :=
  {a | Finsupp.equivFunOnFinite.symm a ∈ Ideal.standardExponents I m}

lemma standardExponentVectors_lower {K σ : Type*} [Field K] [Fintype σ]
    (I : Ideal (MvPolynomial σ K)) (m : MonomialOrder σ) :
    IsLowerSet (standardExponentVectors I m) :=
  fun _ _ hab hb => Ideal.isLowerSet_standardExponents I m (fun i => hab i) hb

lemma standardExponentVectors_nonempty {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) :
    (standardExponentVectors I MonomialOrder.degLex).Nonempty := by
  obtain ⟨r, hr, _, hmem⟩ := Ideal.exists_standard_representative_degLex I 1
  have hr0 : r ≠ 0 := fun hz => hI (Ideal.eq_top_of_isUnit_mem I (by simpa [hz] using hmem) isUnit_one)
  obtain ⟨a, ha⟩ := support_nonempty.mpr hr0
  exact ⟨Finsupp.equivFunOnFinite a, by
    change Finsupp.equivFunOnFinite.symm (Finsupp.equivFunOnFinite a) ∈
      Ideal.standardExponents I MonomialOrder.degLex
    rw [Equiv.symm_apply_apply]; exact hr ha⟩

lemma filteredCoordinateSpace_finrank_eq_vector_card {K σ : Type*} [Field K]
    [Fintype σ] [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (N : ℕ) :
    Module.finrank K (filteredCoordinateSpace I N) =
      Nat.card {a : σ → ℕ // a ∈ standardExponentVectors I MonomialOrder.degLex ∧ ∑ i, a i ≤ N} := by
  rw [filteredCoordinateSpace_finrank_eq_standard_card]
  exact Nat.card_congr <| Finsupp.equivFunOnFinite.subtypeEquiv fun a => by
    simp [Ideal.boundedStandardExponents, standardExponentVectors, Finsupp.degree_eq_sum]

theorem filteredCoordinateSpace_eventually_polynomial {K σ : Type*} [Field K]
    [Fintype σ] [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) :
    ∃ P : Polynomial ℚ, ∃ N : ℕ, ∀ n ≥ N,
      P.eval (n : ℚ) = (Module.finrank K (filteredCoordinateSpace I n) : ℚ) := by
  obtain ⟨P, N, hN⟩ := lowerSet_eventually_polynomial
    (standardExponentVectors I MonomialOrder.degLex) (standardExponentVectors_lower I MonomialOrder.degLex)
  exact ⟨P, N, fun n hn => by rw [filteredCoordinateSpace_finrank_eq_vector_card]; exact hN n hn⟩

lemma polynomial_eq_of_eventual_nat_eval_eq (P Q : Polynomial ℚ)
    (h : ∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  obtain ⟨N, hN⟩ := h
  refine Polynomial.eq_of_infinite_eval_eq P Q
    (((Set.Ici_infinite N).image (Nat.cast_injective (R := ℚ)).injOn).mono ?_)
  rintro _ ⟨n, hn, rfl⟩; exact hN n hn

def filteredHilbertPolynomial {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) : Polynomial ℚ :=
  (filteredCoordinateSpace_eventually_polynomial I).choose

structure HasAffineDimensionDegree {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) (m d : ℕ) : Prop where
  natDegree_eq : (filteredHilbertPolynomial I).natDegree = m
  leadingCoeff_eq : (filteredHilbertPolynomial I).leadingCoeff = (d : ℚ) / m.factorial

abbrev HasProjectiveDimensionDegree {K σ : Type*} [Field K] [Fintype σ] [LinearOrder σ]
    (I : Ideal (MvPolynomial σ K)) (m d : ℕ) : Prop :=
  HasAffineDimensionDegree I (m + 1) d

theorem filteredHilbertPolynomial_spec {K σ : Type*} [Field K] [Fintype σ]
    [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) :
    ∃ N : ℕ, ∀ n ≥ N, (filteredHilbertPolynomial I).eval (n : ℚ) =
      (Module.finrank K (filteredCoordinateSpace I n) : ℚ) :=
  (filteredCoordinateSpace_eventually_polynomial I).choose_spec

theorem filteredHilbertPolynomial_eq_of_eventual {K σ : Type*} [Field K]
    [Fintype σ] [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (P : Polynomial ℚ)
    (hP : ∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℚ) =
      (Module.finrank K (filteredCoordinateSpace I n) : ℚ)) :
    filteredHilbertPolynomial I = P := by
  obtain ⟨N, hN⟩ := filteredHilbertPolynomial_spec I; obtain ⟨M, hM⟩ := hP
  exact polynomial_eq_of_eventual_nat_eval_eq _ _
    ⟨max N M, fun n hn => by rw [hN n ((le_max_left _ _).trans hn), hM n ((le_max_right _ _).trans hn)]⟩

theorem filteredHilbertPolynomial_positive_multiplicity {K σ : Type*} [Field K]
    [Fintype σ] [LinearOrder σ] (I : Ideal (MvPolynomial σ K)) (hI : I ≠ ⊤) :
    ∃ d : ℕ, 0 < d ∧
      (filteredHilbertPolynomial I).natDegree ≤ Fintype.card σ ∧
      (filteredHilbertPolynomial I).leadingCoeff =
        (d : ℚ) / (filteredHilbertPolynomial I).natDegree.factorial := by
  obtain ⟨P, d, hd, hdeg, hlc, N, hN⟩ := lowerSet_eventually_polynomial_positive
    (standardExponentVectors I MonomialOrder.degLex)
    (standardExponentVectors_lower I MonomialOrder.degLex) (standardExponentVectors_nonempty I hI)
  have he : filteredHilbertPolynomial I = P := filteredHilbertPolynomial_eq_of_eventual I P
    ⟨N, fun n hn => by rw [filteredCoordinateSpace_finrank_eq_vector_card]; exact hN n hn⟩
  exact ⟨d, hd, he.symm ▸ hdeg, he.symm ▸ hlc⟩

end
end CCDN
