/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredHilbertPolynomial
import CCDN.ForMathlib.MvPolynomial
import CCDN.Hilbert.PolynomialComparison
import CCDN.Hilbert.PrincipalHilbertPolynomial
import CCDN.Hilbert.ProperHilbertDimension
import CCDN.Hilbert.ProperSectionHilbert
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A strict containment of affine prime ideals strictly lowers the Hilbert dimension. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem prime_ideal_not_le_of_same_positive_dimension
    {K : Type*} [Field K] {n m : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) [I.IsPrime] [J.IsPrime]
    (hI : (filteredHilbertPolynomial I).natDegree = m + 1)
    (hJ : (filteredHilbertPolynomial J).natDegree = m + 1) (hne : I ≠ J) : ¬ I ≤ J := by
  intro h
  have hJtop : J ≠ ⊤ := Ideal.IsPrime.ne_top ‹J.IsPrime›
  obtain ⟨f, hfJ, hfI⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt (lt_of_le_of_ne h hne))
  have hsec : I ⊔ Ideal.span {f} ≤ J := sup_le h (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hfJ))
  have hfdeg : 0 < f.totalDegree := by
    by_contra! h0
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
    have hc : f.coeff 0 ≠ 0 := fun hc => hfI (by rw [he, hc, map_zero]; exact I.zero_mem)
    exact hJtop (Ideal.eq_top_of_isUnit_mem J hfJ (he ▸ (isUnit_iff_ne_zero.mpr hc).map C))
  have hh := (filteredHilbertPolynomial_natDegree_le J _ hJtop
    (filteredCoordinateSpace_finrank_antitone_ideal _ _ hsec)).trans
    (proper_section_hilbert_dimension_leadingCoeff I m hI f hfI hfdeg
      fun ht => hJtop (top_le_iff.mp (ht ▸ hsec))).1
  omega

theorem exists_prime_generator_of_hilbert_dimension {n : ℕ}
    (I : Ideal (MvPolynomial (Fin (n + 2)) ℚ)) [hI : I.IsPrime]
    (hdim : (filteredHilbertPolynomial I).natDegree = n + 1) :
    ∃ p : MvPolynomial (Fin (n + 2)) ℚ, Prime p ∧ 0 < p.totalDegree ∧ I = Ideal.span {p} := by
  have hbot : I ≠ ⊥ := by
    rintro rfl; rw [filteredHilbertPolynomial_bot, Polynomial.natDegree_preHilbertPoly, Fintype.card_fin] at hdim; omega
  obtain ⟨p, hpI, hp⟩ := hI.exists_mem_prime_of_ne_bot hbot
  have hdeg : 0 < p.totalDegree := totalDegree_pos_of_ne_zero_of_not_isUnit hp.ne_zero hp.not_isUnit
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  refine ⟨p, hp, hdeg, by_contra fun hne => prime_ideal_not_le_of_same_positive_dimension
    (Ideal.span {p}) I (principal_filteredHilbertPolynomial_natDegree p hp.ne_zero hdeg) hdim
    (Ne.symm hne) ((Ideal.span_singleton_le_iff_mem I).mpr hpI)⟩

end
end CCDN
