/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
public import CCDN.Surface.CurveComponents
import CCDN.Algebra.BinomialSectionBound
import CCDN.Hilbert.FilteredComponentDegreeBudget
import CCDN.Hilbert.PolynomialComparison
import CCDN.Hilbert.PrimeComponentTranscendence

/-! Decompose a proper affine surface section into prime curves with
an additive degree budget, using the filtered Hilbert polynomial. -/

@[expose] public section
namespace CCDN

open Polynomial in
private theorem curve_degree_of_bound (I : Ideal (CoordinatePolynomial 3)) (hI : I ≠ ⊤)
    (b T : ℕ) (h : ∀ n ≥ T, affineHilbertFunction I n ≤ b * (1 + n)) :
    ∃ d, HasAffineCurveDegree I d := by
  let P := filteredHilbertPolynomial I
  obtain ⟨N, hN⟩ := filteredHilbertPolynomial_spec I
  change ∀ n ≥ N, P.eval (n : ℚ) = (affineHilbertFunction I n : ℚ) at hN
  have hP : P.natDegree ≤ 1 := by
    refine (polynomial_natDegree_le_of_eventual_nat_eval_le P (Polynomial.C (b : ℚ) *
      (Polynomial.X + Polynomial.C 1)) (filteredHilbertPolynomial_leadingCoeff_pos I hI)
      ⟨N + T, fun n hn => ?_⟩).trans ((natDegree_C_mul_le ..).trans ?_)
    · rw [hN n (by omega), eval_C_mul, eval_add, eval_X, eval_C, add_comm (n : ℚ)]
      exact_mod_cast h n (by omega)
    · simp
  obtain ⟨d, hd⟩ : ∃ d : ℕ, P.coeff 1 = d := by
    rcases hP.eq_or_lt with e | e
    · obtain ⟨d, _, _, h⟩ := filteredHilbertPolynomial_positive_multiplicity I hI
      rw [← e, coeff_natDegree, h]
      exact ⟨d, by unfold P at e; simp [e]⟩
    · exact ⟨0, by simp [coeff_eq_zero_of_natDegree_lt e]⟩
  refine ⟨d, N, (affineHilbertFunction I N : ℤ) - d * N, fun m hm => ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [← hN m hm, ← hN N le_rfl, eq_X_add_C_of_natDegree_le_one hP]
  simp [hd]

/-- A proper section in affine three-space is covered exactly by a finite
set of rational prime curves. Their positive Hilbert degrees sum to
at most the product of the two equation degrees. All components and degrees
are constructed, including the case of an empty common zero set. -/
theorem exists_completeIntersection_curve_components
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ S : Finset (Ideal (CoordinatePolynomial 3)),
      ∃ d : Ideal (CoordinatePolynomial 3) → ℕ,
        (∀ P ∈ S, IsSectionCurve f g P (d P)) ∧
        zeroLocus f ∩ zeroLocus g = ⋃ P ∈ S, idealZeroLocus P ∧
        ∑ P ∈ S, d P ≤ f.totalDegree * g.totalDegree := by
  let T := minimalPrimeComponents (polynomialSectionIdeal f g)
  have hex (P) (hP : P ∈ T) : ∃ d, IsSectionCurve f g P d := by
    have h := mem_minimalPrimeComponents.mp hP
    have  := h.isPrime
    have he := Ideal.height_eq_two_of_mem_minimalPrimes_span_pair hf.prime hfg h
    have h1 := h.le (polynomialSectionIdeal_first_mem f g)
    have h2 := h.le (polynomialSectionIdeal_second_mem f g)
    obtain ⟨d, hd⟩ := curve_degree_of_bound P h.isPrime.ne_top
      (f.totalDegree * g.totalDegree) (f.totalDegree + g.totalDegree) (fun n hn => by
        simpa [Nat.choose_one_right, affineHilbertFunction] using
          filteredCoordinateSpace_codim_two_bound (n := 1) hf.prime hfg P h1 h2 hn)
    exact ⟨d, ⟨h.isPrime, he, h1, hd⟩, h2, height_two_eventual_slope_pos P he hd⟩
  choose! d hd using hex
  exact ⟨T, d, hd, (idealZeroLocus_polynomialSectionIdeal f g).symm.trans
    (idealZeroLocus_eq_union_minimalPrimeComponents _), surface_prime_curve_degree_sum_le
    f g hf hfg T d (fun P hp => ⟨(hd P hp).toIsSurfaceCurve, (hd P hp).mem_right⟩)⟩

end CCDN
