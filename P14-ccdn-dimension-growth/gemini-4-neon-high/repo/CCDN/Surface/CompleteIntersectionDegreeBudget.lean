/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
public import CCDN.Surface.CurveComponents
import CCDN.Algebra.BinomialSectionBound
import CCDN.Algebra.CoordinatePowerGeneration
import CCDN.Hilbert.FilteredComponentDegreeBudget
import CCDN.Hilbert.FilteredHilbertLinearity
import CCDN.Hilbert.PrimeComponentTranscendence

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

theorem polynomialSection_minimalPrime_degrees_exist
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ d : minimalPrimeComponents (polynomialSectionIdeal f g) → ℕ,
      (∀ P, HasAffineCurveDegree P.val (d P)) ∧
        ∑ P, d P ≤ f.totalDegree * g.totalDegree := by
  classical
  set C := f.totalDegree * g.totalDegree
  set T := f.totalDegree + g.totalDegree
  have hex (P : minimalPrimeComponents (polynomialSectionIdeal f g)) :
      ∃ d : ℕ, HasAffineCurveDegree P.val d := by
    have hbd (N : ℕ) (hN : T ≤ N) :
        Module.finrank ℚ (filteredCoordinateSpace P.val N) ≤ C * (N + 2) := by
      have hh := filteredCoordinateSpace_codim_two_bound hf.prime hfg P.val
        (le_minimalPrimeComponents P.property (polynomialSectionIdeal_first_mem f g))
        (le_minimalPrimeComponents P.property (polynomialSectionIdeal_second_mem f g)) hN
      simp only [Nat.choose_one_right] at hh
      exact hh.trans (Nat.mul_le_mul_left _ (by omega))
    obtain ⟨d, _, h⟩ := filteredCoordinateSpace_eventually_linear P.val (C * (T + 2)) fun N _ => by
      by_cases hTN : T ≤ N
      · exact (hbd N hTN).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
      · exact ((Submodule.finrank_mono (filteredCoordinateSpace_mono P.val (by omega : N ≤ T))).trans
          (hbd T le_rfl)).trans (Nat.le_mul_of_pos_right _ (by omega))
    exact ⟨d, h⟩
  choose d hd using hex
  exact ⟨d, hd, polynomialSection_minimalPrime_curveDegree_sum_le f g hf hfg d hd⟩

theorem exists_completeIntersection_curve_components
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g) :
    ∃ S : Finset (Ideal (CoordinatePolynomial 3)),
      ∃ d : Ideal (CoordinatePolynomial 3) → ℕ,
        (∀ P ∈ S, IsSectionCurve f g P (d P)) ∧
        zeroLocus f ∩ zeroLocus g = ⋃ P ∈ S, idealZeroLocus P ∧
        (∑ P ∈ S, d P) ≤ f.totalDegree * g.totalDegree ∧
        (∀ P ∈ S, (polynomialSectionIdeal f g).IsMinimalPrime P) := by
  classical
  let T := minimalPrimeComponents (polynomialSectionIdeal f g)
  obtain ⟨δ, hδ, hsumδ⟩ := polynomialSection_minimalPrime_degrees_exist f g hf hfg
  let d (P : Ideal (CoordinatePolynomial 3)) := if hP : P ∈ T then δ ⟨P, hP⟩ else 0
  let S := T.filter fun P => (idealZeroLocus P).Nonempty
  have hd (P : T) : d P.val = δ P := by simp only [d, dite_eq_left P.property]; rfl
  refine ⟨S, d, fun P hP => ?_, ?_, ?_, fun P hP => mem_minimalPrimeComponents.mp (Finset.mem_filter.mp hP).1⟩
  · obtain ⟨hPT, z, hz⟩ := Finset.mem_filter.mp hP
    have hmin := mem_minimalPrimeComponents.mp hPT
    have := hmin.isPrime
    have hht := Ideal.height_eq_two_of_mem_minimalPrimes_span_pair hf.prime hfg hmin
    have hdeg : HasAffineCurveDegree P (d P) := hd ⟨P, hPT⟩ ▸ hδ ⟨P, hPT⟩
    exact ⟨⟨hmin.isPrime, hht, hmin.le (polynomialSectionIdeal_first_mem f g), hdeg⟩,
      hmin.le (polynomialSectionIdeal_second_mem f g), height_two_eventual_slope_pos_of_point P hht z hz hdeg⟩
  · ext x; constructor
    · intro hx
      have hxi : x ∈ ⋃ P ∈ T, idealZeroLocus P := by
        rw [← idealZeroLocus_eq_union_minimalPrimeComponents, idealZeroLocus_polynomialSectionIdeal]; exact hx
      obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hxi
      obtain ⟨hPT, hxP⟩ := Set.mem_iUnion.mp hxP
      exact Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨hPT, x, hxP⟩, hxP⟩⟩
    · intro hx
      obtain ⟨P, hxP⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hPS, hxP⟩ := Set.mem_iUnion.mp hxP
      have hmin := mem_minimalPrimeComponents.mp (Finset.mem_filter.mp hPS).1
      exact ⟨hxP f (hmin.le (polynomialSectionIdeal_first_mem f g)),
        hxP g (hmin.le (polynomialSectionIdeal_second_mem f g))⟩
  · calc _ ≤ ∑ P ∈ T, d P := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; omega)
      _ = ∑ P, δ P := by rw [← Finset.sum_coe_sort T d]; exact Finset.sum_congr rfl fun P _ => hd P
      _ ≤ _ := hsumδ

end
end CCDN
