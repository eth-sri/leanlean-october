/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
public import CCDN.Surface.CurveComponents
import CCDN.ForMathlib.KrullHeight
import CCDN.Plane.Bezout
import CCDN.Surface.CompleteIntersectionDegreeBudget
import CCDN.Surface.NonlinearCount

@[expose] public section
namespace CCDN
noncomputable section

theorem surface_prime_curve_degree_sum_le
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (Ideal (CoordinatePolynomial 3)))
    (δ : Ideal (CoordinatePolynomial 3) → ℕ)
    (hS : ∀ P ∈ S, IsSurfaceCurve f P (δ P) ∧ g ∈ P) :
    ∑ P ∈ S, δ P ≤ f.totalDegree * g.totalDegree := by
  classical
  let T := minimalPrimeComponents (polynomialSectionIdeal f g)
  obtain ⟨d, hd, hsum⟩ := polynomialSection_minimalPrime_degrees_exist f g hf hfg
  let e (P : Ideal (CoordinatePolynomial 3)) := if hP : P ∈ T then d ⟨P, hP⟩ else 0
  have hST : S ⊆ T := fun P hPS => by
    obtain ⟨⟨hP, hht, hfP, _⟩, hgP⟩ := hS P hPS
    have : P.IsPrime := hP
    have hle : polynomialSectionIdeal f g ≤ P := Ideal.span_le.mpr fun x hx => by
      rcases hx with rfl | hx; exact hfP; rw [Set.mem_singleton_iff.mp hx]; exact hgP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
    have : Q.IsPrime := hQ.isPrime
    have hQht := Ideal.height_eq_two_of_mem_minimalPrimes_span_pair hf.prime hfg hQ
    have : Q = P := by
      by_contra hne
      have := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hQP hne)
      rw [hQht, hht] at this; norm_num at this
    exact mem_minimalPrimeComponents.mpr (this ▸ hQ)
  have he (P : T) : e P.val = d P := by simp only [e, dite_eq_left P.property]; rfl
  calc _ = ∑ P ∈ S, e P := Finset.sum_congr rfl fun P hPS =>
        (affineCurveDegree_unique (hS P hPS).1.degree (hd ⟨P, hST hPS⟩)).trans (he ⟨P, hST hPS⟩).symm
    _ ≤ ∑ P ∈ T, e P := Finset.sum_le_sum_of_subset_of_nonneg hST (by intros; omega)
    _ = ∑ P, d P := by rw [← Finset.sum_coe_sort T e]; exact Finset.sum_congr rfl fun P _ => he P
    _ ≤ _ := hsum

open Classical in
theorem surface_curve_crossing_count_le
    (f g h : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (Ideal (CoordinatePolynomial 3)))
    (δ : Ideal (CoordinatePolynomial 3) → ℕ)
    (hS : ∀ P ∈ S, IsSurfaceCurve f P (δ P) ∧ g ∈ P) (B : ℝ) :
    count (⋃ P ∈ S.filter (fun P => h ∉ P), idealZeroLocus P ∩ zeroLocus h) B ≤
      f.totalDegree * g.totalDegree * h.totalDegree := by
  classical
  let T := S.filter fun P => h ∉ P
  calc _ ≤ ∑ P ∈ T, count (idealZeroLocus P ∩ zeroLocus h) B := count_biUnion_finset_le T _ B
    _ ≤ ∑ P ∈ T, δ P * h.totalDegree := Finset.sum_le_sum fun P hPT => by
        obtain ⟨hPS, hhP⟩ := Finset.mem_filter.mp hPT
        have := (hS P hPS).1.isPrime
        exact count_curve_section_le P (hS P hPS).1.degree h hhP B
    _ = (∑ P ∈ T, δ P) * h.totalDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (surface_prime_curve_degree_sum_le f g hf hfg T δ
        fun P hP => hS P (Finset.mem_filter.mp hP).1)

end
end CCDN
