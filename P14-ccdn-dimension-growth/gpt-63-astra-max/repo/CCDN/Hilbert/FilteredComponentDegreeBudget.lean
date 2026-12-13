/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.FilteredPrimeDecomposition
public import CCDN.Surface.CurveComponents
import CCDN.Algebra.BinomialSectionBound
import CCDN.Hilbert.FilteredComponentRank

/-! Additivity of the leading filtered dimension bounds the total degree of
the curve components of a two-equation section. -/

@[expose] public section
namespace CCDN
noncomputable section
open MvPolynomial

/-- Distinct prime curves of height two contained in a proper surface
section have total degree at most the product of the equation degrees. -/
theorem surface_prime_curve_degree_sum_le
    (f g : CoordinatePolynomial 3) (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (Ideal (CoordinatePolynomial 3)))
    (δ : Ideal (CoordinatePolynomial 3) → ℕ)
    (hS : ∀ P ∈ S, IsSurfaceCurve f P (δ P) ∧ g ∈ P) :
    ∑ P ∈ S, δ P ≤ f.totalDegree * g.totalDegree := by
  let I := polynomialSectionIdeal f g
  have hp (i : S) := (hS i i.property).1.isPrime
  have hle (i : S) : I ≤ i.val := by
    apply Ideal.span_le.mpr
    simp [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨(hS i i.property).1.mem, (hS i i.property).2⟩
  have ha (i j : S) (h : i.val ≤ j.val) : i = j := by
    have := hp i
    have := hp j
    rcases h.eq_or_lt with e | e
    · exact Subtype.ext e
    have hh := Ideal.height_add_one_le_of_lt_of_isPrime e
    rw [(hS i i.property).1.height_eq, (hS j j.property).1.height_eq] at hh
    norm_num at hh
  obtain ⟨D, hD⟩ := prime_components_filtered_rank_lower I Subtype.val hp hle ha
  choose M c hc using fun i : S => (hS i i.property).1.degree
  rw [← Finset.sum_coe_sort]
  by_contra! h
  let b := f.totalDegree * g.totalDegree
  let N := b * (1 + D) + (∑ i, c i).natAbs + Finset.univ.sup M + f.totalDegree + g.totalDegree + 1
  have hb := (hD N).trans (filteredCoordinateSpace_codim_two_bound (n := 1) hf.prime hfg I
    (polynomialSectionIdeal_first_mem f g) (polynomialSectionIdeal_second_mem f g) (by omega))
  rw [Nat.choose_one_right] at hb
  have hl := Int.ofNat_le.mpr hb
  change ((∑ i : S, affineHilbertFunction i.val N : ℕ) : ℤ) ≤ ((b * (1 + (D + N)) : ℕ) : ℤ) at hl
  have hn (i : S) : M i ≤ N := by
    have : M i ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ i)
    omega
  rw [Nat.cast_sum] at hl
  simp_rw [fun i => hc i N (hn i)] at hl
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.add_assoc, Nat.mul_add] at hl
  have hm := Nat.mul_le_mul_right N (show b + 1 ≤ ∑ i : S, δ i from h)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

end
end CCDN
