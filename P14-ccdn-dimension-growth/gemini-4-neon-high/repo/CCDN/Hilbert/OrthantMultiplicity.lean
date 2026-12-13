/-
Copyright (c) 2026 Jason Davies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Davies
-/
module

public import CCDN.Hilbert.OrthantHilbertPolynomial

/-! The maximal orthants determine the leading term of the Hilbert polynomial. -/

@[expose] public section
namespace CCDN
noncomputable section

lemma sum_preHilbertPoly_leading {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (dim shift : ι → ℕ) :
    let m := s.sup dim
    let d := (s.filter (fun i => dim i = m)).card
    let P := ∑ i ∈ s, Polynomial.preHilbertPoly ℚ (dim i) (shift i)
    0 < d ∧ P.natDegree = m ∧ P.leadingCoeff = (d : ℚ) / m.factorial := by
  dsimp only
  let m := s.sup dim
  let d := (s.filter (fun i => dim i = m)).card
  let P := ∑ i ∈ s, Polynomial.preHilbertPoly ℚ (dim i) (shift i)
  have hd : 0 < d := Finset.card_pos.mpr <| by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup s hs dim
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he.symm⟩⟩
  have hle : P.natDegree ≤ m := Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => by
    rw [Polynomial.natDegree_preHilbertPoly]; exact Finset.le_sup hi
  have hc : P.coeff m = (d : ℚ) * (m.factorial : ℚ)⁻¹ := by
    simp only [P, Polynomial.finsetSum_coeff]
    have hsum : ∑ i ∈ s, (Polynomial.preHilbertPoly ℚ (dim i) (shift i)).coeff m =
        ∑ i ∈ s, if dim i = m then (m.factorial : ℚ)⁻¹ else 0 := Finset.sum_congr rfl fun i hi => by
      by_cases he : dim i = m
      · rw [he, Polynomial.coeff_preHilbertPoly_self, ite_eq_left rfl]
      · rw [ite_eq_right he]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          (by rw [Polynomial.natDegree_preHilbertPoly]; exact lt_of_le_of_ne (Finset.le_sup hi) he)
    rw [hsum, ← Finset.sum_filter]; simp [d]
  have hc0 : P.coeff m ≠ 0 := by
    rw [hc]; exact mul_ne_zero (by exact_mod_cast hd.ne') (inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero m))
  have he : P.natDegree = m := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc0)
  exact ⟨hd, he, by rw [Polynomial.leadingCoeff, he, hc, div_eq_mul_inv]⟩

open Classical in
def lowerSetOrthantPatterns {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (B : ℕ) : Finset (σ → Fin (B + 1)) :=
  Finset.univ.filter fun b => (fun i => (b i).val) ∈ S

open Classical in
lemma lowerSetOrthantPolynomial_eq_sum {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (B : ℕ) :
    lowerSetOrthantPolynomial S B =
      ∑ b ∈ lowerSetOrthantPatterns S B,
        Polynomial.preHilbertPoly ℚ (Fintype.card (orthantFree b)) (orthantBaseDegree b) := by
  simp only [lowerSetOrthantPolynomial, lowerSetOrthantPatterns, Finset.sum_filter]

theorem lowerSet_eventually_polynomial_positive {σ : Type*} [Fintype σ]
    (S : Set (σ → ℕ)) (hS : IsLowerSet S) (hSne : S.Nonempty) :
    ∃ (P : Polynomial ℚ) (d : ℕ), 0 < d ∧ P.natDegree ≤ Fintype.card σ ∧
      P.leadingCoeff = (d : ℚ) / P.natDegree.factorial ∧
      ∃ N : ℕ, ∀ n ≥ N, P.eval (n : ℚ) =
        (Nat.card {a : σ → ℕ // a ∈ S ∧ ∑ i, a i ≤ n} : ℚ) := by
  classical
  obtain ⟨B, _, hB⟩ := lowerSet_clamp_stabilizes S hS
  have hs : (lowerSetOrthantPatterns S B).Nonempty := by
    obtain ⟨a, ha⟩ := hSne
    exact ⟨exponentPattern B a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hB a).mp ha⟩⟩
  obtain ⟨hd, hdeg, hlc⟩ := sum_preHilbertPoly_leading (lowerSetOrthantPatterns S B) hs
    (fun b => Fintype.card (orthantFree b)) orthantBaseDegree
  have hPe := lowerSetOrthantPolynomial_eq_sum S B
  exact ⟨lowerSetOrthantPolynomial S B, _, hd,
    by rw [hPe, hdeg]; exact Finset.sup_le fun _ _ => Fintype.card_subtype_le _,
    by rw [hPe, hdeg]; exact hlc, Fintype.card σ * B, lowerSetOrthantPolynomial_eval S B hB⟩

end
end CCDN
