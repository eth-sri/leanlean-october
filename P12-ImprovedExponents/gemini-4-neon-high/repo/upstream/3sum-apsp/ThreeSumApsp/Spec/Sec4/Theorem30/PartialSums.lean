/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Spec.Sec4.Theorem30.QueryLists

public section

namespace ThreeSumApsp.Spec

variable {L : ℕ} {encA encB : Leaf L → ℤ} {A B : ℤ} (hA : ∀ τ, |encA τ| ≤ A)
  (hB : ∀ τ, |encB τ| ≤ B)

include hA hB

theorem mul_nonneg_of_abs_le : 0 ≤ A * B :=
  mul_nonneg ((abs_nonneg _).trans (hA fun _ => Term.P0))
    ((abs_nonneg _).trans (hB fun _ => Term.P0))

private theorem abs_mul_le (τ : Leaf L) : |encA τ * encB τ| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul (hA τ) (hB τ) (abs_nonneg _) ((abs_nonneg _).trans (hA τ))

theorem abs_dpValue_le (e : ℕ) (π : Cube L) : |dpValue encA encB e π| ≤ 10 ^ e * (A * B) := by
  have hAB := mul_nonneg_of_abs_le hA hB
  induction e generalizing π with
  | zero => rw [dpValue, pow_zero, one_mul]; exact abs_mul_le hA hB _
  | succ e ih =>
    rw [dpValue]
    split_ifs with h
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ => ih _).trans ?_)
      rw [Finset.sum_const, Finset.card_univ, card_term, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl
    · rw [abs_zero]; positivity

theorem abs_dp_partial_sum_le (e : ℕ) (π : Cube L) (ℓ : Fin L) (k : ℕ) :
    |((tenValues (dpValueD (arrT encA) (arrT encB) e) (digitsC π) ℓ).take k).sum|
      ≤ 10 ^ (e + 1) * (A * B) := by
  refine (List.abs_sum_take_map_le (List.range 10) _ (B := 10 ^ e * (A * B)) (fun d hd => ?_) k).trans
    (le_of_eq (by rw [List.length_range]; push_cast; ring))
  have hd' : d < 10 := List.mem_range.mp hd
  have hcube : (digitsC π).set ℓ d = digitsC (Cube.replace π ℓ (termOfIdx ⟨d, hd'⟩)) := by
    rw [digitsC_replace]; exact congrArg _ (congrArg Fin.val (termEquiv.apply_symm_apply ⟨d, hd'⟩).symm)
  rw [hcube, dpValueD_digitsC]; exact abs_dpValue_le hA hB e _

theorem abs_query_partial_sum_le {m t : ℕ} (ht : t ≤ m) {η : OutStr L}
    (hη : (innerSetO η).card = m) (k : ℕ) :
    |((queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB))
        (digitsO η)).take k).sum| ≤ 10 ^ m * (A * B) := by
  have hcount : ((lowLeaves m t η).card : ℤ)
      + ∑ π ∈ (Vsets m t η).biUnion (BV η), ((Cube.leaves π).card : ℤ) = 10 ^ m := by
    exact_mod_cast Lemma28.card_leaves m t ht η hη
  refine (List.abs_sum_take_le_sum_abs _ k).trans ?_
  rw [queryTerms, List.map_append, List.sum_append, List.map_map, List.map_map,
    sum_lowList ht hη, sum_boxesOf ht hη]
  refine (add_le_add
    (Finset.sum_le_sum (g := fun _ => A * B) fun τ _ => by
      simp only [Function.comp]; rw [leafProduct_digitsT]; exact abs_mul_le hA hB τ)
    (Finset.sum_le_sum (g := fun π => ((Cube.leaves π).card : ℤ) * (A * B)) fun π _ => by
      simp only [Function.comp, storedD]
      rw [Cube.card_leaves, card_starLevels, dpValueD_digitsC]; push_cast; exact abs_dpValue_le hA hB _ π)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← add_mul, hcount]

end ThreeSumApsp.Spec
