/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ThreeSumApsp.Sec4.Boxes

public section

open Finset

namespace ThreeSumApsp

@[simp] theorem mem_boxes {L m t : ℕ} {π : Cube L} : π ∈ boxes L m t ↔ IsBox m t π := by simp [boxes]

@[simp] theorem mem_boxesWithStars {L m t e : ℕ} {π : Cube L} :
    π ∈ boxesWithStars L m t e ↔ IsBox m t π ∧ (Cube.starLevels π).card = e := by
  simp [boxesWithStars, boxes]

theorem Lemma29.card_filter (L m t f : ℕ) (hmL : m ≤ L) (hf : f ≤ m - t) :
    ((boxes L m t).filter fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card
      = (f + 1) * beta L m (m - f) := by
  have hP0 : (univ.filter fun τ : Leaf L => (P0Levels τ).card = f).card = beta L m (m - f) := by
    rw [← card_filter_order_eq hmL (m - f) (Nat.sub_le _ _)]
    exact congrArg card (ext fun τ => by rw [mem_filter, mem_filter, order]; simp only [mem_univ, true_and]; omega)
  rw [show (f + 1) * beta L m (m - f) = ((univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1)).card by
    rw [card_product, hP0, card_range, mul_comm]]
  refine card_bij' (fun π _ => (Cube.starsToP0 π, (Cube.starLevels π).card))
    (fun p _ => starLowest p.2 p.1)
    (fun π hπ => by
      have := (mem_filter.1 hπ).2
      simp only [mem_product, mem_filter, mem_univ, true_and, mem_range, card_P0Levels_starsToP0]; omega)
    (fun p hp => by
      have hτ := (mem_filter.1 (mem_product.1 hp).1).2
      rw [mem_filter, mem_boxes, ← card_P0Levels_starsToP0, starsToP0_starLowest]
      exact ⟨isBox_starLowest m t p.2 p.1 (by omega), hτ⟩)
    (fun π hπ => (eq_starLowest_starsToP0 π (mem_boxes.1 (mem_filter.1 hπ).1).2).symm)
    fun p hp => by
      have hτ := (mem_filter.1 (mem_product.1 hp).1).2; have he := mem_range.1 (mem_product.1 hp).2
      rw [starsToP0_starLowest, starLevels_starLowest, card_lowest, hτ, min_eq_left (by omega)]

theorem lemma_29_count (L m t : ℕ) (hL : 10 * m ≤ L) (ht : t ≤ m) :
    (boxes L m t).card ≤ (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d := by
  have hsort : (boxes L m t).card = ∑ f ∈ range (m - t + 1),
      ((boxes L m t).filter fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card :=
    card_eq_sum_card_fiberwise fun _ hπ => by
      have := (mem_boxes.1 (mem_coe.1 hπ)).1; simp only [coe_range, Set.mem_Iio]; omega
  have hreflect : ∑ f ∈ range (m - t + 1), beta L m (m - f) = ∑ d ∈ Finset.Icc t m, beta L m d := by
    rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
    exact sum_congr (ext fun _ => by simp only [mem_Ico, mem_Icc]; omega) fun _ _ => rfl
  rw [hsort, ← hreflect, mul_sum]
  exact sum_le_sum fun f hf => by
    have := mem_range.1 hf; rw [Lemma29.card_filter L m t f (by omega) (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)

theorem Lemma29.no_stars {L : ℕ} (m t : ℕ) (π : Cube L) :
    π ∈ boxesWithStars L m t 0 ↔ ∃ τ : Leaf L, (P0Levels τ).card ≤ m - t ∧ π = Cube.ofLeaf τ := by
  rw [mem_boxesWithStars]
  exact ⟨fun ⟨hbox, hstar⟩ => ⟨Cube.starsToP0 π, card_P0Levels_starsToP0 π ▸ hbox.1,
      Cube.eq_ofLeaf_of_starLevels_eq_empty π (card_eq_zero.1 hstar)⟩,
    fun ⟨τ, hτ, h⟩ => h ▸ by rw [IsBox, Cube.starLevels_ofLeaf, Cube.P0Levels_ofLeaf]; simpa using hτ⟩

theorem Lemma29.val_ofLeaf {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) :
    Cube.val a b (Cube.ofLeaf τ) = Phi τ a * Psi τ b := by
  rw [Cube.val, Cube.leaves_ofLeaf, sum_singleton, productAt]

theorem lemma_29_split {L m t e : ℕ} {π : Cube L} (hπ : π ∈ boxesWithStars L m t (e + 1))
    (hne : (Cube.starLevels π).Nonempty) (lam : Term) :
    Cube.replace π ((Cube.starLevels π).max' hne) lam ∈ boxesWithStars L m t e := by
  obtain ⟨⟨hcount, hbelow⟩, hcard⟩ := mem_boxesWithStars.1 hπ
  have hstar : (Cube.starLevels (Cube.replace π ((Cube.starLevels π).max' hne) lam)).card = e := by
    rw [Cube.starLevels_replace, card_erase_of_mem (max'_mem _ hne), hcard, Nat.add_sub_cancel]
  have hP0 := Cube.P0Levels_replace_subset π ((Cube.starLevels π).max' hne) lam
  refine mem_boxesWithStars.2 ⟨⟨by have := (card_le_card hP0).trans (card_insert_le _ _); omega,
    fun k hk k' hk' => ?_⟩, hstar⟩
  rw [Cube.starLevels_replace, mem_erase] at hk
  rcases mem_insert.1 (hP0 hk') with hnew | hold
  · exact hnew ▸ lt_of_le_of_ne (le_max' _ k hk.2) hk.1
  · exact hbelow k hk.2 k' hold

theorem Lemma29.recurrence {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (ℓ : Fin L) (hℓ : π ℓ = CubeSymbol.star) :
    Cube.val a b π = ∑ lam : Term, Cube.val a b (Cube.replace π ℓ lam) := by
  unfold Cube.val; rw [← sum_fiberwise (Cube.leaves π) (fun τ => τ ℓ)]
  exact sum_congr rfl fun _ _ => sum_congr (ext fun _ => by rw [mem_filter, Cube.mem_leaves_replace hℓ]) fun _ _ => rfl

theorem lemma_29_values (L m t e : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (hπ : π ∈ boxesWithStars L m t e) : dpValue (encodingL a) (encodingR b) e π = Cube.val a b π := by
  induction e generalizing π with
  | zero => obtain ⟨τ, -, rfl⟩ := (Lemma29.no_stars m t π).1 hπ; rw [Lemma29.val_ofLeaf]; rfl
  | succ e ih =>
    have hne : (Cube.starLevels π).Nonempty := card_pos.1 ((mem_boxesWithStars.1 hπ).2 ▸ Nat.succ_pos e)
    rw [dpValue, dif_pos hne, Lemma29.recurrence a b π _ (Cube.mem_starLevels.1 (max'_mem _ hne))]
    exact sum_congr rfl fun lam _ => ih _ (lemma_29_split hπ hne lam)

end ThreeSumApsp
